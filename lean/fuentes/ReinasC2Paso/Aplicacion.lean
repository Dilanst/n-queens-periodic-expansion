import ReinasC2Paso.Campo
import ReinasC2Paso.Libres

/-! La llegada desde la carta física. Precios de los coeficientes y
cola sólo en uniones axiales. No se supone dado el punto fijo. -/
namespace ReinasC2Paso.Aplicacion
open Finset ReinasCierreDos ReinasUnion ReinasExtraccion ReinasNexos ReinasRecorte
open ReinasUnion.Norma (precio)
open ReinasUnion.Actividad (choque Admite piezasZ)
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open Punto (Bola fijoEn)
open Campo (Escalar t gas volumen prima)
open ReinasEmpareja
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000
variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
  {M : Fin s → Fin s → ℝ} {ε u : ℝ} {d : ℕ}

def masa (s : ℕ) (ε : ℝ) := Paso.gasto s ε (4+1)
def exponente (s : ℕ) (ε : ℝ) := 4*Real.exp 2 * masa s ε
def cola (s : ℕ) (ε u : ℝ) := -2 - Paso.gasto s ε (1+u) - 2*Paso.gasto s ε (1+1)

def Serie (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (d : ℕ) (ε u : ℝ) (x : Campo.Vector s) (P : Escalar s) : Prop :=
  ∃ (p : ℕ) (b : (l : ℕ) → (Fin l → Sitio s) → Escalar s) (w : ℕ → ℝ) (C : ℝ),
    let E := Campo.evalua x
    let W := Fisica.actividad D M E
    4*Real.exp (C+1)^2*(exponente s ε+p) ≤ s ∧
    36*Real.exp (C+1)^2*(exponente s ε+1) ≤ s ∧
    (∀ l ∈ Icc 2 p, 0 ≤ w l ∧
      w l * Real.sqrt ((s:ℝ)*l) ^ l ≤ Real.exp (C*l) ∧
      ∀ i, precio A Prod.fst d (b l i) ≤ w l) ∧
    ∀ H ∈ Centrado.familias (choque D) (piezas D A), ejesLibres (unionDe H) →
      precio A Prod.fst d (fun Y => Fisica.correccion M E P H Y -
        Media.polinomio (choque D) W (piezas D A) t p b H Y) ≤
          Real.exp (cola s ε u + ∑ i ∈ H, u*i.card)

structure Cargas (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (ε u : ℝ) : Prop where
  hu : Arbol.Cotas D A M ε (1+u)
  hc : Arbol.Cotas D A M ε (4+1)
  hr : 4*Arbol.escala (4+1)^2*(2+2*ε)*ε ≤ 1/2
  hc' : Arbol.Cotas D A M ε (1+1)
  hr' : 4*Arbol.escala (1+1)^2*(2+2*ε)*ε ≤ 1/2

theorem suma (hs : 0 < s) (hd : Symmetric D) (hm : ∀ i j, 0 ≤ M i j)
    (he : 0 ≤ ε) (hc : Cargas D A M ε u)
    {x : Campo.Vector s} (hx : Bola A Prod.fst d x) {P : Escalar s}
    (h : Serie D A M d ε u x P) :
    let E := Campo.evalua x
    let W := Fisica.actividad D M E
    Admite D A M 1 d W ∧
    (∀ Y ⊆ A, activaMenor M (Oblicuas.legal D) Y =
      Real.exp (P Y) * piezasZ D A W Y * (1+Fisica.error M E P D A Y)) ∧
    precio A Prod.fst d (Fisica.error M E P D A) ≤ 1/2 := by
  obtain ⟨p,b,w,C,hp,h1,ha,ht⟩ := h
  let E := Campo.evalua x
  let W := Fisica.actividad D M E
  let L := piezas D A
  let F := Fisica.correccion M E P
  let Q := Media.polinomio (choque D) W L t p b
  have hw : Admite D A M 1 d W :=
    Fisica.inclina M E hm (fun U _ => by rw [one_mul]; exact Campo.evaluaPrecio _ hx U)
  obtain ⟨hz,hl,_⟩ := Actividad.particion hd hw hc.hc' he hc.hr'
  refine ⟨hw,fun Y hy => Fisica.identifica M E P hd hy (hz Y hy),?_⟩
  have hb : precio A Prod.fst d (fun Y => Real.log (piezasZ D A W Y)) ≤
      2*Paso.gasto s ε (1+1) := hl.trans_eq (by unfold Paso.gasto; ring)
  have hB : 0 ≤ exponente s ε := by unfold exponente masa Paso.gasto;positivity
  have hR := Derivada.reserva Campo.t (Campo.reserva D A M d hm hc.hc hc.hr) hx
  have hM (l : ℕ) (hl : l ∈ Icc 2 p) (z : ℝ) (hz' : 0 < z) (hzz : z ≤ 1) :
      Centrado.masa A Prod.fst d (choque D) W L t l ≤
        (l.factorial:ℝ)*z⁻¹^l*Real.exp (exponente s ε*z^2) := by
    have ht' := Centrado.momentos t (Actividad.sim hd) hR
      (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hl).1) hz' hzz
    have hh := mul_le_mul_of_nonneg_left (hc.hc d).2.2 (by positivity : 0 ≤ 4*Real.exp 2)
    exact ht'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hh (sq_nonneg z))) (by positivity))
  have hf : Real.exp (cola s ε u + Media.carga A Prod.fst d W L
      (fun U => u*U.card) + 2*Paso.gasto s ε (1+1)) ≤ 1/3 := by
    have hu : Media.carga A Prod.fst d W L (fun U => u*U.card) ≤ Paso.gasto s ε (1+u) :=
      Fisica.carga M hw hc.hu
    have hv : cola s ε u + Media.carga A Prod.fst d W L (fun U => u*U.card) +
        2*Paso.gasto s ε (1+1) ≤ -2 := by
      unfold cola
      linarith only [hu]
    refine (Real.exp_le_exp.mpr hv).trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 2])
  have hu := Media.mitad A Prod.fst d (choque D) W L t p b
    (Libres.prolonga F Q) (fun U => u*U.card) (Nat.cast_pos.mpr hs : (0:ℝ) < s)
    hB hp hz w ha hM hb (fun H hH => Libres.precioResto H F Q A d _ (ht H hH)) h1 hf
  have hi : Media.promedio (choque D) W L (Libres.prolonga F Q) =
      Media.promedio (choque D) W L F := Libres.invariancia M E D A F Q
  rw [hi] at hu
  exact hu

end
end ReinasC2Paso.Aplicacion


