import ReinasC2Paso.Punto
import ReinasC2Paso.Derivada

/-! La inclinación se realiza en las coordenadas de sitios de la carta ya
construida. No se independizan los márgenes de filas y columnas. -/
namespace ReinasC2Paso.Campo
open Finset ReinasC2Paso.Punto ReinasUnion
open ReinasUnion.Actividad (choque Admite piezasZ)
open ReinasUnion.Norma (precio pago producto)
open ReinasEmpareja.Local (Sitio)
open ReinasEmpareja.Bosque (piezas)
open ReinasCierreDos
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
    {M : Fin s → Fin s → ℝ} {d : ℕ} {B K ε : ℝ}

abbrev Vector (s : ℕ) := Punto.Campo (Sitio s) (Sitio s)
abbrev Escalar (s : ℕ) := Finset (Sitio s) → ℝ
def t (U : Finset (Sitio s)) (e : Sitio s) : ℝ := if e ∈ U then 1 else 0

theorem tam (U : Finset (Sitio s)) : (∑ e, |t U e|) = (U.card:ℝ) := by
  simp only [t,apply_ite abs,abs_one,abs_zero,← sum_filter]
  have hf : univ.filter (fun e => e ∈ U) = U := by ext; simp
  simp [hf]

theorem mismaCarta (U : Finset (Sitio s)) (e : Sitio s) :
    (t U e : ℂ) = ReinasFisica.Coordenadas.borra U e := by
  have h := ReinasFisica.Coordenadas.extraccion U (fun j => if j = e then 1 else 0)
  simpa [t,mul_ite,apply_ite Complex.ofReal] using h.symm

def volumen (A : Finset (Sitio s)) (d : ℕ) (x : Vector s) :=
  ∑ i, precio A Prod.fst d (x i)

def empareja (x y : Vector s) (Y : Finset (Sitio s)) := ∑ i, x i Y * y i Y
def evalua (x : Vector s) (U Y : Finset (Sitio s)) := ∑ i, x i Y * t U i
def gas (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (x : Vector s) :=
  Derivada.media (choque D) (UnionFisica.peso D M) (piezas D A) t x

theorem evaluaPrecio (x : Vector s) (hx : Bola A Prod.fst d x) (U : Finset (Sitio s)) :
    precio A Prod.fst d (evalua x U) ≤ U.card := by
  exact (Derivada.exponente t hx U).trans_eq (tam U)

theorem dual (x y : Vector s) (hx : Bola A Prod.fst d x) :
    precio A Prod.fst d (empareja x y) ≤ volumen A d y := by
  simpa [empareja,volumen] using
    (Taylor.pareja A Prod.fst d univ x y (x:=1) (fun i _ => hx i))

def pendiente (B : ℝ) := 2 * Real.exp 1 * (1 + 4 * Real.exp 2 * B)

theorem reserva (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (d : ℕ)
    (hm : ∀ i j, 0 ≤ M i j) (hc : Arbol.Cotas D A M ε (4+1))
    (hr : 4*Arbol.escala (4+1)^2*(2+2*ε)*ε ≤ 1/2) :
    Cociente.Reserva A Prod.fst d (choque D)
      (fun i Y => Real.exp (4 * ∑ a, |t i a|) * UnionFisica.peso D M i Y)
      (piezas D A) (Arbol.peso D M (4+1) d) := by
  apply Actividad.reserva _ hc hr
  intro U hu
  dsimp only
  rw [tam,Derivada.homogenea,abs_of_pos (Real.exp_pos _)]
  have ha : Admite D A M 0 d (UnionFisica.peso D M) := by
    have he : ∀ U ∈ piezas D A, precio A Prod.fst d (fun _ => 0) ≤ 0*U.card := by
      simp [precio,ReinasInserta.diferenciaActiva]
    have ha := Fisica.inclina (D:=D) M (fun _ _ => 0) hm he
    have id0 : Fisica.actividad D M (fun _ _ => 0) = UnionFisica.peso D M := by
      funext X Y
      simp [Fisica.actividad]
    rwa [id0] at ha
  have he := Fisica.sube M D 0 4 d U
  rw [zero_add] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (ha U hu) (Real.exp_pos _).le

def prima (L : Vector s → Escalar s) (x μ : Vector s) : Escalar s :=
  fun Y => L μ Y - empareja x μ Y

/-- Datos diferenciales únicamente sobre el sector de medias pequeñas.
K es el precio de la derivada en cero y de la segunda derivada, ya
dividido por el tamaño. No se pide contracción del campo compuesto. -/
structure Regular (A : Finset (Sitio s)) (d : ℕ) (B K : ℝ)
    (L : Vector s → Escalar s) (G : Vector s → Vector s) : Prop where
  origen : ∀ i, precio A Prod.fst d (G 0 i) ≤ K
  cambio : ∀ μ ν, volumen A d μ ≤ 2*B → volumen A d ν ≤ 2*B →
    ∀ i, precio A Prod.fst d (fun Y => G ν i Y - G μ i Y) ≤ K * volumen A d (ν-μ)
  valor : ∀ μ, volumen A d μ ≤ 2*B →
    precio A Prod.fst d (L μ) ≤ K * (1 + 2*B) * volumen A d μ

theorem cierra {G : Vector s → Vector s} {L : Vector s → Escalar s}
    (h : Regular A d B K L G) (hB : 0 ≤ B) (hK : 0 ≤ K) (hk : K*(1+2*B) ≤ 1)
    (μ : Vector s) (hμ : volumen A d μ ≤ 2*B) : Bola A Prod.fst d (G μ) := by
  have hz : volumen A d 0 ≤ 2*B := by
    simpa [volumen,precio,ReinasInserta.diferenciaActiva] using (show 0 ≤ 2*B by positivity)
  intro i
  have he := h.cambio 0 μ hz hμ i
  rw [sub_zero] at he
  have ha := Norma.triangular A Prod.fst d (fun Y => G μ i Y - G 0 i Y) (G 0 i) 1
  simp only [one_mul,sub_add_cancel,abs_one] at ha
  exact ha.trans ((add_le_add (he.trans (mul_le_mul_of_nonneg_left hμ hK))
    (h.origen i)).trans (by linarith only [hk]))

theorem primera {G : Vector s → Vector s} {L : Vector s → Escalar s}
    (h : Regular A d B K L G) (hk : K*(1+2*B) ≤ 1)
    (x μ : Vector s) (hx : Bola A Prod.fst d x) (hμ : volumen A d μ ≤ 2*B) :
    precio A Prod.fst d (prima L x μ) ≤ 4*B := by
  have hp : 0 ≤ volumen A d μ := sum_nonneg fun i _ => pago _ _ _ _
  have hl := (h.valor μ hμ).trans (mul_le_of_le_one_left hp hk)
  have ha := Norma.triangular A Prod.fst d (L μ) (empareja x μ) (-1)
  simp only [neg_one_mul,abs_neg,abs_one,one_mul,← sub_eq_add_neg] at ha
  refine ha.trans ?_
  linarith only [hl,hμ,dual x μ hx]

theorem existe (hd : Symmetric D) (hm : ∀ i j, 0 ≤ M i j)
    (hc : Arbol.Cotas D A M ε (4+1))
    (hr : 4*Arbol.escala (4+1)^2*(2+2*ε)*ε ≤ 1/2)
    (hb : Paso.gasto s ε (4+1) ≤ B) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h1 : K*(1+2*B) ≤ 1) (h2 : K*pendiente B ≤ 1/2)
    {G : Vector s → Vector s} {L : Vector s → Escalar s} (h : Regular A d B K L G) :
    ∃ x : Vector s,
      let μ := gas D A M x
      Bola A Prod.fst d x ∧ volumen A d μ ≤ 2*B ∧
      fijoEn A (fun ξ => G (gas D A M ξ)) x ∧
      (∀ U, precio A Prod.fst d (evalua x U) ≤ U.card) ∧
      precio A Prod.fst d (prima L x μ) ≤ 4*B := by
  have res := reserva D A M d hm hc hr
  have hb' : (∑ i ∈ piezas D A, Arbol.peso D M (4+1) d i) ≤ B := (hc d).2.2.trans hb
  have hμ (x : Vector s) (hx : Bola A Prod.fst d x) : volumen A d (gas D A M x) ≤ 2*B :=
    (Derivada.cotaMedia t (Actividad.sim hd) res hx).trans
      (mul_le_mul_of_nonneg_left hb' (by norm_num))
  have hξ (x : Vector s) (hx : Bola A Prod.fst d x) :=
    cierra h hB hK h1 _ (hμ x hx)
  have hl (x y : Vector s) (hx : Bola A Prod.fst d x) (hy : Bola A Prod.fst d y)
      (δ : ℝ) (hδ : 0 ≤ δ) (hxy : Cerca A Prod.fst d x y δ) :
      Cerca A Prod.fst d (G (gas D A M x)) (G (gas D A M y)) (δ/2) := by
    have hw := Derivada.lipschitz t (Actividad.sim hd) res hx hy hδ hxy
    have hp : volumen A d (gas D A M y - gas D A M x) ≤ pendiente B * δ := by
      refine hw.trans (mul_le_mul_of_nonneg_right ?_ hδ)
      unfold pendiente
      gcongr
    intro i
    refine (h.cambio _ _ (hμ x hx) (hμ y hy) i).trans ?_
    refine (mul_le_mul_of_nonneg_left hp hK).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h2 hδ).trans_eq (by ring)
  obtain ⟨x,hx,hf⟩ := Punto.existe (fun x => G (gas D A M x)) hξ hl
  exact ⟨x,hx,hμ x hx,hf,evaluaPrecio x hx,primera h h1 x _ hx (hμ x hx)⟩

end
end ReinasC2Paso.Campo
