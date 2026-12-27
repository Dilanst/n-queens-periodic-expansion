import ReinasCierreDos.Media
import ReinasCierreDos.CentrosBase

/-! Construcción de la parte gas y del residuo de la llegada.
Se separan los datos locales de la desigualdad escalar de empalme. -/
namespace ReinasCierreDos.Paso
open Finset ReinasEmpareja ReinasExtraccion ReinasNexos ReinasRecorte ReinasInserta
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Actividad (choque Admite piezasZ)
open ReinasUnion.Norma (precio)
open ReinasUnion
open ReinasEmpareja.Bosque (piezas)
open ReinasCierreDos.Fisica (actividad correccion)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 3200

variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
    {M : Fin s → Fin s → ℝ} {E : Finset (Sitio s) → Finset (Sitio s) → ℝ}
    {P : Finset (Sitio s) → ℝ} {d : ℕ} {a ε : ℝ}

def gasto (s : ℕ) (ε a : ℝ) := 4 * Arbol.escala a ^ 2 * s * ε

/-- κ se fija con la constante del exponente de Taylor, antes de la carga. -/
theorem elige (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m B : ℝ, 0 < m → B+1 ≤ δ*m →
    ∀ p : ℕ, (p:ℝ) ≤ δ*m →
    4*Real.exp (C+1)^2*(B+p) ≤ m ∧ 36*Real.exp (C+1)^2*(B+1) ≤ m := by
  let K := Real.exp (C+1)^2
  have hk : 0 < K := by unfold K;positivity
  refine ⟨(36*K)⁻¹,by positivity,?_⟩
  intro m B hm hB p hp
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hB hp
  change 4*K*(B+p) ≤ m ∧ 36*K*(B+1) ≤ m
  constructor <;> linarith only [hB,hp,hk,hm]

theorem reservaEstirada {τ : Type} [Fintype τ] (T : Finset (Sitio s) → τ → ℝ)
    {W : Finset (Sitio s) → Finset (Sitio s) → ℝ} (hw : Admite D A M a d W)
    (hc : Arbol.Cotas D A M ε (a+9+1))
    (hr : 4*(Arbol.escala (a+9+1))^2*(2+2*ε)*ε ≤ 1/2)
    (ht : ∀ U ∈ piezas D A, (∑ i, |T U i|) ≤ 3*U.card) :
    Cociente.Reserva A Prod.fst d (choque D)
      (fun U Y => Real.exp (3 * ∑ i, |T U i|) * W U Y)
      (piezas D A) (Arbol.peso D M (a+9+1) d) := by
  apply Actividad.reserva _ hc hr
  intro U hu
  let t := 3 * ∑ i, |T U i|
  have h : t ≤ 9*U.card := by unfold t; linarith only [ht U hu]
  rw [Fisica.sube]
  refine (ReinasUnion.Norma.producto A Prod.fst d (fun _ => Real.exp t) (W U)).trans ?_
  rw [Centrado.cte,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr h) (hw U hu) (ReinasUnion.Norma.pago _ _ _ _)
    (Real.exp_pos _).le

theorem momentos {τ : Type} [Fintype τ] (T : Finset (Sitio s) → τ → ℝ)
    {W : Finset (Sitio s) → Finset (Sitio s) → ℝ} (hw : Admite D A M a d W)
    (hd : Symmetric D) (hc : Arbol.Cotas D A M ε (a+9+1))
    (hr : 4*(Arbol.escala (a+9+1))^2*(2+2*ε)*ε ≤ 1/2)
    (ht : ∀ U ∈ piezas D A, (∑ i, |T U i|) ≤ 3*U.card)
    {B : ℝ} (hb : 4*Real.exp 2*gasto s ε (a+9+1) ≤ B)
    {l : ℕ} (hl : 0 < l) {t : ℝ} (h : 0 < t) (h' : t ≤ 1) :
    Centrado.masa A Prod.fst d (choque D) W (piezas D A) T l ≤
      (l.factorial:ℝ)*t⁻¹^l*Real.exp (B*t^2) := by
  have hh := Centrado.momentos T (Actividad.sim hd) (reservaEstirada T hw hc hr ht) hl h h'
  have hh' := mul_le_mul_of_nonneg_left (hc d).2.2 (by positivity : 0 ≤ 4*Real.exp 2)
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (hh'.trans hb) (sq_nonneg t))) (by positivity))

/-- Certificado local en un tamaño. La entrada del menor es por familia
individual, sin suma absoluta sobre máscaras y sin asumir ninguna cota
para el error final. -/
def Locales (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (E : Finset (Sitio s) → Finset (Sitio s) → ℝ)
    (P : Finset (Sitio s) → ℝ) (d : ℕ) (a ε : ℝ) : Prop :=
  ∃ (τ : Type) (inst : Fintype τ) (T : Finset (Sitio s) → τ → ℝ)
    (p : ℕ) (b : (l : ℕ) → (Fin l → τ) → Finset (Sitio s) → ℝ)
    (x : ℕ → ℝ) (C B v u : ℝ),
    letI := inst
    let W := actividad D M E
    let L := piezas D A
    let G := choque D
    (∀ U ∈ L, precio A Prod.fst d (E U) ≤ a*U.card) ∧
    0 ≤ B ∧ 4*Real.exp (C+1)^2*(B+p) ≤ s ∧ 36*Real.exp (C+1)^2*(B+1) ≤ s ∧
    (∀ l ∈ Icc 2 p, 0 ≤ x l ∧
      x l * Real.sqrt ((s:ℝ)*l) ^ l ≤ Real.exp (C*l) ∧
      ∀ i, precio A Prod.fst d (b l i) ≤ x l) ∧
    (∀ U ∈ L, (∑ i, |T U i|) ≤ 3*U.card) ∧
    Arbol.Cotas D A M ε (a+9+1) ∧
    4*(Arbol.escala (a+9+1))^2*(2+2*ε)*ε ≤ 1/2 ∧
    4*Real.exp 2*gasto s ε (a+9+1) ≤ B ∧
    Arbol.Cotas D A M ε (a+u) ∧
    (∀ H ∈ Centrado.familias G L,
      precio A Prod.fst d (fun Y => correccion M E P H Y - Media.polinomio G W L T p b H Y) ≤
        Real.exp (v + ∑ i ∈ H, u*i.card)) ∧
    v + gasto s ε (a+u) + 2*gasto s ε (a+1) ≤ -2

theorem junta (hs : 0 < s) (hm : ∀ i j, 0 ≤ M i j) (hd : Symmetric D)
    (hε : 0 ≤ ε) (hc : Arbol.Cotas D A M ε (a+1))
    (hr : 4*(Arbol.escala (a+1))^2*(2+2*ε)*ε ≤ 1/2)
    (h : Locales D A M E P d a ε) :
    Admite D A M a d (actividad D M E) ∧
    (∀ Y ⊆ A, activaMenor M (Oblicuas.legal D) Y =
      Real.exp (P Y) * piezasZ D A (actividad D M E) Y * (1+Fisica.error M E P D A Y)) ∧
    precio A Prod.fst d (Fisica.error M E P D A) ≤ 1/2 := by
  obtain ⟨τ,inst,T,p,b,x,C,B,v,u,he,hB,hp,h1,ha,hT,ht,hr',hB',hc',hF,hv⟩ := h
  have hw := Fisica.inclina M E hm he
  obtain ⟨hz,hl,_⟩ := Actividad.particion hd hw hc hε hr
  have hb : precio A Prod.fst d (fun Y => Real.log (piezasZ D A (actividad D M E) Y)) ≤
      2*gasto s ε (a+1) := hl.trans_eq (by unfold gasto;ring)
  refine ⟨hw,fun Y hy => Fisica.identifica M E P hd hy (hz Y hy),?_⟩
  have hf : Real.exp (v + Media.carga A Prod.fst d (actividad D M E) (piezas D A)
      (fun U => u*U.card) + 2*gasto s ε (a+1)) ≤ 1/3 := by
    have hh := Fisica.carga M hw hc'
    have hv' : v + Media.carga A Prod.fst d (actividad D M E) (piezas D A)
        (fun U => u*U.card) + 2*gasto s ε (a+1) ≤ -2 :=
      le_trans (add_le_add (add_le_add le_rfl hh) le_rfl) hv
    refine (Real.exp_le_exp.mpr hv').trans ?_
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 2])
  exact Media.mitad A Prod.fst d (choque D) (actividad D M E) (piezas D A) T p b
    (correccion M E P) (fun U => u*U.card) (by exact_mod_cast hs : (0:ℝ) < s)
    hB hp hz x ha (fun l hl t ht₀ ht₁ => momentos T hw hd ht hr' hT hB'
      (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hl).1) ht₀ ht₁) hb hF h1 hf

end
end ReinasCierreDos.Paso

namespace ReinasCierreDos.Paso
open Finset ReinasEmpareja ReinasUnion ReinasEstabilidad ReinasTrayecto
open ReinasUnion.Norma (precio)
open ReinasEmpareja.Bosque (piezas)
open ReinasUnion.Actividad (choque Admite)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 3100

/-- El umbral de carga y la fracción permitida de grados sólo dependen
del precio del campo, del exponente cuadrático y de la cota de clase.
La máscara, el exponente del cubo y las direcciones se eligen después. -/
theorem uniforme (a C K : ℝ) (hK : 1 ≤ K) :
    ∃ δ α₀ : ℝ, 0 < δ ∧ 0 < α₀ ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
    ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
      {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
      {u v : Fin (n-t) → ℝ} {σ : ℝ},
    Corto π t z α → numerados π t z R G →
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) K σ M u v →
    let m := ((n-t:ℕ):ℝ)
    let B := 4*Real.exp 2*gasto (n-t) (α*K) (a+9+1)
    let D := Precios.original R G
    let A := Precios.mascara π t z R G
    2 ≤ δ*m → ∀ p : ℕ, (p:ℝ) ≤ δ*m →
    4*Real.exp (C+1)^2*(B+p) ≤ m ∧ 36*Real.exp (C+1)^2*(B+1) ≤ m ∧
    ∀ {τ : Type} [Fintype τ] (T : Finset (Fin (n-t) × Fin (n-t)) → τ → ℝ)
      d W, Admite D A M a d W →
      (∀ U ∈ piezas D A, (∑ i, |T U i|) ≤ 3*U.card) →
      ∀ l : ℕ, 0 < l → ∀ y : ℝ, 0 < y → y ≤ 1 →
      Centrado.masa A Prod.fst d (choque D) W (piezas D A) T l ≤
        (l.factorial:ℝ)*y⁻¹^l*Real.exp (B*y^2) := by
  obtain ⟨δ,hδ,hm⟩ := elige C
  obtain ⟨c,hc,hu⟩ := Arbol.umbralCosto (a+9+1) hK (β:=1/2) (by norm_num)
  have hk : 0 < K := by linarith
  let f := 16 * Real.exp 2 * (Arbol.escala (a+9+1))^2 * K
  have hf : 0 < f := by unfold f Arbol.escala;positivity
  refine ⟨δ,min c (δ/(2*f)),hδ,lt_min hc (by positivity),?_⟩
  intro α hα ha n t π z R G M u v σ hco hrs he m B D A hs p hp
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp ha
  have hα' := (le_div_iff₀ (by positivity : 0 < 2*f)).mp hu₂
  have hm₀ : 0 < m := Nat.cast_pos.mpr he.1.tam
  have hb : B + 1 ≤ δ*m := by
    have hb' : B = α*f*m := by dsimp only [B,f,m,gasto];ring
    rw [hb']
    linarith only [hs,mul_le_mul_of_nonneg_right hα' hm₀.le]
  obtain ⟨h1,h2⟩ := hm m B hm₀ hb p hp
  refine ⟨h1,h2,?_⟩
  intro τ _ T d W hw hT l hl y hy hy'
  obtain ⟨h3,h4⟩ := hu α hα hu₁
  have hd : Symmetric D :=
    Precios.simetria (fun i => (R i).val) (fun i => (G i).val)
  exact momentos T hw hd (Arbol.fisica hα hco hrs he h3) h4 hT
    (le_refl B) hl hy hy'

end
end ReinasCierreDos.Paso


namespace ReinasCierreDos.Llegada
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRealiza.Empalme (largo)
open ReinasRealiza.Puente (extremo)
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000

def Local (C σ θ B a α : ℝ) (J : ℕ) {n : ℕ}
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := largo n J θ
    ∃ (E : Finset (Fin (n-t) × Fin (n-t)) → Finset (Fin (n-t) × Fin (n-t)) → ℝ)
      (p : Finset (Fin (n-t) × Fin (n-t)) → ℝ),
      Paso.Locales D A M E p d a (α*C) ∧
      Norma.precio A Prod.fst d p ≤ B*(n:ℝ) ∧
      |V - ReinasEmpareja.Llegada.origen u v M -
        (p A + Real.log (piezasZ D A (Fisica.actividad D M E) A) +
         Real.log (1+extremo A (Fisica.error M E p D A) d))| ≤ B*pesoOrden n J θ

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ a α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Local C σ θ B a α J π (parada b n) z (P J m b ρ π (parada b n) z)




theorem anterior (h : Pendiente) : ReinasUnion.Empalme.Pendiente := by
  intro C σ hC hσ
  obtain ⟨a,α₀,hα₀,hr⟩ := h C σ hC hσ
  obtain ⟨c,hc,hu⟩ := Arbol.umbralCosto (a+1) hC (β:=1/2) (by norm_num)
  refine ⟨a,min α₀ c,lt_min hα₀ hc,?_⟩
  intro α hα ha b hb hb'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  obtain ⟨h₃,h₄⟩ := hu α hα.le h₂
  obtain ⟨θ,hθ,hj⟩ := hr α hα h₁ b hb hb'
  refine ⟨θ,hθ,?_⟩
  intro J hJ
  obtain ⟨r,hr,hρ⟩ := hj J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ₁ hρ₂ hρ₃
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₁ hρ₂ hρ₃
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨B,hB,?_⟩
  filter_upwards [hn] with n h'
  intro hpos π z hz hv hco R G hRG M u v he
  obtain ⟨E,p,hl,hp,hV⟩ := h' hpos π z hz hv hco R G hRG M u v he
  have hd : Symmetric (Precios.original R G) :=
    Precios.simetria (fun i => (R i).val) (fun j => (G j).val)
  obtain ⟨hw,hf,hm⟩ := Paso.junta he.1.tam (fun i j => (he.1.entrada i j).1)
    hd (mul_nonneg hα.le (zero_le_one.trans hC)) (Arbol.fisica hα.le hco hRG he h₃) h₄ hl
  exact ⟨_,p,_,hw,hf,hp,hm,hV⟩

theorem transferencia (h : Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasUnion.Empalme.transferencia (anterior h)

end
end ReinasCierreDos.Llegada

