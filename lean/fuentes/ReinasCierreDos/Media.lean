import ReinasCierreDos.Taylor
import ReinasCierreDos.Centrado
import ReinasCierreDos.UnionFisica

/-! El promedio se toma sobre familias, con signo. Se conserva la
dependencia del polinomio en la máscara. En las colas basta el precio
local, con una reserva por pieza, antes de dividir por el gas. -/
namespace ReinasCierreDos.Media
open Finset ReinasUnion.Norma ReinasUnion.Gas ReinasCierreDos.Centrado
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
variable {κ ι τ : Type} [Fintype τ] {s : ℕ}
    (A : Finset κ) (r : κ → Fin s) (d : ℕ)
    (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι) (T : ι → τ → ℝ)
    (p : ℕ) (a : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ)

def polinomio (H : Finset ι) (Y : Finset κ) :=
  1 + ∑ l ∈ Icc 2 p, ∑ i, a l i Y * ∏ j, desvio D W L T H (i j) Y

def promedio (F : Finset ι → Finset κ → ℝ) (Y : Finset κ) :=
  (∑ H ∈ familias D L, (∏ i ∈ H, W i Y) * F H Y) / Z D W L Y

theorem lineal (F G : Finset ι → Finset κ → ℝ) (Y : Finset κ) :
    promedio D W L (fun H X => F H X - G H X) Y =
      promedio D W L F Y - promedio D W L G Y := by
  simp only [promedio,mul_sub,sum_sub_distrib,sub_div]

theorem integra (Y : Finset κ) (h : 0 < Z D W L Y) :
    promedio D W L (polinomio D W L T p a) Y - 1 =
      ∑ l ∈ Icc 2 p, ∑ i, a l i Y * momento D W L T l i Y := by
  unfold promedio polinomio
  simp only [mul_add,mul_one,sum_add_distrib,add_div]
  rw [familiasZ D W L Y,div_self h.ne',add_sub_cancel_left]
  simp only [mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [momento,← mul_div_assoc,mul_sum]
  exact congrArg (· / Z D W L Y) (sum_congr rfl fun H _ => mul_left_comm _ _ _)

theorem acumulado (H : Finset ι) :
    precio A r d (fun Y => ∏ i ∈ H, W i Y) ≤ ∏ i ∈ H, precio A r d (W i) := by
  induction H using Finset.induction_on with
  | empty =>
    have h := ReinasUnion.Arbol.precioZeta r d (empty_subset A) 1
    simpa [precio,ReinasUnion.Arbol.zeta,ReinasRealiza.Sitios.vacio] using h.le
  | @insert i H hi ih =>
    simp only [prod_insert hi]
    exact (producto A r d (W i) (fun Y => ∏ j ∈ H, W j Y)).trans
      (mul_le_mul_of_nonneg_left ih (pago _ _ _ _))

def carga (u : ι → ℝ) := ∑ i ∈ L, Real.exp (u i) * precio A r d (W i)

/-- La penalización exponencial se reparte una vez por pieza. -/
theorem volumen (u : ι → ℝ) :
    (∑ H ∈ familias D L, ∏ i ∈ H, Real.exp (u i) * precio A r d (W i)) ≤
      Real.exp (carga A r d W L u) := by
  let f := fun i => Real.exp (u i) * precio A r d (W i)
  have hf (i) : 0 ≤ f i := mul_nonneg (Real.exp_pos _).le (pago _ _ _ _)
  calc
    _ ≤ ∑ H ∈ L.powerset, ∏ i ∈ H, f i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun H _ _ => prod_nonneg fun i _ => hf i)
    _ = ∏ i ∈ L, (f i + 1) := (prod_add_one L).symm
    _ ≤ ∏ i ∈ L, Real.exp (f i) :=
      prod_le_prod (fun i _ => add_nonneg (hf i) zero_le_one) (fun i _ => Real.add_one_le_exp _)
    _ = _ := by simp only [carga,Real.exp_sum,f]

theorem inversa {b : ℝ} (hz : ∀ Y ⊆ A, 0 < Z D W L Y)
    (hb : precio A r d (fun Y => Real.log (Z D W L Y)) ≤ b) :
    precio A r d (fun Y => (Z D W L Y)⁻¹) ≤ Real.exp b := by
  let g := fun Y => Real.log (Z D W L Y)
  have h : precio A r d (fun Y => -g Y) ≤ b := by
    have h' := triangular A r d (fun _ => 0) g (-1)
    have h0 : precio A r d (fun _ => 0) = 0 := by simp [precio,ReinasInserta.diferenciaActiva]
    simpa only [h0,abs_neg,abs_one,neg_one_mul,one_mul,zero_add] using
      h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (abs_nonneg (-1:ℝ))))
  have he (Y) (hy : Y ⊆ A) : (Z D W L Y)⁻¹ = Real.exp (-g Y) := by
    rw [Real.exp_neg,show Real.exp (g Y) = Z D W L Y from Real.exp_log (hz Y hy)]
  exact (coincide A r d _ _ he).trans_le
    ((ReinasUnion.Inclina.exponencial A r d (fun Y => -g Y)).trans (Real.exp_le_exp.mpr h))

/-- Sólo el error de aproximación local paga el valor absoluto de
la familia. La parte polinómica se contrae por los momentos. -/
theorem cola (F : Finset ι → Finset κ → ℝ) {b v : ℝ} (u : ι → ℝ)
    (hz : ∀ Y ⊆ A, 0 < Z D W L Y)
    (hb : precio A r d (fun Y => Real.log (Z D W L Y)) ≤ b)
    (he : ∀ H ∈ familias D L,
      precio A r d (F H) ≤ Real.exp (v + ∑ i ∈ H, u i)) :
    precio A r d (promedio D W L F) ≤ Real.exp (v + carga A r d W L u + b) := by
  let P := fun H Y => (∏ i ∈ H, W i Y) * F H Y
  have hn : precio A r d (fun Y => ∑ H ∈ familias D L, P H Y) ≤
      Real.exp (v + carga A r d W L u) := by
    refine (Taylor.suma A r d _ P).trans ?_
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (volumen A r d D W L u) (Real.exp_pos v).le)
    rw [mul_sum]
    refine sum_le_sum fun H hh => ?_
    refine (producto A r d (fun Y => ∏ i ∈ H, W i Y) (F H)).trans ?_
    refine (mul_le_mul (acumulado A r d W H) (he H hh) (pago _ _ _ _)
      (prod_nonneg (fun i _ => pago A r d (W i)))).trans_eq ?_
    rw [Real.exp_add,Real.exp_sum,prod_mul_distrib]
    ring
  have heq : promedio D W L F = fun Y => (∑ H ∈ familias D L, P H Y) * (Z D W L Y)⁻¹ := by
    funext Y
    rw [promedio,div_eq_mul_inv]
  rw [heq,Real.exp_add]
  exact (producto A r d (fun Y => ∑ H ∈ familias D L, P H Y) (fun Y => (Z D W L Y)⁻¹)).trans
    (mul_le_mul hn (inversa A r d D W L hz hb) (pago _ _ _ _) (Real.exp_pos _).le)

variable {B C m b v : ℝ}

theorem contraccion (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m)
    (hz : ∀ Y ⊆ A, 0 < Z D W L Y) (x : ℕ → ℝ)
    (ha : ∀ l ∈ Icc 2 p, 0 ≤ x l ∧
      x l * Real.sqrt (m*l) ^ l ≤ Real.exp (C*l) ∧
      ∀ i, precio A r d (a l i) ≤ x l)
    (hc : ∀ l ∈ Icc 2 p, ∀ t : ℝ, 0 < t → t ≤ 1 →
      masa A r d D W L T l ≤ (l.factorial:ℝ) * t⁻¹ ^ l * Real.exp (B*t^2)) :
    precio A r d (fun Y => promedio D W L (polinomio D W L T p a) Y - 1) ≤
      6*Taylor.tasa B C m := by
  exact (coincide A r d _ _ (fun Y hy => integra D W L T p a Y (hz Y hy))).trans_le
    (Taylor.total A r d hm hB hp a (momento D W L T) x ha hc)

theorem mitad (F : Finset ι → Finset κ → ℝ) (u : ι → ℝ)
    (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m)
    (hz : ∀ Y ⊆ A, 0 < Z D W L Y) (x : ℕ → ℝ)
    (ha : ∀ l ∈ Icc 2 p, 0 ≤ x l ∧
      x l * Real.sqrt (m*l) ^ l ≤ Real.exp (C*l) ∧
      ∀ i, precio A r d (a l i) ≤ x l)
    (hc : ∀ l ∈ Icc 2 p, ∀ t : ℝ, 0 < t → t ≤ 1 →
      masa A r d D W L T l ≤ (l.factorial:ℝ) * t⁻¹ ^ l * Real.exp (B*t^2))
    (hb : precio A r d (fun Y => Real.log (Z D W L Y)) ≤ b)
    (he : ∀ H ∈ familias D L,
      precio A r d (fun Y => F H Y - polinomio D W L T p a H Y) ≤
        Real.exp (v + ∑ i ∈ H, u i))
    (h1 : 36 * Real.exp (C+1)^2 * (B+1) ≤ m)
    (h2 : Real.exp (v + carga A r d W L u + b) ≤ 1/3) :
    precio A r d (fun Y => promedio D W L F Y - 1) ≤ 1/2 := by
  let P := polinomio D W L T p a
  let E := fun Y => promedio D W L P Y - 1
  let R := promedio D W L (fun H Y => F H Y - P H Y)
  have heq : (fun Y => promedio D W L F Y - 1) = fun Y => E Y + 1 * R Y := by
    funext Y
    dsimp only [E,R]
    rw [lineal]
    ring
  have ht : 6*Taylor.tasa B C m ≤ 1/6 := by
    unfold Taylor.tasa
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [h1]
  have hE : precio A r d E ≤ 1/6 := (contraccion A r d D W L T p a hm hB hp hz x ha hc).trans ht
  have hR : precio A r d R ≤ 1/3 :=
    (cola A r d D W L (fun H Y => F H Y - P H Y) u hz hb he).trans h2
  rw [heq]
  have hv := triangular A r d E R 1
  rw [abs_one,one_mul] at hv
  exact hv.trans ((add_le_add hE hR).trans (by norm_num))

end
end ReinasCierreDos.Media

namespace ReinasCierreDos.Fisica
open Finset ReinasEmpareja ReinasExtraccion ReinasNexos ReinasRecorte ReinasInserta
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open ReinasUnion.Actividad (choque Admite piezasZ)
open ReinasUnion.Norma (precio)
open ReinasUnion
open ReinasEmpareja.Bosque (piezas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 3100

variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
    (M : Fin s → Fin s → ℝ) (E : Finset (Sitio s) → Finset (Sitio s) → ℝ)
    (P : Finset (Sitio s) → ℝ)

def actividad (D : Sitio s → Sitio s → Prop) (M : Fin s → Fin s → ℝ)
    (E : Finset (Sitio s) → Finset (Sitio s) → ℝ) (U Y : Finset (Sitio s)) :=
  UnionFisica.peso D M U Y * Real.exp (E U Y)

/-- Resto del menor tras la inclinación. Se evalúa incluso en la
parte larga sin prolongar allí el aproximante analítico. -/
def correccion (H : Finset (Finset (Sitio s))) (Y : Finset (Sitio s)) :=
  UnionFisica.factor M (unionDe H) * Real.exp (-(P Y + ∑ U ∈ H, E U Y))

def error (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s)) (Y : Finset (Sitio s)) :=
  Media.promedio (choque D) (actividad D M E) (piezas D A) (correccion M E P) Y - 1

theorem inclina {d : ℕ} {a : ℝ} (hm : ∀ i j, 0 ≤ M i j)
    (he : ∀ U ∈ piezas D A, precio A Prod.fst d (E U) ≤ a*U.card) :
    Admite D A M a d (actividad D M E) := by
  apply Actividad.inclina hm E he
  intro U _
  by_cases h : ejesLibres U
  · exact Or.inr fun Y _ => by rw [actividad,UnionFisica.peso,if_pos h]
  exact Or.inl fun Y _ => by rw [actividad,UnionFisica.peso,if_neg h,zero_mul]

theorem reune (D : Sitio s → Sitio s → Prop) (H : Finset (Finset (Sitio s)))
    (Y : Finset (Sitio s)) :
    Real.exp (P Y) * ((∏ U ∈ H, actividad D M E U Y) * correccion M E P H Y) =
      (∏ U ∈ H, UnionFisica.peso D M U Y) * UnionFisica.factor M (unionDe H) := by
  have hh : Real.exp (P Y) * Real.exp (∑ U ∈ H, E U Y) *
      Real.exp (-(P Y + ∑ U ∈ H, E U Y)) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold actividad correccion
  rw [prod_mul_distrib,← Real.exp_sum]
  linear_combination (∏ U ∈ H, UnionFisica.peso D M U Y) *
    UnionFisica.factor M (unionDe H) * hh

theorem identifica (hs : Symmetric D) {Y : Finset (Sitio s)} (hy : Y ⊆ A)
    (hz : 0 < piezasZ D A (actividad D M E) Y) :
    activaMenor M (Oblicuas.legal D) Y = Real.exp (P Y) *
      piezasZ D A (actividad D M E) Y * (1 + error M E P D A Y) := by
  rw [UnionFisica.fisica M hs hy,error,show ∀ x : ℝ, 1+(x-1)=x from fun x => by ring,Media.promedio,mul_assoc,
    show piezasZ D A (actividad D M E) Y *
      ((∑ H ∈ Centrado.familias (choque D) (piezas D A),
        (∏ i ∈ H, actividad D M E i Y) * correccion M E P H Y) /
        ReinasUnion.Gas.Z (choque D) (actividad D M E) (piezas D A) Y) =
      ∑ H ∈ Centrado.familias (choque D) (piezas D A),
        (∏ i ∈ H, actividad D M E i Y) * correccion M E P H Y from mul_div_cancel₀ _ hz.ne',
    mul_sum]
  have h : UnionFisica.grupos D A = Centrado.familias (choque D) (piezas D A) := by
    ext H
    simp only [UnionFisica.grupos,Oblicuas.vale,Centrado.familias,mem_filter]
  rw [h]
  exact sum_congr rfl fun H _ => (reune M E P D H Y).symm

theorem sube (D : Sitio s → Sitio s → Prop) (a u : ℝ) (d : ℕ)
    (V : Finset (Sitio s)) :
    Arbol.peso D M (a+u) d V = Real.exp (u*V.card) * Arbol.peso D M a d V := by
  rw [Arbol.peso,Arbol.peso,Real.exp_add,mul_pow,mul_comm u,Real.exp_nat_mul]
  ring

theorem carga {W : Finset (Sitio s) → Finset (Sitio s) → ℝ}
    {d : ℕ} {a u ε : ℝ} (hw : Admite D A M a d W)
    (hc : Arbol.Cotas D A M ε (a+u)) :
    Media.carga A Prod.fst d W (piezas D A) (fun U => u*U.card) ≤
      4*(Arbol.escala (a+u))^2*s*ε := by
  refine le_trans ?_ (hc d).2.2
  refine sum_le_sum fun U hu => ?_
  rw [sube]
  exact mul_le_mul_of_nonneg_left (hw U hu) (Real.exp_pos _).le

end
end ReinasCierreDos.Fisica
