import ReinasContinuacion.FisicoMeta
import ReinasContinuacion.FisicoMalla
import ReinasContinuacion.Parcelas
import ReinasDiscrepancia.Rectas
import ReinasDiscrepancia.Cierre
import ReinasMascara.Geometria
import ReinasTrayecto.Soporte

/-!
# Deriva física de las parcelas con vértices (A5c′)

Prueba de `LeyCajasDesdeVacancias`, enunciada en `FisicoMeta`: la reconstrucción física (B3) y la
estabilidad de las vacancias (P4) dan `LeyDerivaCajasFisica`.

* Identidad exacta de la deriva con las muertes de los cuadros (como `mediaCaja`, para todo patrón).
* Muerte de un cuadro: 4 por sus filas y columnas y 1 − h por cada oblicua de un vértice del patrón,
  salvo las casillas que tocan dos de sus líneas (cotas de Bonferroni, a lo sumo 144·M/(n−t)).
* Sustitución de h por u/U(x), con error ≤ 8·n·`errorVacancias` en la suma de las cajas.
* Comparación con la referencia: identidad de Euler para x·d/dx de x⁴ ∏ U, discrepancia de la caja y
  oscilación de u en la caja (las vacancias son lipschitzianas).
* Resto de Taylor de la referencia en un paso, como `cuartaPaso`, para grado ≤ 12.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## Resto de Taylor de un monomio -/

/-- Para 0 ≤ h ≤ x ≤ 1: 0 ≤ (k+1)·h·x^k − (x^(k+1) − (x−h)^(k+1)) ≤ (k+1)²·h². -/
theorem fdc_monomioSucc (k : ℕ) {x h : ℝ} (h0 : 0 ≤ h) (hx : h ≤ x) (x1 : x ≤ 1) :
    0 ≤ ((k:ℝ)+1) * h * x^k - (x^(k+1) - (x-h)^(k+1)) ∧
    ((k:ℝ)+1) * h * x^k - (x^(k+1) - (x-h)^(k+1)) ≤ ((k:ℝ)+1)^2 * h^2 := by
  induction k with
  | zero => simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one, pow_one, sub_sub_cancel,
      sub_self, le_refl, one_pow, one_mul, true_and]; positivity
  | succ k ih =>
    have hx0 : 0 ≤ x := h0.trans hx
    have hxh : 0 ≤ x - h := by linarith
    have ha0 : 0 ≤ x^(k+1) - (x-h)^(k+1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hxh (by linarith) _)
    have hxk : x^k ≤ 1 := pow_le_one₀ hx0 x1
    have hk : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
    have ha1 : x^(k+1) - (x-h)^(k+1) ≤ ((k:ℝ)+1) * h := by
      have e : ((k:ℝ)+1) * h * x^k ≤ ((k:ℝ)+1) * h :=
        mul_le_of_le_one_right (mul_nonneg hk h0) hxk
      linarith [ih.1]
    have key : (((k+1:ℕ):ℝ)+1) * h * x^(k+1) - (x^(k+1+1) - (x-h)^(k+1+1)) =
        x * (((k:ℝ)+1) * h * x^k - (x^(k+1) - (x-h)^(k+1))) + h * (x^(k+1) - (x-h)^(k+1)) := by
      push_cast; ring
    rw [key]
    constructor
    · exact add_nonneg (mul_nonneg hx0 ih.1) (mul_nonneg h0 ha0)
    · have e1 : x * (((k:ℝ)+1) * h * x^k - (x^(k+1) - (x-h)^(k+1))) ≤ ((k:ℝ)+1)^2 * h^2 :=
        (mul_le_of_le_one_left ih.1 x1).trans ih.2
      have e2 : h * (x^(k+1) - (x-h)^(k+1)) ≤ h * (((k:ℝ)+1) * h) :=
        mul_le_mul_of_nonneg_left ha1 h0
      have e3 : ((k:ℝ)+1)^2 * h^2 + h * (((k:ℝ)+1) * h) ≤ (((k+1:ℕ):ℝ)+1)^2 * h^2 := by
        push_cast; nlinarith [sq_nonneg h]
      linarith

/-- Forma general: 0 ≤ k·h·x^(k−1) − (x^k − (x−h)^k) ≤ k²·h². -/
theorem fdc_monomio (k : ℕ) {x h : ℝ} (h0 : 0 ≤ h) (hx : h ≤ x) (x1 : x ≤ 1) :
    0 ≤ (k:ℝ) * h * x^(k-1) - (x^k - (x-h)^k) ∧
    (k:ℝ) * h * x^(k-1) - (x^k - (x-h)^k) ≤ (k:ℝ)^2 * h^2 := by
  cases k with
  | zero => simp
  | succ k =>
    have := fdc_monomioSucc k h0 hx x1
    simp only [Nat.add_sub_cancel]
    push_cast
    exact this

/-- Resto de Taylor de una referencia de grado ≤ 12 en un paso, con x = (n−t)/n y h = 1/n. -/
theorem fdc_taylor {n t : ℕ} (ht : t < n) (w : Fin (12+1) → ℝ) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ (n:ℝ) * ((n-t:ℕ):ℝ) * (∑ k, w k * fraccion n (t+1) ^ k.val - ∑ k, w k * fraccion n t ^ k.val) +
      (n:ℝ) * ∑ k, (k.val:ℝ) * w k * fraccion n t ^ k.val ∧
    (n:ℝ) * ((n-t:ℕ):ℝ) * (∑ k, w k * fraccion n (t+1) ^ k.val - ∑ k, w k * fraccion n t ^ k.val) +
      (n:ℝ) * ∑ k, (k.val:ℝ) * w k * fraccion n t ^ k.val ≤
      144 * (((n-t:ℕ):ℝ) / n) * ∑ k, w k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := fraccion n t with hxdef
  set h : ℝ := 1 / n with hhdef
  have hm1 : (1:ℝ) ≤ ((n-t:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n - t by omega)
  have hmn : ((n-t:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
  have hx1 : fraccion n (t+1) = x - h := by
    rw [hxdef, hhdef]
    unfold fraccion
    rw [show n - (t+1) = (n - t) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n - t), Nat.cast_one]
    ring
  have hnx : (n:ℝ) * x = ((n-t:ℕ):ℝ) := by
    rw [hxdef]; unfold fraccion; field_simp
  have hnh : (n:ℝ) * h = 1 := by rw [hhdef]; field_simp
  have h0 : 0 ≤ h := by rw [hhdef]; positivity
  have hhx : h ≤ x := by
    rw [hhdef, hxdef]; unfold fraccion
    exact div_le_div_of_nonneg_right hm1 hn.le
  have hx1' : x ≤ 1 := by
    rw [hxdef]; unfold fraccion
    exact (div_le_one hn).mpr hmn
  -- identidad término a término
  have term : ∀ k : Fin (12+1),
      (n:ℝ) * ((n-t:ℕ):ℝ) * (w k * (x-h) ^ k.val - w k * x ^ k.val) +
        (n:ℝ) * ((k.val:ℝ) * w k * x ^ k.val) =
      w k * ((n:ℝ) * ((n-t:ℕ):ℝ)) *
        ((k.val:ℝ) * h * x^(k.val-1) - (x^k.val - (x-h)^k.val)) := by
    intro k
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · rw [hk]; simp
    · obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, pow_succ]
      rw [← hnx]
      linear_combination (-(↑(j+1:ℕ) : ℝ) * w k * x ^ j * (n:ℝ) * x) * hnh
  have hsum : (n:ℝ) * ((n-t:ℕ):ℝ) * (∑ k, w k * (x-h) ^ k.val - ∑ k, w k * x ^ k.val) +
      (n:ℝ) * ∑ k, (k.val:ℝ) * w k * x ^ k.val =
      ∑ k, w k * ((n:ℝ) * ((n-t:ℕ):ℝ)) *
        ((k.val:ℝ) * h * x^(k.val-1) - (x^k.val - (x-h)^k.val)) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => term k
  rw [hx1, hsum]
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw k) (by positivity))
      (fdc_monomio k.val h0 hhx hx1').1
  · calc _ ≤ ∑ k : Fin (12+1), w k * ((n:ℝ) * ((n-t:ℕ):ℝ)) * (144 * h^2) := by
          refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw k) (by positivity))
          refine (fdc_monomio k.val h0 hhx hx1').2.trans ?_
          have hk : (k.val:ℝ) ≤ 12 := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
          have hk0 : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
          have : (k.val:ℝ)^2 ≤ 144 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg h)
      _ = 144 * (((n-t:ℕ):ℝ) / n) * ∑ k, w k := by
          rw [← sum_mul, ← sum_mul]
          rw [hhdef]
          field_simp
          ring

/-! ## Polinomio de los coeficientes y su derivada -/

/-- Los coeficientes son los del polinomio x^a ∏ (u + x(1−u)), si el grado no pasa de d. -/
theorem fdc_poli {ι : Type} (a d : ℕ) (s : Finset ι) (u : ι → ℝ) (h : a + s.card ≤ d) (x : ℝ) :
    ∑ k : Fin (d+1), coefMonomios a s u k.val * x^k.val =
      x^a * ∏ i ∈ s, (u i + x * (1 - u i)) := by
  have h1 : ∏ i ∈ s, (u i + x * (1 - u i)) =
      ∑ S ∈ s.powerset, x^S.card * ((∏ i ∈ S, (1 - u i)) * ∏ i ∈ s \ S, u i) := by
    rw [show (∏ i ∈ s, (u i + x * (1 - u i))) = ∏ i ∈ s, (x * (1 - u i) + u i) from
      prod_congr rfl (fun i _ => add_comm _ _), prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const]
    ring
  have hg : ∀ S ∈ s.powerset, (fun S : Finset ι => a + S.card) S ∈ range (d+1) := by
    intro S hS
    have := card_le_card (mem_powerset.mp hS)
    simp only [mem_range]
    omega
  rw [h1, mul_sum, Fin.sum_univ_eq_sum_range (fun k => coefMonomios a s u k * x^k) (d+1),
    ← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun k _ => ?_
  unfold coefMonomios
  split_ifs with hak
  · rw [sum_mul, powersetCard_eq_filter]
    refine sum_congr ?_ fun S hS => ?_
    · ext S
      simp only [mem_filter]
      exact and_congr_right fun _ => by omega
    · simp only [mem_filter] at hS
      rw [show k = a + S.card by omega, pow_add]
      ring
  · rw [zero_mul]
    symm
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter] at hS
    omega

/-- Identidad de Euler: x·d/dx de x⁴ ∏ U es x⁴ ∏ U · (4 + Σ (1 − u/U)), con U = u + x(1−u). -/
theorem fdc_euler {ι : Type} (s : Finset ι) (u : ι → ℝ) (hs : 4 + s.card ≤ 12) {x : ℝ}
    (hx : 0 < x) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    ∑ k : Fin (12+1), (k.val:ℝ) * coefMonomios 4 s u k.val * x^k.val =
      (∑ k : Fin (12+1), coefMonomios 4 s u k.val * x^k.val) *
        (4 + ∑ i ∈ s, (1 - u i / (u i + x * (1 - u i)))) := by
  have hP : (fun y : ℝ => ∑ k : Fin (12+1), coefMonomios 4 s u k.val * y^k.val) =
      fun y => y^4 * ∏ i ∈ s, (u i + y * (1 - u i)) := funext (fdc_poli 4 12 s u hs)
  have d1 : HasDerivAt (fun y : ℝ => ∑ k : Fin (12+1), coefMonomios 4 s u k.val * y^k.val)
      (∑ k : Fin (12+1), coefMonomios 4 s u k.val * ((k.val:ℝ) * x^(k.val - 1))) x :=
    HasDerivAt.sum fun k _ => (hasDerivAt_pow k.val x).const_mul _
  have dp : HasDerivAt (fun y : ℝ => ∏ i ∈ s, (u i + y * (1 - u i)))
      (∑ i ∈ s, (∏ j ∈ s.erase i, (u j + x * (1 - u j))) • (1 - u i)) x :=
    HasDerivAt.finset_prod (f := fun i y => u i + y * (1 - u i)) (f' := fun i => 1 - u i)
      fun i _ => by simpa using ((hasDerivAt_id x).mul_const (1 - u i)).const_add (u i)
  have d2 := (hasDerivAt_pow 4 x).mul dp
  rw [hP] at d1
  have heq := d1.unique d2
  simp only [smul_eq_mul] at heq
  have hU0 : ∀ i, 0 < u i + x * (1 - u i) := by
    intro i
    have h1 : 0 ≤ x * (1 - u i) := mul_nonneg hx.le (sub_nonneg.mpr (hu i).2)
    by_contra hneg
    push_neg at hneg
    have h0 : u i = 0 := by linarith [(hu i).1]
    rw [h0, sub_zero, mul_one] at hneg
    linarith
  -- multiplicar por x
  have hL : ∑ k : Fin (12+1), (k.val:ℝ) * coefMonomios 4 s u k.val * x^k.val =
      x * ∑ k : Fin (12+1), coefMonomios 4 s u k.val * ((k.val:ℝ) * x^(k.val - 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · rw [hk]; simp
    · obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, pow_succ]
      ring
  have hE : ∀ i ∈ s, (∏ j ∈ s.erase i, (u j + x * (1 - u j))) =
      (∏ j ∈ s, (u j + x * (1 - u j))) / (u i + x * (1 - u i)) := by
    intro i hi
    rw [← mul_prod_erase s _ hi]
    field_simp [(hU0 i).ne']
  set P := ∏ j ∈ s, (u j + x * (1 - u j)) with hPdef
  have key : x^4 * P * ∑ i ∈ s, (1 - u i / (u i + x * (1 - u i))) =
      x^5 * ∑ i ∈ s, (∏ j ∈ s.erase i, (u j + x * (1 - u j))) * (1 - u i) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [hE i hi]
    field_simp [(hU0 i).ne']
    ring
  rw [hL, heq, fdc_poli 4 12 s u hs]
  have e43 : (4:ℕ) - 1 = 3 := rfl
  rw [e43, Nat.cast_ofNat]
  calc x * ((4:ℝ) * x ^ 3 * P + x ^ 4 * ∑ i ∈ s, (∏ j ∈ s.erase i, (u j + x * (1 - u j))) *
        (1 - u i)) = x^4 * P * 4 + x^5 * ∑ i ∈ s, (∏ j ∈ s.erase i, (u j + x * (1 - u j))) *
        (1 - u i) := by ring
    _ = x^4 * P * (4 + ∑ i ∈ s, (1 - u i / (u i + x * (1 - u i)))) := by rw [← key]; ring

/-! ## Vacancia prevista u/U(x) y tasa de muerte prevista -/

/-- u/U(x) con U = u + x(1−u): `vacRef n j x = fdc_ur x (vacLinea n j)`. -/
def fdc_ur (x a : ℝ) : ℝ := a / (a + x * (1 - a))

theorem fdc_urRango {x a : ℝ} (hx : 0 < x) (x1 : x ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) :
    0 ≤ fdc_ur x a ∧ fdc_ur x a ≤ 1 := by
  have hU : x ≤ a + x * (1 - a) := by nlinarith
  have hU0 : 0 < a + x * (1 - a) := hx.trans_le hU
  unfold fdc_ur
  refine ⟨div_nonneg ha.1 hU0.le, (div_le_one hU0).mpr ?_⟩
  nlinarith

theorem fdc_urLip {x a a' : ℝ} (hx : 0 < x) (x1 : x ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1)
    (ha' : 0 ≤ a' ∧ a' ≤ 1) : |fdc_ur x a - fdc_ur x a'| ≤ |a - a'| / x := by
  have hU : x ≤ a + x * (1 - a) := by nlinarith
  have hU' : x ≤ a' + x * (1 - a') := by nlinarith
  have hU0 : 0 < a + x * (1 - a) := hx.trans_le hU
  have hU0' : 0 < a' + x * (1 - a') := hx.trans_le hU'
  unfold fdc_ur
  rw [div_sub_div _ _ hU0.ne' hU0'.ne']
  have hnum : a * (a' + x * (1 - a')) - (a + x * (1 - a)) * a' = x * (a - a') := by ring
  rw [hnum, abs_div, abs_mul, abs_of_pos hx, abs_of_pos (mul_pos hU0 hU0'),
    div_le_div_iff₀ (mul_pos hU0 hU0') hx]
  have hxx : x * x ≤ (a + x * (1 - a)) * (a' + x * (1 - a')) :=
    mul_le_mul hU hU' hx.le hU0.le
  calc x * |a - a'| * x = |a - a'| * (x * x) := by ring
    _ ≤ |a - a'| * ((a + x * (1 - a)) * (a' + x * (1 - a'))) :=
        mul_le_mul_of_nonneg_left hxx (abs_nonneg _)

/-- Tasa de muerte prevista de un cuadro centrado en y, por paso y unidad de peso:
4 por sus filas y columnas y 1 − u/U por cada oblicua de un vértice del patrón. -/
def fdc_tasa (T : Patron) (x : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  4 + ∑ v ∈ factoresVertice T, (1 - fdc_ur x (vacVertice y v))

theorem fdc_cardFactores (T : Patron) : (factoresVertice T).card ≤ 8 := by
  have : T.card ≤ 4 := by simpa using card_le_univ T
  simp only [factoresVertice, card_product, card_univ, Fintype.card_bool]
  omega

theorem fdc_tasaRango (T : Patron) {x : ℝ} (hx : 0 < x) (x1 : x ≤ 1) (y : Fin 4 → ℝ) :
    0 ≤ fdc_tasa T x y ∧ fdc_tasa T x y ≤ 12 := by
  have h1 : ∀ v ∈ factoresVertice T, 0 ≤ 1 - fdc_ur x (vacVertice y v) ∧
      1 - fdc_ur x (vacVertice y v) ≤ 1 := by
    intro v _
    have := fdc_urRango hx x1 (fm_vertice y v)
    constructor <;> linarith
  have h8 : (∑ v ∈ factoresVertice T, (1 - fdc_ur x (vacVertice y v))) ≤ 8 := by
    calc _ ≤ ∑ _v ∈ factoresVertice T, (1:ℝ) := sum_le_sum fun v hv => (h1 v hv).2
      _ = ((factoresVertice T).card : ℝ) := by simp
      _ ≤ 8 := by exact_mod_cast fdc_cardFactores T
  unfold fdc_tasa
  constructor
  · linarith [sum_nonneg fun v hv => (h1 v hv).1]
  · linarith

/-- Identidad de Euler en el punto y: el peso de grado k por k es la densidad por la tasa. -/
theorem fdc_eulerPunto (T : Patron) {x : ℝ} (hx : 0 < x) (y : Fin 4 → ℝ) :
    ∑ k : Fin (12+1), (k.val:ℝ) * coefMonomios 4 (factoresVertice T) (vacVertice y) k.val * x^k.val =
      (∑ k : Fin (12+1), coefMonomios 4 (factoresVertice T) (vacVertice y) k.val * x^k.val) *
        fdc_tasa T x y := by
  have hT : 4 + (factoresVertice T).card ≤ 12 := by have := fdc_cardFactores T; omega
  rw [fdc_euler _ _ hT hx (fm_vertice y)]
  rfl

/-! ## Regularidad de las vacancias de referencia -/

theorem fdc_recorte (a b : ℝ) : |recorteUnidad a - recorteUnidad b| ≤ |a - b| := by
  unfold recorteUnidad
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- Las vacancias de referencia son lipschitzianas, en las dos ramas de la elección del perfil. -/
theorem fdc_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ (∀ a b, |vacDif a - vacDif b| ≤ K * |a - b|) ∧
    ∀ a b, |vacSum a - vacSum b| ≤ K * |a - b| := by
  unfold vacDif vacSum perfilFisico
  split
  next h =>
    obtain ⟨K, -, -, h3, h4⟩ := h.choose_spec.lipschitz
    refine ⟨K, K.2, fun a b => (fdc_recorte _ _).trans ?_, fun a b => (fdc_recorte _ _).trans ?_⟩
    · simpa [Real.dist_eq] using h3.dist_le_mul a b
    · simpa [Real.dist_eq] using h4.dist_le_mul a b
  next =>
    exact ⟨0, le_rfl, fun a b => by simp [perfilTrivial], fun a b => by simp [perfilTrivial]⟩

/-- Ancho de una caja: cada coordenada varía a lo sumo 1/(m+1). -/
theorem fdc_ancho {m : ℕ} {u : Caja (m+1)} {y y' : Fin 4 → ℝ}
    (hy : y ∈ Set.Icc (cajaInf m u) (cajaSup m u)) (hy' : y' ∈ Set.Icc (cajaInf m u) (cajaSup m u))
    (i : Fin 4) : |y i - y' i| ≤ 1/((m:ℝ)+1) := by
  have hs : cajaSup m u i = cajaInf m u i + 1/((m:ℝ)+1) := by
    fin_cases i <;> simp [cajaInf, cajaSup, fm_extremoPaso]
  have h1 := hy.1 i
  have h2 := hy.2 i
  have h3 := hy'.1 i
  have h4 := hy'.2 i
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem fdc_verticeLip {K δ : ℝ} (hK : (∀ a b, |vacDif a - vacDif b| ≤ K * |a - b|) ∧
    ∀ a b, |vacSum a - vacSum b| ≤ K * |a - b|) (hK0 : 0 ≤ K) {y y' : Fin 4 → ℝ}
    (hyy : ∀ i, |y i - y' i| ≤ δ) (v : Esquina × Bool) :
    |vacVertice y v - vacVertice y' v| ≤ K * (2 * δ) := by
  unfold vacVertice
  generalize (if v.1.1 = true then (1:Fin 4) else 0) = i₁
  generalize (if v.1.2 = true then (3:Fin 4) else 2) = i₂
  have h1 := hyy i₁
  have h2 := hyy i₂
  by_cases hv : v.2 = true
  · simp only [hv, if_true]
    refine (hK.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    calc _ = |(y i₁ - y' i₁) + (y i₂ - y' i₂)| := by ring_nf
      _ ≤ _ := abs_add _ _
      _ ≤ 2 * δ := by linarith
  · simp only [hv, if_false]
    refine (hK.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    calc _ = |(y i₁ - y' i₁) - (y i₂ - y' i₂)| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ 2 * δ := by linarith

/-- Oscilación de la tasa prevista entre dos puntos cercanos. -/
theorem fdc_oscTasa (T : Patron) {x b K δ : ℝ} (hb : 0 < b) (hbx : b ≤ x) (x1 : x ≤ 1)
    (hK : (∀ a b, |vacDif a - vacDif b| ≤ K * |a - b|) ∧ ∀ a b, |vacSum a - vacSum b| ≤ K * |a - b|)
    (hK0 : 0 ≤ K) (hδ : 0 ≤ δ) {y y' : Fin 4 → ℝ} (hyy : ∀ i, |y i - y' i| ≤ δ) :
    |fdc_tasa T x y - fdc_tasa T x y'| ≤ 16 * K * δ / b := by
  have hx : 0 < x := hb.trans_le hbx
  have hv : ∀ v ∈ factoresVertice T, |(1 - fdc_ur x (vacVertice y v)) -
      (1 - fdc_ur x (vacVertice y' v))| ≤ 2 * K * δ / b := by
    intro v _
    rw [show (1 - fdc_ur x (vacVertice y v)) - (1 - fdc_ur x (vacVertice y' v)) =
      -(fdc_ur x (vacVertice y v) - fdc_ur x (vacVertice y' v)) by ring, abs_neg]
    refine (fdc_urLip hx x1 (fm_vertice y v) (fm_vertice y' v)).trans ?_
    have h1 := fdc_verticeLip hK hK0 hyy v
    calc |vacVertice y v - vacVertice y' v| / x ≤ K * (2 * δ) / x :=
          div_le_div_of_nonneg_right h1 hx.le
      _ ≤ K * (2 * δ) / b := div_le_div_of_nonneg_left (by positivity) hb hbx
      _ = 2 * K * δ / b := by ring
  unfold fdc_tasa
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  calc _ ≤ ∑ v ∈ factoresVertice T, |(1 - fdc_ur x (vacVertice y v)) -
        (1 - fdc_ur x (vacVertice y' v))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ factoresVertice T, 2 * K * δ / b := sum_le_sum hv
    _ = ((factoresVertice T).card : ℝ) * (2 * K * δ / b) := by simp
    _ ≤ 8 * (2 * K * δ / b) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast fdc_cardFactores T) (by positivity)
    _ = 16 * K * δ / b := by ring

/-! ## Comparación de la derivada de la referencia con la tasa, caja a caja -/

theorem fdc_contCoefCaja (T : Patron) (k : ℕ) :
    Continuous (fun y : Fin 4 → ℝ => coefMonomios 4 (factoresVertice T) (vacVertice y) k) :=
  fm_contCoef 4 _ (fun y v => vacVertice y v) fm_contVertice k

/-- Si la tasa oscila a lo sumo `osc` alrededor de c₀ en la caja, la derivada de la referencia
(Σ k w_k x^k) está entre (c₀ ∓ osc) veces la referencia. -/
theorem fdc_integral (m : ℕ) (T : Patron) (u : Caja (m+1)) {x : ℝ} (hx : 0 < x) {c₀ osc : ℝ}
    (hosc : ∀ y ∈ Set.Icc (cajaInf m u) (cajaSup m u), |fdc_tasa T x y - c₀| ≤ osc) :
    (c₀ - osc) * ∑ k : Fin (12+1), pesoCaja m T u k * x^k.val ≤
      ∑ k : Fin (12+1), (k.val:ℝ) * pesoCaja m T u k * x^k.val ∧
    ∑ k : Fin (12+1), (k.val:ℝ) * pesoCaja m T u k * x^k.val ≤
      (c₀ + osc) * ∑ k : Fin (12+1), pesoCaja m T u k * x^k.val := by
  set B := Set.Icc (cajaInf m u) (cajaSup m u) with hB
  set φ : (Fin 4 → ℝ) → ℝ := fun y =>
    ∑ k : Fin (12+1), coefMonomios 4 (factoresVertice T) (vacVertice y) k.val * x^k.val with hφ
  set ψ : (Fin 4 → ℝ) → ℝ := fun y =>
    ∑ k : Fin (12+1), (k.val:ℝ) * coefMonomios 4 (factoresVertice T) (vacVertice y) k.val *
      x^k.val with hψ
  have cφ : Continuous φ := continuous_finset_sum _ fun k _ =>
    (fdc_contCoefCaja T k.val).mul continuous_const
  have cψ : Continuous ψ := continuous_finset_sum _ fun k _ =>
    (continuous_const.mul (fdc_contCoefCaja T k.val)).mul continuous_const
  have e1 : ∑ k : Fin (12+1), pesoCaja m T u k * x^k.val = ∫ y in B, φ y := by
    rw [hφ, MeasureTheory.integral_finset_sum]
    · refine sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_mul_const]
      rfl
    · intro k _
      exact ((fdc_contCoefCaja T k.val).mul continuous_const).integrableOn_Icc
  have e2 : ∑ k : Fin (12+1), (k.val:ℝ) * pesoCaja m T u k * x^k.val = ∫ y in B, ψ y := by
    rw [hψ, MeasureTheory.integral_finset_sum]
    · refine sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      rfl
    · intro k _
      exact ((continuous_const.mul (fdc_contCoefCaja T k.val)).mul continuous_const).integrableOn_Icc
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => sum_nonneg fun k _ =>
    mul_nonneg (fm_coefPos _ _ _ (fm_vertice y) _) (pow_nonneg hx.le _)
  have hψφ : ∀ y, ψ y = φ y * fdc_tasa T x y := fun y => fdc_eulerPunto T hx y
  rw [e1, e2, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  constructor
  · refine MeasureTheory.setIntegral_mono_on (continuous_const.mul cφ).integrableOn_Icc
      cψ.integrableOn_Icc measurableSet_Icc fun y hy => ?_
    rw [hψφ y, mul_comm]
    have := (abs_sub_le_iff.mp (hosc y hy)).2
    exact mul_le_mul_of_nonneg_left (by linarith) (hφ0 y)
  · refine MeasureTheory.setIntegral_mono_on cψ.integrableOn_Icc
      (continuous_const.mul cφ).integrableOn_Icc measurableSet_Icc fun y hy => ?_
    rw [hψφ y, mul_comm (c₀ + osc)]
    have := (abs_sub_le_iff.mp (hosc y hy)).1
    exact mul_le_mul_of_nonneg_left (by linarith) (hφ0 y)

/-! ## Líneas de un cuadro -/

/-- Oblicua del vértice v = (p, familia) de un cuadro: de diferencia si la familia es false. -/
def fdc_lineaV {n : ℕ} (x : Cuadro n) (v : Esquina × Bool) : ℕ :=
  if v.2 then 4*n + (ReinasEnergia.idA (x.1 v.1.1) (x.2 v.1.2)).val
  else 2*n + (ReinasEnergia.idD (x.1 v.1.1) (x.2 v.1.2)).val

/-- Líneas cuya ocupación destruye el cuadro: filas, columnas y oblicuas de los vértices de T. -/
def fdc_lineas {n : ℕ} (T : Patron) (x : Cuadro n) : Finset ℕ :=
  (univ.image (fun a => (x.1 a).val) ∪ univ.image (fun b => n + (x.2 b).val)) ∪
    (factoresVertice T).image (fdc_lineaV x)

theorem fdc_lineaVMem {n : ℕ} (x : Cuadro n) (v : Esquina × Bool) :
    fdc_lineaV x v ∈ visto x v.1 := by
  unfold fdc_lineaV visto cuatro
  split_ifs <;> simp

theorem fdc_lineaVCota {n : ℕ} (x : Cuadro n) (v : Esquina × Bool) :
    2*n ≤ fdc_lineaV x v ∧ fdc_lineaV x v < 6*n ∧ (fdc_lineaV x v < 4*n ↔ v.2 = false) := by
  unfold fdc_lineaV
  have h1 := (ReinasEnergia.idA (x.1 v.1.1) (x.2 v.1.2)).isLt
  have h2 := (ReinasEnergia.idD (x.1 v.1.1) (x.2 v.1.2)).isLt
  cases v.2 <;> simp <;> omega

theorem fdc_vistoSub {n : ℕ} (T : Patron) (x : Cuadro n) {p : Esquina} (hp : p ∈ T) :
    visto x p ⊆ fdc_lineas T x := by
  intro l hl
  unfold visto cuatro at hl
  simp only [mem_insert, mem_singleton] at hl
  unfold fdc_lineas
  simp only [mem_union, mem_image, mem_univ, true_and]
  rcases hl with h | h | h | h
  · exact .inl (.inl ⟨p.1, h.symm⟩)
  · exact .inl (.inr ⟨p.2, h.symm⟩)
  · refine .inr ⟨(p, false), mem_product.mpr ⟨hp, mem_univ _⟩, ?_⟩
    simp [fdc_lineaV, h]
  · refine .inr ⟨(p, true), mem_product.mpr ⟨hp, mem_univ _⟩, ?_⟩
    simp [fdc_lineaV, h]

theorem fdc_lineasSub {n : ℕ} {L : Finset ℕ} {T : Patron} {x : Cuadro n}
    (hx : x ∈ cuadros n L T) : fdc_lineas T x ⊆ L := by
  obtain ⟨-, hr, hc, hp⟩ := (mem_filter.mp hx).2
  intro l hl
  unfold fdc_lineas at hl
  simp only [mem_union, mem_image, mem_univ, true_and] at hl
  rcases hl with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨v, hv, rfl⟩
  · exact hr a
  · exact hc b
  · exact hp v.1 (mem_product.mp hv).1 (fdc_lineaVMem x v)

/-- Un cuadro vivo se pierde al ocupar una casilla si y sólo si ésta toca alguna de sus líneas. -/
theorem fdc_muere {n : ℕ} {L : Finset ℕ} {T : Patron} {x : Cuadro n} (hx : x ∈ cuadros n L T)
    (c : Finset ℕ) : x ∈ cuadros n (L \ c) T ↔ ∀ l ∈ fdc_lineas T x, l ∉ c := by
  obtain ⟨ho, hr, hc, hp⟩ := (mem_filter.mp hx).2
  constructor
  · intro hx' l hl
    exact (mem_sdiff.mp (fdc_lineasSub hx' hl)).2
  · intro h
    refine mem_filter.mpr ⟨mem_univ _, ho, fun a => mem_sdiff.mpr ⟨hr a, h _ ?_⟩,
      fun b => mem_sdiff.mpr ⟨hc b, h _ ?_⟩, fun p hpT => fun l hl =>
        mem_sdiff.mpr ⟨hp p hpT hl, h _ (fdc_vistoSub T x hpT hl)⟩⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem (fun a => (x.1 a).val) (mem_univ a)))
    · exact mem_union_left _ (mem_union_right _
        (mem_image_of_mem (fun b => n + (x.2 b).val) (mem_univ b)))

/-- Suma sobre las líneas de un cuadro ordinario: filas, columnas y oblicuas de los vértices. -/
theorem fdc_sumaLineas {n : ℕ} (T : Patron) {x : Cuadro n} (ho : ordinario x) (f : ℕ → ℝ) :
    ∑ l ∈ fdc_lineas T x, f l = (∑ a : Bool, f (x.1 a).val) + (∑ b : Bool, f (n + (x.2 b).val)) +
      ∑ v ∈ factoresVertice T, f (fdc_lineaV x v) := by
  obtain ⟨h1, h2, h3, h4⟩ := ho
  have d1 : Disjoint (univ.image (fun a => (x.1 a).val)) (univ.image (fun b => n + (x.2 b).val)) := by
    rw [disjoint_left]
    intro l hl hl'
    obtain ⟨a, -, rfl⟩ := mem_image.mp hl
    obtain ⟨b, -, e⟩ := mem_image.mp hl'
    have := (x.1 a).isLt
    omega
  have d2 : Disjoint (univ.image (fun a => (x.1 a).val) ∪ univ.image (fun b => n + (x.2 b).val))
      ((factoresVertice T).image (fdc_lineaV x)) := by
    rw [disjoint_left]
    intro l hl hl'
    obtain ⟨v, -, rfl⟩ := mem_image.mp hl'
    have := (fdc_lineaVCota x v).1
    rcases mem_union.mp hl with h | h
    · obtain ⟨a, -, e⟩ := mem_image.mp h
      have := (x.1 a).isLt
      omega
    · obtain ⟨b, -, e⟩ := mem_image.mp h
      have := (x.2 b).isLt
      omega
  unfold fdc_lineas
  rw [sum_union d2, sum_union d1]
  rw [sum_image (fun a _ a' _ e => h1 (Fin.ext e)),
    sum_image (fun b _ b' _ e => h2 (Fin.ext (by omega))),
    sum_image ?_]
  rintro ⟨p, d⟩ - ⟨p', d'⟩ - e
  cases d <;> cases d' <;> simp only [fdc_lineaV, Bool.false_eq_true, if_false, if_true] at e
  · have : p = p' := h3 (Fin.ext (show (ReinasEnergia.idD (x.1 p.1) (x.2 p.2)).val =
      (ReinasEnergia.idD (x.1 p'.1) (x.2 p'.2)).val by omega))
    rw [this]
  · have := (ReinasEnergia.idD (x.1 p.1) (x.2 p.2)).isLt
    omega
  · have := (ReinasEnergia.idD (x.1 p'.1) (x.2 p'.2)).isLt
    omega
  · have : p = p' := h4 (Fin.ext (show (ReinasEnergia.idA (x.1 p.1) (x.2 p.2)).val =
      (ReinasEnergia.idA (x.1 p'.1) (x.2 p'.2)).val by omega))
    rw [this]

theorem fdc_cardLineas {n : ℕ} (T : Patron) (x : Cuadro n) : (fdc_lineas T x).card ≤ 12 := by
  unfold fdc_lineas
  refine (card_union_le _ _).trans ?_
  have e1 := card_union_le (univ.image (fun a => (x.1 a).val)) (univ.image (fun b => n + (x.2 b).val))
  have e2 : (univ.image (fun a => (x.1 a).val)).card ≤ 2 := (card_image_le).trans (by simp)
  have e3 : (univ.image (fun b => n + (x.2 b).val)).card ≤ 2 := (card_image_le).trans (by simp)
  have e4 : ((factoresVertice T).image (fdc_lineaV x)).card ≤ 8 := by
    refine card_image_le.trans ?_
    have : T.card ≤ 4 := by simpa using card_le_univ T
    simp only [factoresVertice, card_product, card_univ, Fintype.card_bool]
    omega
  omega

/-! ## Sumas sobre las casillas vivas -/

/-- Las jugadas legales son las casillas de cuatro líneas de la máscara viva. -/
theorem fdc_sumaCeldas {n t : ℕ} (π : OrdenFila n) (z : Posicion n) (g : Finset ℕ → ℝ) :
    ∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, g (cuatro r k) =
      ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => S.card = 4), g S := by
  have hset : (atomos n (vivas π t z)).filter (fun S => S.card = 4) =
      (filasRuta π t)ᶜ.biUnion (fun r => (columnasDe π t z r).image (cuatro r)) := by
    ext S
    simp only [mem_filter, mem_biUnion, mem_image]
    constructor
    · rintro ⟨hS, h4⟩
      rcases (memAtomo.mp hS).2 with ⟨i, j, rfl⟩ | ⟨k, _, _, rfl⟩
      · obtain ⟨hi, hj⟩ := (atomoCelda i j).mp hS
        exact ⟨i, hi, j, hj, rfl⟩
      · simp at h4
    · rintro ⟨r, hr, k, hk, rfl⟩
      exact ⟨(atomoCelda r k).mpr ⟨hr, hk⟩, cardCuatro r k⟩
  rw [hset, sum_biUnion]
  · refine sum_congr rfl fun r _ => ?_
    rw [sum_image fun k _ k' _ e => (cuatroIgual e).2]
  · intro r _ r' _ hrr'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro S hS hS'
    obtain ⟨k, _, rfl⟩ := mem_image.mp hS
    obtain ⟨k', _, e⟩ := mem_image.mp hS'
    exact hrr' (cuatroIgual e).1.symm

/-- Masa de las casillas de una línea viva: 1 menos su vacancia si es oblicua. -/
theorem fdc_pesoLinea {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso}
    (heq : ∀ j ∈ vivas π t z,
      ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1)
    {l : ℕ} (hl : l ∈ vivas π t z) :
    ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => S.card = 4),
      q S * (if l ∈ S then 1 else 0) = 1 - (if 2*n ≤ l then q {l} else 0) := by
  set A := atomos n (vivas π t z) with hA
  have h1 := heq l hl
  rw [← sum_filter_add_sum_filter_not _ (fun S => S.card = 4)] at h1
  have e1 : ∑ S ∈ A.filter (fun S => S.card = 4), q S * (if l ∈ S then 1 else 0) =
      ∑ S ∈ (A.filter (fun S => l ∈ S)).filter (fun S => S.card = 4), q S := by
    rw [show (A.filter (fun S => l ∈ S)).filter (fun S => S.card = 4) =
        (A.filter (fun S => S.card = 4)).filter (fun S => l ∈ S) by
      ext S; simp only [mem_filter]; tauto]
    rw [sum_filter (fun S => l ∈ S) (fun S => q S)]
    simp only [mul_ite, mul_one, mul_zero]
  have hl6 : l < 6*n := mem_range.mp (caben π t z hl)
  have e2 : ∑ S ∈ (A.filter (fun S => l ∈ S)).filter (fun S => ¬ S.card = 4), q S =
      if 2*n ≤ l then q {l} else 0 := by
    split_ifs with h2
    · have hs : (A.filter (fun S => l ∈ S)).filter (fun S => ¬ S.card = 4) = {{l}} := by
        ext S
        simp only [mem_filter, mem_singleton, hA, memAtomo]
        constructor
        · rintro ⟨⟨⟨_, ⟨i, j, rfl⟩ | ⟨k, _, _, rfl⟩⟩, hlS⟩, h4⟩
          · exact absurd (cardCuatro i j) h4
          · rw [mem_singleton] at hlS
            rw [hlS]
        · rintro rfl
          refine ⟨⟨⟨singleton_subset_iff.mpr hl, .inr ⟨l, h2, hl6, rfl⟩⟩, mem_singleton_self l⟩, ?_⟩
          simp
      rw [hs, sum_singleton]
    · refine sum_eq_zero fun S hS => ?_
      exfalso
      simp only [mem_filter, hA, memAtomo] at hS
      obtain ⟨⟨⟨_, ⟨i, j, rfl⟩ | ⟨k, hk, _, rfl⟩⟩, hlS⟩, h4⟩ := hS
      · exact h4 (cardCuatro i j)
      · rw [mem_singleton] at hlS
        omega
  rw [e1]
  linarith

/-! ## Cotas de Bonferroni para la muerte de un cuadro -/

theorem fdc_offDiagFiltro (s c : Finset ℕ) :
    s.offDiag.filter (fun p => p.1 ∈ c ∧ p.2 ∈ c) = (s.filter (fun l => l ∈ c)).offDiag := by
  ext p
  simp only [mem_filter, mem_offDiag]
  tauto

/-- Indicador de que una casilla toca alguna línea de Λ, entre las dos cotas de Bonferroni. -/
theorem fdc_bonferroni (Λ c : Finset ℕ) :
    (∑ l ∈ Λ, (if l ∈ c then (1:ℝ) else 0)) -
        ∑ p ∈ Λ.offDiag, (if p.1 ∈ c ∧ p.2 ∈ c then (1:ℝ) else 0) ≤
      (if ∃ l ∈ Λ, l ∈ c then (1:ℝ) else 0) ∧
    (if ∃ l ∈ Λ, l ∈ c then (1:ℝ) else 0) ≤ ∑ l ∈ Λ, (if l ∈ c then (1:ℝ) else 0) := by
  have e1 : (∑ l ∈ Λ, (if l ∈ c then (1:ℝ) else 0)) = ((Λ.filter (fun l => l ∈ c)).card : ℝ) := by
    rw [card_filter]; push_cast; rfl
  have e2 : (∑ p ∈ Λ.offDiag, (if p.1 ∈ c ∧ p.2 ∈ c then (1:ℝ) else 0)) =
      (((Λ.filter (fun l => l ∈ c)).card * (Λ.filter (fun l => l ∈ c)).card -
        (Λ.filter (fun l => l ∈ c)).card : ℕ) : ℝ) := by
    rw [← offDiag_card, ← fdc_offDiagFiltro, card_filter]
    push_cast
    rfl
  have e3 : (∃ l ∈ Λ, l ∈ c) ↔ 0 < (Λ.filter (fun l => l ∈ c)).card := by
    rw [card_pos, filter_nonempty_iff]
  rw [e1, e2]
  set N := (Λ.filter (fun l => l ∈ c)).card with hN
  have hNN : N ≤ N * N := Nat.le_mul_self N
  rw [Nat.cast_sub hNN]
  push_cast
  by_cases h : ∃ l ∈ Λ, l ∈ c
  · rw [if_pos h]
    have hpos : 1 ≤ N := e3.mp h
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hpos
    constructor <;> nlinarith
  · rw [if_neg h]
    have hz : N = 0 := by
      by_contra hne
      exact h (e3.mpr (Nat.pos_of_ne_zero hne))
    rw [hz]
    simp

/-- Dos líneas distintas pasan a lo sumo por una casilla. -/
theorem fdc_parCeldas {n : ℕ} (A : Finset (Finset ℕ)) (hA : ∀ S ∈ A, ∃ i j : Fin n, S = cuatro i j)
    {l l' : ℕ} (hll : l ≠ l') : (A.filter (fun S => l ∈ S ∧ l' ∈ S)).card ≤ 1 := by
  refine card_le_one.mpr fun S hS S' hS' => ?_
  obtain ⟨hSA, hl, hl'⟩ := mem_filter.mp hS
  obtain ⟨hSA', hm, hm'⟩ := mem_filter.mp hS'
  obtain ⟨i, j, rfl⟩ := hA S hSA
  obtain ⟨i', j', rfl⟩ := hA S' hSA'
  by_contra hne
  have hij : (i, j) ≠ (i', j') := fun e => hne (by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2])
  have hc := encuentro i j i' j' hij
  have h2 : ({l, l'} : Finset ℕ) ⊆ cuatro i j ∩ cuatro i' j' := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_inter.mpr ⟨hl, hm⟩
    · exact mem_inter.mpr ⟨hl', hm'⟩
  have := card_le_card h2
  rw [card_pair hll] at this
  omega

/-! ## Muerte de un cuadro por paso -/

/-- Masa de las jugadas legales que destruyen el cuadro x. -/
def fdc_muerte {n : ℕ} (q : Peso) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (T : Patron)
    (x : Cuadro n) : ℝ :=
  ∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r,
    q (cuatro r k) * (if x ∈ cuadros n (vivas π t z \ cuatro r k) T then 0 else 1)

/-- Identidad de la muerte con las vacancias, salvo las casillas que tocan dos líneas del cuadro. -/
theorem fdc_muerteCota {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C' : ℝ}
    (hpos : ∀ S ∈ atomos n (vivas π t z), 0 < q S)
    (heq : ∀ j ∈ vivas π t z,
      ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1)
    (hdif : ∀ i j : Fin n, cuatro i j ⊆ vivas π t z → q (cuatro i j) ≤ C') (hC' : 0 ≤ C')
    (T : Patron) {x : Cuadro n} (hx : x ∈ cuadros n (vivas π t z) T) :
    |fdc_muerte q π t z T x - (4 + ∑ v ∈ factoresVertice T, (1 - q {fdc_lineaV x v}))| ≤
      144 * C' := by
  set L := vivas π t z with hL
  set A := (atomos n L).filter (fun S => S.card = 4) with hA
  set Λ := fdc_lineas T x with hΛ
  have hq0 : ∀ S ∈ A, 0 ≤ q S := fun S hS => (hpos S (mem_filter.mp hS).1).le
  have hcel : ∀ S ∈ A, ∃ i j : Fin n, S = cuatro i j := by
    intro S hS
    obtain ⟨hS1, h4⟩ := mem_filter.mp hS
    rcases (memAtomo.mp hS1).2 with ⟨i, j, rfl⟩ | ⟨k, _, _, rfl⟩
    · exact ⟨i, j, rfl⟩
    · simp at h4
  -- La muerte como suma sobre las casillas vivas.
  have e1 : fdc_muerte q π t z T x =
      ∑ S ∈ A, q S * (if ∃ l ∈ Λ, l ∈ S then 1 else 0) := by
    unfold fdc_muerte
    rw [fdc_sumaCeldas π z (fun S => q S * (if x ∈ cuadros n (L \ S) T then 0 else 1))]
    refine sum_congr rfl fun S _ => ?_
    congr 1
    by_cases hS : ∃ l ∈ Λ, l ∈ S
    · have hno : x ∉ cuadros n (L \ S) T := fun h' => by
        obtain ⟨l, hl, hlS⟩ := hS
        exact (fdc_muere hx S).mp h' l hl hlS
      rw [if_neg hno, if_pos hS]
    · have hsi : x ∈ cuadros n (L \ S) T := (fdc_muere hx S).mpr (by push_neg at hS; exact hS)
      rw [if_pos hsi, if_neg hS]
  -- Peso de las líneas del cuadro.
  have hW : ∑ l ∈ Λ, ∑ S ∈ A, q S * (if l ∈ S then 1 else 0) =
      4 + ∑ v ∈ factoresVertice T, (1 - q {fdc_lineaV x v}) := by
    rw [sum_congr rfl fun l hl => fdc_pesoLinea heq (fdc_lineasSub hx hl)]
    rw [fdc_sumaLineas T (mem_filter.mp hx).2.1]
    have r1 : ∀ a : Bool, (1:ℝ) - (if 2*n ≤ (x.1 a).val then q {(x.1 a).val} else 0) = 1 := by
      intro a
      rw [if_neg (by have := (x.1 a).isLt; omega), sub_zero]
    have r2 : ∀ b : Bool, (1:ℝ) - (if 2*n ≤ n + (x.2 b).val then q {n + (x.2 b).val} else 0) = 1 := by
      intro b
      rw [if_neg (by have := (x.2 b).isLt; omega), sub_zero]
    have r3 : ∀ v ∈ factoresVertice T, (1:ℝ) - (if 2*n ≤ fdc_lineaV x v then q {fdc_lineaV x v}
        else 0) = 1 - q {fdc_lineaV x v} := by
      intro v _
      rw [if_pos (fdc_lineaVCota x v).1]
    simp only [r1, r2]
    rw [sum_congr rfl r3]
    simp only [Fintype.sum_bool]
    ring
  -- Cota por pares de líneas.
  have hpar : ∀ p ∈ Λ.offDiag,
      ∑ S ∈ A, q S * (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) ≤ C' := by
    intro p hp
    have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    calc _ ≤ ∑ _S ∈ A.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), C' := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨i, j, rfl⟩ := hcel S (mem_filter.mp hS).1
          exact hdif i j (memAtomo.mp (mem_filter.mp (mem_filter.mp hS).1).1).1
      _ = (A.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card * C' := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * C' := mul_le_mul_of_nonneg_right
          (by exact_mod_cast fdc_parCeldas A hcel hne) hC'
      _ = C' := one_mul _
  have hoff : (Λ.offDiag.card : ℝ) ≤ 144 := by
    have h1 : Λ.offDiag.card ≤ Λ.card * Λ.card := by rw [offDiag_card]; omega
    have h2 := fdc_cardLineas T x
    have h3 : Λ.card * Λ.card ≤ 144 := by nlinarith
    exact_mod_cast h1.trans h3
  -- Bonferroni.
  have up : fdc_muerte q π t z T x ≤ ∑ l ∈ Λ, ∑ S ∈ A, q S * (if l ∈ S then 1 else 0) := by
    rw [e1, sum_comm]
    refine sum_le_sum fun S hS => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (fdc_bonferroni Λ S).2 (hq0 S hS)
  have lo : (∑ l ∈ Λ, ∑ S ∈ A, q S * (if l ∈ S then 1 else 0)) -
      ∑ p ∈ Λ.offDiag, ∑ S ∈ A, q S * (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) ≤
      fdc_muerte q π t z T x := by
    rw [e1, sum_comm, sum_comm (s := Λ.offDiag), ← sum_sub_distrib]
    refine sum_le_sum fun S hS => ?_
    rw [← mul_sum, ← mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (fdc_bonferroni Λ S).1 (hq0 S hS)
  have lo2 : ∑ p ∈ Λ.offDiag, ∑ S ∈ A, q S * (if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0) ≤ 144 * C' :=
    calc _ ≤ ∑ _p ∈ Λ.offDiag, C' := sum_le_sum hpar
      _ = Λ.offDiag.card * C' := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 144 * C' := mul_le_mul_of_nonneg_right hoff hC'
  rw [← hW, abs_sub_le_iff]
  constructor <;> linarith

/-! ## Recuento de los cuadros por oblicua -/

/-- Cada oblicua es la de un vértice dado en a lo sumo n³ cuadros. -/
theorem fdc_cuentaVac {n : ℕ} (L : Finset ℕ) (T : Patron) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    {v : Esquina × Bool} (hv : v ∈ factoresVertice T) :
    ∑ x ∈ cuadros n L T, f (fdc_lineaV x v) ≤
      (n:ℝ)^3 * ∑ j ∈ L.filter (fun j => 2*n ≤ j), f j := by
  set C := cuadros n L T
  rw [sum_comp]
  have hsub : C.image (fun x => fdc_lineaV x v) ⊆ L.filter (fun j => 2*n ≤ j) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain ⟨-, -, -, hp⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨hp v.1 (mem_product.mp hv).1 (fdc_lineaVMem x v), (fdc_lineaVCota x v).1⟩
  have hcard : ∀ j ∈ C.image (fun x => fdc_lineaV x v),
      ((C.filter (fun x => fdc_lineaV x v = j)).card : ℝ) ≤ (n:ℝ)^3 := by
    intro j hj
    obtain ⟨x₀, -, rfl⟩ := mem_image.mp hj
    have hs : C.filter (fun x => fdc_lineaV x v = fdc_lineaV x₀ v) ⊆
        (univ : Finset (Cuadro n)).filter
          (fun x => toca (x₀.1 v.1.1) (x₀.2 v.1.2) x (.inr (.inr (v.1, v.2)))) := by
      intro x hx
      have e := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases v with ⟨⟨a, b⟩, d⟩
      cases d
      · simp only [fdc_lineaV, Bool.false_eq_true, if_false] at e
        show ReinasEnergia.idD (x.1 a) (x.2 b) = ReinasEnergia.idD (x₀.1 a) (x₀.2 b)
        exact Fin.ext (by omega)
      · simp only [fdc_lineaV, if_true] at e
        show ReinasEnergia.idA (x.1 a) (x.2 b) = ReinasEnergia.idA (x₀.1 a) (x₀.2 b)
        exact Fin.ext (by omega)
    have := (card_le_card hs).trans (toque _ _ _)
    exact_mod_cast this
  calc ∑ j ∈ C.image (fun x => fdc_lineaV x v), (C.filter (fun x => fdc_lineaV x v = j)).card • f j
      ≤ ∑ j ∈ C.image (fun x => fdc_lineaV x v), (n:ℝ)^3 * f j := by
        refine sum_le_sum fun j hj => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard j hj) (hf j)
    _ ≤ ∑ j ∈ L.filter (fun j => 2*n ≤ j), (n:ℝ)^3 * f j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => mul_nonneg (by positivity) (hf j)
    _ = (n:ℝ)^3 * ∑ j ∈ L.filter (fun j => 2*n ≤ j), f j := by rw [mul_sum]

/-! ## Centro de un cuadro -/

/-- Centros (r₀, r₁, c₀, c₁) de las filas y columnas de un cuadro. -/
def fdc_centro (n : ℕ) (x : Cuadro n) : Fin 4 → ℝ :=
  ![centroCasilla n (x.1 false).val, centroCasilla n (x.1 true).val,
    centroCasilla n (x.2 false).val, centroCasilla n (x.2 true).val]

/-- La vacancia de referencia de la oblicua de un vértice es la del perfil en su centro. -/
theorem fdc_vacLinea {n : ℕ} (x : Cuadro n) (v : Esquina × Bool) :
    vacLinea n (fdc_lineaV x v) = vacVertice (fdc_centro n x) v := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt (x.1 false).isLt
  rcases v with ⟨⟨a, b⟩, d⟩
  have hrow : fdc_centro n x (if a = true then 1 else 0) = centroCasilla n (x.1 a).val := by
    cases a <;> rfl
  have hcol : fdc_centro n x (if b = true then 3 else 2) = centroCasilla n (x.2 b).val := by
    cases b <;> rfl
  have hr := (x.1 a).isLt
  have hc := (x.2 b).isLt
  cases d
  · have hj : 2*n + (ReinasEnergia.idD (x.1 a) (x.2 b)).val < 4*n := by
      have := (ReinasEnergia.idD (x.1 a) (x.2 b)).isLt; omega
    simp only [vacVertice, Bool.false_eq_true, if_false, hrow, hcol, fdc_lineaV, vacLinea, if_pos hj,
      coordOblicua]
    congr 1
    simp only [ReinasEnergia.idD, centroCasilla]
    rw [Nat.cast_add, Nat.cast_sub (by omega : (x.2 b).val ≤ n + (x.1 a).val)]
    push_cast
    field_simp
    ring
  · have hj : ¬ 4*n + (ReinasEnergia.idA (x.1 a) (x.2 b)).val < 4*n := by omega
    simp only [vacVertice, if_true, hrow, hcol, fdc_lineaV, vacLinea, if_neg hj, coordOblicua]
    congr 1
    simp only [ReinasEnergia.idA, centroCasilla]
    push_cast
    field_simp
    ring

/-- El centro de un cuadro está en la caja que le asigna la partición física. -/
theorem fdc_centroCaja {m n : ℕ} (x : Cuadro n) :
    fdc_centro n x ∈ Set.Icc (cajaInf m (caja (Dfis m n) x)) (cajaSup m (caja (Dfis m n) x)) := by
  have key : ∀ i : Fin n, extremo m (tramoDe m (centroCasilla n i.val)).val ≤ centroCasilla n i.val ∧
      centroCasilla n i.val ≤ extremo m ((tramoDe m (centroCasilla n i.val)).val + 1) := by
    intro i
    have h := fm_centro i.isLt
    have := (fm_tramoDe (m := m) h.1.le h.2 (tramoDe m (centroCasilla n i.val))).mp rfl
    exact ⟨this.1, this.2.le⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  · exact (key (x.1 false)).1
  · exact (key (x.1 true)).1
  · exact (key (x.2 false)).1
  · exact (key (x.2 true)).1
  · exact (key (x.1 false)).2
  · exact (key (x.1 true)).2
  · exact (key (x.2 false)).2
  · exact (key (x.2 true)).2

/-! ## Identidad exacta de la deriva de una parcela -/

/-- Diferencia de recuentos de una caja tras una jugada, como suma de indicadores de muerte. -/
theorem fdc_resta {n : ℕ} (D : DatosTC n) (L : Finset ℕ) (T : Patron) (u : Caja D.p) (r k : Fin n) :
    ((((cuadros n L T).filter (fun x => caja D x = u)).card : ℝ) -
      (((cuadros n (L \ cuatro r k) T).filter (fun x => caja D x = u)).card : ℝ)) =
    ∑ x ∈ (cuadros n L T).filter (fun x => caja D x = u),
      (if x ∈ cuadros n (L \ cuatro r k) T then (0:ℝ) else 1) := by
  set c := cuatro r k
  set S := (cuadros n L T).filter (fun x => caja D x = u)
  have hsub : cuadros n (L \ c) T ⊆ cuadros n L T := (rectas L T r k).1
  have he : (cuadros n (L \ c) T).filter (fun x => caja D x = u) =
      S.filter (fun x => x ∈ cuadros n (L \ c) T) := by
    ext x
    simp only [S, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hsub h1, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  have h1 : ((S.filter (fun x => x ∈ cuadros n (L \ c) T)).card : ℝ) =
      ∑ x ∈ S, if x ∈ cuadros n (L \ c) T then (1:ℝ) else 0 := by
    rw [card_filter]
    push_cast
    rfl
  have h2 : (S.card : ℝ) = ∑ x ∈ S, (1:ℝ) := by simp
  rw [he, h1, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> norm_num

/-- Intercambio de sumas: la pérdida esperada de una caja es la suma de las muertes. -/
theorem fdc_perdida {n t : ℕ} (π : OrdenFila n) (z : Posicion n) (q : Peso) (D : DatosTC n)
    (T : Patron) (u : Caja D.p) :
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k) *
      ((((cuadros n (vivas π t z) T).filter (fun x => caja D x = u)).card : ℝ) -
        (((cuadros n (vivas π t z \ cuatro r k) T).filter (fun x => caja D x = u)).card : ℝ))) =
    ∑ x ∈ (cuadros n (vivas π t z) T).filter (fun x => caja D x = u), fdc_muerte q π t z T x := by
  simp only [fdc_resta, mul_sum]
  rw [sum_congr rfl (fun r _ => sum_comm), sum_comm]
  rfl

/-- Ley exacta de la deriva de la parcela firmada de un patrón cualquiera. -/
theorem fdc_exacta {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ : ℝ}
    (ht : t < n) (hp : Perfil π t z (X.masas π t z) C c γ) (D : DatosTC n) (T : Patron)
    (s : Caja D.p → Bool) :
    (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (cajaFirmada D T s) (vista π (t,z))) r) =
      ∑ u, (signoCaja s u * (-(1/(n:ℝ)^3)) *
        ∑ x ∈ (cuadros n (vivas π t z) T).filter (fun x => caja D x = u),
          fdc_muerte (X.masas π t z) π t z T x +
        signoCaja s u * (-((n:ℝ) * (referencia (D.R T) (fraccion n (t+1)) u -
          referencia (D.R T) (fraccion n t) u))) * ((n-t:ℕ):ℝ)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set q := X.masas π t z with hq
  have hM : (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k)) =
      ((n-t:ℕ):ℝ) := by
    have h := margenFila hp (fun _ => (1:ℝ))
    simp only [mul_one] at h
    rw [h, sum_const, card_compl, Fintype.card_fin, tarjetaRuta π ht.le, nsmul_eq_mul, mul_one]
  have hA : ∀ r ∈ (filasRuta π t)ᶜ, ∀ k, q (cuatro r k) *
      cambio (cajaFirmada D T s) (vista π (t,z)) (inserta π t z r k) =
      ∑ u, (signoCaja s u * (-(1/(n:ℝ)^3)) * (q (cuatro r k) *
        ((((cuadros n (vivas π t z) T).filter (fun x => caja D x = u)).card : ℝ) -
          (((cuadros n (vivas π t z \ cuatro r k) T).filter (fun x => caja D x = u)).card : ℝ))) +
        signoCaja s u * (-((n:ℝ) * (referencia (D.R T) (fraccion n (t+1)) u -
          referencia (D.R T) (fraccion n t) u))) * q (cuatro r k)) := by
    intro r hr k
    unfold cambio
    rw [pc_leeInserta D T s π ht z r k hr, pc_leeCaja, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [pc_obs, pc_obs]
    field_simp
    ring
  unfold fila
  refine (sum_congr rfl fun r hr => sum_congr rfl fun k _ => hA r hr k).trans ?_
  rw [sum_congr rfl (fun r _ => sum_comm), sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_congr rfl fun r _ => sum_add_distrib, sum_add_distrib]
  simp only [← mul_sum]
  rw [fdc_perdida π z q D T u, hM]

/-! ## Cota de la deriva caja a caja -/

theorem fdc_referencia (m n : ℕ) (T : Patron) (y : ℝ) (u : Caja (m+1)) :
    referencia ((Dfis m n).R T) y u = ∑ k : Fin (12+1), pesoCaja m T u k * y^k.val := by
  unfold referencia
  rw [show ((Dfis m n).R T).w = pesoCaja m T from (guardasFisicas m n).2.1 T]

/-- La tasa prevista en el centro de un cuadro se lee en las vacancias de referencia u/U(x). -/
theorem fdc_tasaCuadro {n : ℕ} (T : Patron) (x : ℝ) (c : Cuadro n) :
    fdc_tasa T x (fdc_centro n c) = 4 + ∑ v ∈ factoresVertice T, (1 - vacRef n (fdc_lineaV c v) x) := by
  unfold fdc_tasa
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← fdc_vacLinea c v]
  rfl

/-- Cota de una caja: discrepancia de la caja, oscilación de la tasa, muertes y resto de Taylor. -/
theorem fdc_cajaCota {m n t : ℕ} (ht : t < n) {b K : ℝ} (hb : 0 < b) (hbx : b ≤ fraccion n t)
    (hK0 : 0 ≤ K) (hK : (∀ a b, |vacDif a - vacDif b| ≤ K * |a - b|) ∧
      ∀ a b, |vacSum a - vacSum b| ≤ K * |a - b|)
    (L : Finset ℕ) (T : Patron) (u : Caja (m+1)) (μ : Cuadro n → ℝ) :
    |(-(1/(n:ℝ)^3)) * ∑ c ∈ (cuadros n L T).filter (fun c => caja (Dfis m n) c = u), μ c +
        (-((n:ℝ) * (referencia ((Dfis m n).R T) (fraccion n (t+1)) u -
          referencia ((Dfis m n).R T) (fraccion n t) u))) * ((n-t:ℕ):ℝ)| ≤
      (n:ℝ) * (12 * |(((cuadros n L T).filter (fun c => caja (Dfis m n) c = u)).card : ℝ) /
          (n:ℝ)^4 - referencia ((Dfis m n).R T) (fraccion n t) u| +
        16 * K * (1/((m:ℝ)+1)) / b *
          ((((cuadros n L T).filter (fun c => caja (Dfis m n) c = u)).card : ℝ) / (n:ℝ)^4 +
            referencia ((Dfis m n).R T) (fraccion n t) u)) +
      (1/(n:ℝ)^3) * ∑ c ∈ (cuadros n L T).filter (fun c => caja (Dfis m n) c = u),
        |μ c - fdc_tasa T (fraccion n t) (fdc_centro n c)| +
      144 * (((n-t:ℕ):ℝ) / n) * ∑ k, pesoCaja m T u k := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [fdc_referencia, fdc_referencia]
  set x := fraccion n t with hxdef
  have hx : 0 < x := hb.trans_le hbx
  have x1 : x ≤ 1 := by
    rw [hxdef]; unfold fraccion
    exact (div_le_one hn).mpr (by exact_mod_cast Nat.sub_le n t)
  set Cu := (cuadros n L T).filter (fun c => caja (Dfis m n) c = u) with hCu
  set w := pesoCaja m T u with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => ((cajaFis m T).positiva u k).trans_eq
    (congrFun (congrFun ((guardasFisicas m n).2.1 T) u) k)
  set osc := 16 * K * (1/((m:ℝ)+1)) / b with hosc
  set c₀ := fdc_tasa T x (cajaInf m u) with hc₀
  have hc₀r := fdc_tasaRango T hx x1 (cajaInf m u)
  have hbox : cajaInf m u ∈ Set.Icc (cajaInf m u) (cajaSup m u) :=
    ⟨le_rfl, fm_cajaOrden m u⟩
  have hosc' : ∀ y ∈ Set.Icc (cajaInf m u) (cajaSup m u), |fdc_tasa T x y - c₀| ≤ osc := by
    intro y hy
    exact fdc_oscTasa T hb hbx x1 hK hK0 (by positivity) (fdc_ancho hy hbox)
  -- Derivada de la referencia frente a la tasa.
  have hI := fdc_integral m T u hx hosc'
  -- Suma discreta de la tasa en los centros de la caja.
  have hG : ∀ c ∈ Cu, |fdc_tasa T x (fdc_centro n c) - c₀| ≤ osc := by
    intro c hc
    have hcu : caja (Dfis m n) c = u := (mem_filter.mp hc).2
    have h1 := fdc_centroCaja (m := m) c
    rw [hcu] at h1
    exact hosc' _ h1
  set SG := ∑ c ∈ Cu, fdc_tasa T x (fdc_centro n c) with hSG
  set N := (Cu.card : ℝ) with hN
  have hSG1 : SG ≤ N * (c₀ + osc) := by
    calc SG ≤ ∑ _c ∈ Cu, (c₀ + osc) :=
          sum_le_sum fun c hc => by linarith [(abs_sub_le_iff.mp (hG c hc)).1]
      _ = N * (c₀ + osc) := by rw [sum_const, nsmul_eq_mul]
  have hSG2 : N * (c₀ - osc) ≤ SG := by
    calc N * (c₀ - osc) = ∑ _c ∈ Cu, (c₀ - osc) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ SG := sum_le_sum fun c hc => by linarith [(abs_sub_le_iff.mp (hG c hc)).2]
  -- Resto de Taylor.
  have hT := fdc_taylor ht w hw0
  set φ := ∑ k : Fin (12+1), w k * x^k.val with hφ
  set Ψ := ∑ k : Fin (12+1), (k.val:ℝ) * w k * x^k.val with hΨ
  set R1 := ∑ k : Fin (12+1), w k * fraccion n (t+1) ^ k.val with hR1
  set Tay := (n:ℝ) * ((n-t:ℕ):ℝ) * (R1 - φ) + (n:ℝ) * Ψ with hTay
  set obs := N / (n:ℝ)^4 with hobs
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hφ0 : 0 ≤ φ := sum_nonneg fun k _ => mul_nonneg (hw0 k) (pow_nonneg hx.le _)
  have hobs0 : 0 ≤ obs := div_nonneg hN0 (by positivity)
  -- Diferencia entre la tasa media observada y la derivada de la referencia.
  set D1 := SG / (n:ℝ)^4 - Ψ with hD1
  have hD1a : D1 ≤ c₀ * (obs - φ) + osc * (obs + φ) := by
    have : SG / (n:ℝ)^4 ≤ obs * (c₀ + osc) := by
      rw [hobs, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hSG1 (by positivity)
    rw [hD1]
    calc SG / (n:ℝ)^4 - Ψ ≤ obs * (c₀ + osc) - (c₀ - osc) * φ := sub_le_sub this hI.1
      _ = c₀ * (obs - φ) + osc * (obs + φ) := by ring
  have hD1b : c₀ * (obs - φ) - osc * (obs + φ) ≤ D1 := by
    have : obs * (c₀ - osc) ≤ SG / (n:ℝ)^4 := by
      rw [hobs, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hSG2 (by positivity)
    rw [hD1]
    calc c₀ * (obs - φ) - osc * (obs + φ) = obs * (c₀ - osc) - (c₀ + osc) * φ := by ring
      _ ≤ SG / (n:ℝ)^4 - Ψ := sub_le_sub this hI.2
  have hc12 : |c₀ * (obs - φ)| ≤ 12 * |obs - φ| := by
    rw [abs_mul, abs_of_nonneg hc₀r.1]
    exact mul_le_mul_of_nonneg_right hc₀r.2 (abs_nonneg _)
  have hD1c : |D1| ≤ 12 * |obs - φ| + osc * (obs + φ) := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hc12]
  -- Descomposición de la cantidad de la caja.
  set E := (1/(n:ℝ)^3) * ∑ c ∈ Cu, (μ c - fdc_tasa T x (fdc_centro n c)) with hE
  have hdesc : (-(1/(n:ℝ)^3)) * ∑ c ∈ Cu, μ c + (-((n:ℝ) * (R1 - φ))) * ((n-t:ℕ):ℝ) =
      -E - (n:ℝ) * D1 - Tay := by
    rw [hE, hD1, hTay, sum_sub_distrib, hSG]
    field_simp
    ring
  have hEb : |E| ≤ (1/(n:ℝ)^3) * ∑ c ∈ Cu, |μ c - fdc_tasa T x (fdc_centro n c)| := by
    rw [hE, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/(n:ℝ)^3)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  have hTb : |Tay| ≤ 144 * (((n-t:ℕ):ℝ) / n) * ∑ k, w k := by
    rw [abs_of_nonneg hT.1]
    exact hT.2
  rw [hdesc]
  calc |-E - (n:ℝ) * D1 - Tay| ≤ |E| + (n:ℝ) * |D1| + |Tay| := by
        have h1 : |-E - (n:ℝ) * D1 - Tay| ≤ |-E - (n:ℝ) * D1| + |Tay| := abs_sub _ _
        have h2 : |-E - (n:ℝ) * D1| ≤ |-E| + |(n:ℝ) * D1| := abs_sub _ _
        rw [abs_neg] at h2
        rw [abs_mul (n:ℝ) D1, abs_of_pos hn] at h2
        linarith
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hD1c hn.le
        linarith

/-! ## Suma de las cajas -/

/-- Toda parcela está acotada por la discrepancia total. -/
theorem fdc_parcelaTotal {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (T : Patron) : parcela D π t z T ≤ totalTC D π t z := by
  have hpar : ∀ T', 0 ≤ parcela D π t z T' := fun T' => by
    unfold parcela errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  have h1 : parcela D π t z T ≤ ∑ T', parcela D π t z T' :=
    single_le_sum (fun T' _ => hpar T') (mem_univ T)
  have hp : 0 ≤ pico (lineas n) (congelada D π t z) := le_max' _ 0 (mem_insert_self _ _)
  have hm : 0 ≤ marginal D π t z := by
    unfold marginal errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  unfold totalTC comun
  linarith

/-- Total de los cuadros vivos de un patrón: a lo sumo n⁴. -/
theorem fdc_cardCuadros {n : ℕ} (L : Finset ℕ) (T : Patron) :
    ((cuadros n L T).card : ℝ) ≤ (n:ℝ)^4 := by
  have h : (cuadros n L T).card ≤ n^4 := by
    calc _ ≤ (univ : Finset (Cuadro n)).card := card_le_univ _
      _ = n^4 := by simp [Fintype.card_prod, Fintype.card_fun]; ring
  exact_mod_cast h

/-- Las muertes de los cuadros frente a la tasa prevista, sumadas sobre los cuadros vivos. -/
theorem fdc_sumaMuertes {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C' : ℝ}
    (hpos : ∀ S ∈ atomos n (vivas π t z), 0 < q S)
    (heq : ∀ j ∈ vivas π t z,
      ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1)
    (hdif : ∀ i j : Fin n, cuatro i j ⊆ vivas π t z → q (cuatro i j) ≤ C') (hC' : 0 ≤ C')
    (T : Patron) (x : ℝ) :
    ∑ c ∈ cuadros n (vivas π t z) T, |fdc_muerte q π t z T c - fdc_tasa T x (fdc_centro n c)| ≤
      8 * (n:ℝ)^3 * ∑ j ∈ (vivas π t z).filter (fun j => 2*n ≤ j), |q {j} - vacRef n j x| +
        (n:ℝ)^4 * (144 * C') := by
  set L := vivas π t z
  set f : ℕ → ℝ := fun j => |q {j} - vacRef n j x| with hf
  have hc : ∀ c ∈ cuadros n L T, |fdc_muerte q π t z T c - fdc_tasa T x (fdc_centro n c)| ≤
      (∑ v ∈ factoresVertice T, f (fdc_lineaV c v)) + 144 * C' := by
    intro c hc
    have h1 := fdc_muerteCota hpos heq hdif hC' T hc
    rw [fdc_tasaCuadro]
    have h2 : |(4 + ∑ v ∈ factoresVertice T, (1 - q {fdc_lineaV c v})) -
        (4 + ∑ v ∈ factoresVertice T, (1 - vacRef n (fdc_lineaV c v) x))| ≤
        ∑ v ∈ factoresVertice T, f (fdc_lineaV c v) := by
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      rw [hf]
      apply le_of_eq
      rw [show (1 - q {fdc_lineaV c v}) - (1 - vacRef n (fdc_lineaV c v) x) =
        -(q {fdc_lineaV c v} - vacRef n (fdc_lineaV c v) x) by ring, abs_neg]
    calc _ ≤ |fdc_muerte q π t z T c - (4 + ∑ v ∈ factoresVertice T, (1 - q {fdc_lineaV c v}))| +
          |(4 + ∑ v ∈ factoresVertice T, (1 - q {fdc_lineaV c v})) -
            (4 + ∑ v ∈ factoresVertice T, (1 - vacRef n (fdc_lineaV c v) x))| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  have hf0 : ∀ j, 0 ≤ f j := fun j => abs_nonneg _
  calc _ ≤ ∑ c ∈ cuadros n L T, ((∑ v ∈ factoresVertice T, f (fdc_lineaV c v)) + 144 * C') :=
        sum_le_sum hc
    _ = (∑ v ∈ factoresVertice T, ∑ c ∈ cuadros n L T, f (fdc_lineaV c v)) +
          ((cuadros n L T).card : ℝ) * (144 * C') := by
        rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul]
    _ ≤ (∑ _v ∈ factoresVertice T, (n:ℝ)^3 * ∑ j ∈ L.filter (fun j => 2*n ≤ j), f j) +
          (n:ℝ)^4 * (144 * C') := by
        refine add_le_add (sum_le_sum fun v hv => fdc_cuentaVac L T f hf0 hv) ?_
        exact mul_le_mul_of_nonneg_right (fdc_cardCuadros L T) (by positivity)
    _ ≤ 8 * (n:ℝ)^3 * ∑ j ∈ L.filter (fun j => 2*n ≤ j), f j + (n:ℝ)^4 * (144 * C') := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun j _ => hf0 j)) _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fdc_cardFactores T) (by positivity)

/-! ## Cota de la deriva en una configuración -/

/-- Con B3: discrepancia de las cajas, oscilación, vacancias, casillas dobles y resto de Taylor. -/
theorem fdc_cotaDeriva {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} (Λ : Lazos) (J : ℕ)
    {M ι γ b K : ℝ} (ht : t < n) (hb : 0 < b) (hbx : b ≤ fraccion n t) (hK0 : 0 ≤ K)
    (hK : (∀ a b, |vacDif a - vacDif b| ≤ K * |a - b|) ∧ ∀ a b, |vacSum a - vacSum b| ≤ K * |a - b|)
    (hM : 0 ≤ M) (hR : ReconstruyeTC (Dfis m n) π t z (masaBethe n (vivas π t z)) M ι γ)
    (T : Patron) (s : Caja (Dfis m n).p → Bool) :
    |∑ r ∈ (filasRuta π t)ᶜ, fila (procesoFisico Λ m J n) π t z
        (cambio (cajaFirmada (Dfis m n) T s) (vista π (t,z))) r| ≤
      (n:ℝ) * (12 * parcela (Dfis m n) π t z T + 2 * (16 * K * (1/((m:ℝ)+1)) / b) +
        8 * errorVacancias n (vivas π t z) (fraccion n t) + 144 * (M / ((n-t:ℕ):ℝ))) +
      144 * (((n-t:ℕ):ℝ) / n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : Perfil π t z ((procesoFisico Λ m J n).masas π t z) M ι γ := reconstruyeTC hR
  set L := vivas π t z with hL
  set x := fraccion n t with hxdef
  have hx1 : x ≤ 1 := by
    rw [hxdef]; unfold fraccion
    exact (div_le_one hn).mpr (by exact_mod_cast Nat.sub_le n t)
  have hx0 : 0 ≤ x := hb.le.trans hbx
  set μ := fdc_muerte ((procesoFisico Λ m J n).masas π t z) π t z T with hμ
  set osc := 16 * K * (1/((m:ℝ)+1)) / b with hosc
  have hC' : 0 ≤ M / ((n-t:ℕ):ℝ) := div_nonneg hM (Nat.cast_nonneg _)
  rw [fdc_exacta ht hp (Dfis m n) T s]
  -- Cota caja a caja.
  have hcaja : ∀ u : Caja (m+1),
      |signoCaja s u * (-(1/(n:ℝ)^3)) * ∑ c ∈ (cuadros n L T).filter (fun c => caja (Dfis m n) c = u), μ c +
        signoCaja s u * (-((n:ℝ) * (referencia ((Dfis m n).R T) (fraccion n (t+1)) u -
          referencia ((Dfis m n).R T) x u))) * ((n-t:ℕ):ℝ)| ≤
      (n:ℝ) * (12 * |(((cuadros n L T).filter (fun c => caja (Dfis m n) c = u)).card : ℝ) /
          (n:ℝ)^4 - referencia ((Dfis m n).R T) x u| +
        osc * ((((cuadros n L T).filter (fun c => caja (Dfis m n) c = u)).card : ℝ) / (n:ℝ)^4 +
            referencia ((Dfis m n).R T) x u)) +
      (1/(n:ℝ)^3) * ∑ c ∈ (cuadros n L T).filter (fun c => caja (Dfis m n) c = u),
        |μ c - fdc_tasa T x (fdc_centro n c)| +
      144 * (((n-t:ℕ):ℝ) / n) * ∑ k, pesoCaja m T u k := by
    intro u
    rw [mul_assoc, mul_assoc, ← mul_add, abs_mul, pc_absSigno, one_mul]
    exact fdc_cajaCota ht hb hbx hK0 hK L T u μ
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => hcaja u).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← mul_sum, ← mul_sum, sum_add_distrib]
  -- Cada término sumado sobre las cajas.
  have hP : (∑ u : Caja (m+1), |(((cuadros n L T).filter (fun c => caja (Dfis m n) c = u)).card : ℝ) /
      (n:ℝ)^4 - referencia ((Dfis m n).R T) x u|) = parcela (Dfis m n) π t z T := by
    unfold parcela errorPart
    refine sum_congr rfl fun u _ => ?_
    rw [pc_obs]
  have hO : (∑ u : Caja (m+1), (((cuadros n L T).filter (fun c => caja (Dfis m n) c = u)).card : ℝ) /
      (n:ℝ)^4) ≤ 1 := by
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
    rw [div_le_one (by positivity)]
    exact fdc_cardCuadros L T
  have hW : (∑ u : Caja (m+1), ∑ k, pesoCaja m T u k) ≤ 1 := by
    have := ((Dfis m n).R T).total
    rwa [show ((Dfis m n).R T).w = pesoCaja m T from (guardasFisicas m n).2.1 T] at this
  have hw0 : ∀ u k, 0 ≤ pesoCaja m T u k := fun u k => (((Dfis m n).R T).positiva u k).trans_eq
    (congrFun (congrFun ((guardasFisicas m n).2.1 T) u) k)
  have hF : (∑ u : Caja (m+1), referencia ((Dfis m n).R T) x u) ≤ 1 := by
    refine le_trans (sum_le_sum fun u _ => ?_) hW
    rw [fdc_referencia]
    exact sum_le_sum fun k _ => mul_le_of_le_one_right (hw0 u k) (pow_le_one₀ hx0 hx1)
  have hM' : (∑ u : Caja (m+1), ∑ c ∈ (cuadros n L T).filter (fun c => caja (Dfis m n) c = u),
      |μ c - fdc_tasa T x (fdc_centro n c)|) ≤
      8 * (n:ℝ)^3 * ((n:ℝ) * errorVacancias n L x) + (n:ℝ)^4 * (144 * (M / ((n-t:ℕ):ℝ))) := by
    have h := fdc_sumaMuertes hR.pos hR.eq hR.dif hC' T x
    have he : (n:ℝ) * errorVacancias n L x =
        ∑ j ∈ L.filter (fun j => 2*n ≤ j), |masaBethe n L {j} - vacRef n j x| := by
      unfold errorVacancias
      field_simp
    rw [he]
    exact (sum_fiberwise (cuadros n L T) (caja (Dfis m n))
      (fun c => |μ c - fdc_tasa T x (fdc_centro n c)|)).trans_le h
  have hosc0 : 0 ≤ osc := by positivity
  have hEV0 : 0 ≤ errorVacancias n L x := by
    unfold errorVacancias
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hn.le
  rw [hP]
  have h3 : (1/(n:ℝ)^3) * (8 * (n:ℝ)^3 * ((n:ℝ) * errorVacancias n L x) +
      (n:ℝ)^4 * (144 * (M / ((n-t:ℕ):ℝ)))) =
      (n:ℝ) * (8 * errorVacancias n L x) + (n:ℝ) * (144 * (M / ((n-t:ℕ):ℝ))) := by
    field_simp
    ring
  calc _ ≤ (n:ℝ) * (12 * parcela (Dfis m n) π t z T + osc * (1 + 1)) +
        (1/(n:ℝ)^3) * (8 * (n:ℝ)^3 * ((n:ℝ) * errorVacancias n L x) +
          (n:ℝ)^4 * (144 * (M / ((n-t:ℕ):ℝ)))) +
        144 * (((n-t:ℕ):ℝ) / n) * 1 := by gcongr
    _ = _ := by rw [h3]; ring

/-! ## Elección de las constantes -/

/-- Aritmética final: con n ≤ (n−t)/b y los umbrales elegidos, la cota de la configuración queda
por debajo de (n−t)(A·Δ + ε). -/
theorem fdc_aritmetica {n m : ℕ} {b ε K M A₄ m' P E tot D : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hK0 : 0 ≤ K) (hM : 0 ≤ M) (hA₄ : 0 ≤ A₄) (hn : (0:ℝ) < n) (hbn : b * n ≤ m')
    (hmO : 128 * K / (b^2 * ε) < (m:ℝ) + 1) (hNE : 576 * M / (b^2 * ε) + 576 / ε < n)
    (hP : P ≤ tot) (hE : E ≤ A₄ * tot + b * ε / 32) (htot : 0 ≤ tot)
    (hD : D ≤ (n:ℝ) * (12 * P + 2 * (16 * K * (1/((m:ℝ)+1)) / b) + 8 * E + 144 * (M / m')) +
      144 * (m' / n)) :
    D ≤ m' * ((12 + 8 * A₄) / b * tot + ε) := by
  have hm' : 0 < m' := lt_of_lt_of_le (by positivity) hbn
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hnb : (n:ℝ) ≤ m' / b := by rw [le_div_iff₀ hb]; linarith
  -- Discrepancia y vacancias.
  have h1 : (n:ℝ) * (12 * P + 8 * E) ≤ m' * ((12 + 8 * A₄) / b * tot) + m' * (ε / 4) := by
    have e1 : (n:ℝ) * (12 * P + 8 * E) ≤ (n:ℝ) * ((12 + 8 * A₄) * tot) + b * n * (ε / 4) := by
      have : 12 * P + 8 * E ≤ (12 + 8 * A₄) * tot + b * (ε / 4) := by nlinarith
      nlinarith
    have e2 : (n:ℝ) * ((12 + 8 * A₄) * tot) ≤ m' / b * ((12 + 8 * A₄) * tot) :=
      mul_le_mul_of_nonneg_right hnb (by positivity)
    have e3 : m' / b * ((12 + 8 * A₄) * tot) = m' * ((12 + 8 * A₄) / b * tot) := by
      field_simp
    have e4 : b * n * (ε / 4) ≤ m' * (ε / 4) := mul_le_mul_of_nonneg_right hbn (by positivity)
    linarith
  -- Oscilación del perfil en las cajas.
  have h2 : (n:ℝ) * (2 * (16 * K * (1/((m:ℝ)+1)) / b)) ≤ m' * (ε / 4) := by
    have k1 : 128 * K < ((m:ℝ) + 1) * (b^2 * ε) := by
      rwa [div_lt_iff₀ (by positivity)] at hmO
    have e1 : (n:ℝ) * (2 * (16 * K * (1/((m:ℝ)+1)) / b)) ≤
        m' / b * (2 * (16 * K * (1/((m:ℝ)+1)) / b)) :=
      mul_le_mul_of_nonneg_right hnb (by positivity)
    have e2 : m' / b * (2 * (16 * K * (1/((m:ℝ)+1)) / b)) =
        m' * (32 * K / (((m:ℝ)+1) * b^2)) := by
      field_simp
      ring
    have e3 : 32 * K / (((m:ℝ)+1) * b^2) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e4 := mul_le_mul_of_nonneg_left e3 hm'.le
    linarith
  -- Casillas que tocan dos líneas.
  have h3 : (n:ℝ) * (144 * (M / m')) ≤ m' * (ε / 4) := by
    have k1 : 576 * M / (b^2 * ε) < n := by
      have : 0 ≤ 576 / ε := by positivity
      linarith
    have k2 : 576 * M < (n:ℝ) * (b^2 * ε) := by
      rwa [div_lt_iff₀ (by positivity)] at k1
    have k3 : (b * n)^2 ≤ m'^2 := pow_le_pow_left₀ (by positivity) hbn 2
    rw [show (n:ℝ) * (144 * (M / m')) = 144 * n * M / m' by ring, div_le_iff₀ hm']
    nlinarith
  -- Resto de Taylor.
  have h4 : 144 * (m' / n) ≤ m' * (ε / 4) := by
    have k1 : 576 / ε < n := by
      have : 0 ≤ 576 * M / (b^2 * ε) := by positivity
      linarith
    have k2 : 576 < (n:ℝ) * ε := by rwa [div_lt_iff₀ hε] at k1
    rw [show 144 * (m' / n) = m' * (144 / n) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hm'.le
    rw [div_le_iff₀ hn]
    nlinarith
  have hsplit : (n:ℝ) * (12 * P + 2 * (16 * K * (1/((m:ℝ)+1)) / b) + 8 * E + 144 * (M / m')) =
      (n:ℝ) * (12 * P + 8 * E) + (n:ℝ) * (2 * (16 * K * (1/((m:ℝ)+1)) / b)) +
        (n:ℝ) * (144 * (M / m')) := by ring
  rw [hsplit] at hD
  have : m' * ((12 + 8 * A₄) / b * tot + ε) =
      m' * ((12 + 8 * A₄) / b * tot) + m' * (ε / 4) + m' * (ε / 4) + m' * (ε / 4) + m' * (ε / 4) := by
    ring
  linarith

/-- A5c′. B3 y la estabilidad de las vacancias dan la deriva física de las parcelas con vértices. -/
theorem cajasDesdeVacancias : LeyCajasDesdeVacancias := by
  intro hB hV b hb hb1
  obtain ⟨M, ι, γ, hM, -, -, -, hB'⟩ := hB
  obtain ⟨ρB, hρB, hBρ⟩ := hB' b hb hb1
  obtain ⟨A₄, ρV, hA₄, hρV, hVρ⟩ := hV b hb hb1
  obtain ⟨K, hK0, hK⟩ := fdc_lipschitz
  refine ⟨(12 + 8 * A₄) / b, min ρB ρV, by positivity, lt_min hρB hρV, fun ρ hρ hρle ε hε => ?_⟩
  obtain ⟨mB, hmB⟩ := hBρ ρ hρ (hρle.trans (min_le_left _ _))
  obtain ⟨mV, hmV⟩ := hVρ ρ hρ (hρle.trans (min_le_right _ _)) (b * ε / 32) (by positivity)
  obtain ⟨mO, hmO⟩ := exists_nat_gt (128 * K / (b^2 * ε))
  refine ⟨max (max mB mV) mO, fun m hm => ?_⟩
  have hm1 : mB ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : mV ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : mO ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨NB, hNB⟩ := hmB m hm1
  obtain ⟨NV, hNV⟩ := hmV m hm2
  obtain ⟨NE, hNE⟩ := exists_nat_gt (576 * M / (b^2 * ε) + 576 / ε)
  refine ⟨max (max NB NV) NE, fun n hn hn0 Λ J => ?_⟩
  have hn1 : NB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : NV ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : NE ≤ n := le_trans (le_max_right _ _) hn
  intro T _ s π t ht z hz _ hd
  have htn : t < n := lt_of_lt_of_le ht (Nat.sub_le _ _)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have ht' : ⌈b*(n:ℝ)⌉₊ ≤ n-t := by unfold parada at ht; omega
  have hbn : b * (n:ℝ) ≤ ((n-t:ℕ):ℝ) := (Nat.le_ceil (b*(n:ℝ))).trans (Nat.cast_le.mpr ht')
  have hbx : b ≤ fraccion n t := by
    unfold fraccion
    rw [le_div_iff₀ hnR]
    exact hbn
  have htot := le_trans (abs_nonneg _) ((encierraCaja (Dfis m n) T π t z).1 s) |>.trans
    (fdc_parcelaTotal (Dfis m n) π t z T)
  have hR := hNB n hn1 hn0 π t ht.le z hz (by linarith)
  have hEV := hNV n hn2 hn0 π t ht.le z hz hd
  have hc := fdc_cotaDeriva Λ J htn hb hbx hK0 hK hM.le hR T s
  have hmO' : 128 * K / (b^2 * ε) < (m:ℝ) + 1 := by
    have : (mO:ℝ) ≤ m := by exact_mod_cast hm3
    linarith
  have hNE' : 576 * M / (b^2 * ε) + 576 / ε < n := by
    have : (NE:ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  exact fdc_aritmetica hb hε hK0 hM.le hA₄ hnR hbn hmO' hNE'
    (fdc_parcelaTotal (Dfis m n) π t z T) hEV htot hc

end
end ReinasFila.Fisico
