import ReinasRamas.Incidencia
import ReinasRamas.Perdidas

namespace ReinasRamas.Residuo
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasRamas.Incidencia ReinasRamas.Perdidas
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {κ : Type} {A : Finset κ} {i : κ} {Z p v b : Finset κ → ℝ} {m : ℕ} {U : ℝ}

/-- El precio se calcula después de sumar el defecto de la aproximación v
    a la diferencia de masa. La parte triangular excluye la diagonal. -/
def Guarda (A : Finset κ) (Z : Finset κ → ℝ) (i : κ) (v b : Finset κ → ℝ) :=
  ∀ S ⊆ A,
    |diferenciaActiva Z (insert i S) + diferenciaActiva (fun T => v T * Z T) S| +
    ∑ T ∈ S.powerset.erase S, b T * |intervalo Z S T| ≤ Z S * b S

def precio (A : Finset κ) (v b : Finset κ → ℝ) :=
  normaSitios A v + ∑ S ∈ A.powerset, (2:ℝ)^S.card * b S

theorem defecto (hi : i ∉ A) (he : ∀ S ⊆ A, Z (insert i S) = Z S * (1 - p S))
    (hZ : ∀ S ⊆ A, 0 < Z S) (hb : Guarda A Z i v b) (S : Finset κ) (hS : S ⊆ A) :
    |diferenciaActiva (fun T => p T - v T) S| ≤ b S := by
  induction' S using Finset.strongInductionOn with S ih
  let e := fun T => p T - v T
  have hw : diferenciaActiva (fun T => e T * Z T) S =
      -(diferenciaActiva Z (insert i S) + diferenciaActiva (fun T => v T * Z T) S) := by
    have h : diferenciaActiva (fun T => e T * Z T) S =
        diferenciaActiva (fun T => p T * Z T) S - diferenciaActiva (fun T => v T * Z T) S := by
      simp only [e,diferenciaActiva,sub_mul,mul_sub,sum_sub_distrib]
    rw [h,variacion (Z:=Z) (p:=p) hi he hS]
    ring
  have hm : S ∈ S.powerset := mem_powerset.mpr (Subset.refl _)
  rw [coeficiente,← sum_erase_add _ _ hm,diagonal] at hw
  have hl : |∑ T ∈ S.powerset.erase S, diferenciaActiva e T * intervalo Z S T| ≤
      ∑ T ∈ S.powerset.erase S, b T * |intervalo Z S T| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T hT => ?_)
    obtain ⟨hn,ht⟩ := mem_erase.mp hT
    have hs := mem_powerset.mp ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)
      (hs.trans hS)) (abs_nonneg _)
  have hz := hZ S hS
  apply le_of_mul_le_mul_right _ hz
  change |diferenciaActiva e S| * Z S ≤ _
  rw [add_comm] at hw
  rw [← abs_of_pos hz,← abs_mul,abs_of_pos hz,eq_sub_of_add_eq hw,sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_neg,mul_comm (b S)]
  exact (add_le_add le_rfl hl).trans (hb S hS)

theorem cota (hi : i ∉ A) (he : ∀ S ⊆ A, Z (insert i S) = Z S * (1 - p S))
    (hZ : ∀ S ⊆ A, 0 < Z S) (hb : Guarda A Z i v b) :
    normaSitios A p ≤ precio A v b := by
  let e := fun T => p T - v T
  have h : (fun T => v T + e T) = p := by funext T; unfold e; ring
  have hs := normaSitios_suma A v e
  rw [h] at hs
  exact hs.trans (add_le_add le_rfl (sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (defecto hi he hZ hb S (mem_powerset.mp hS)) (by positivity)))

def perdida (Z : Finset κ → ℝ) (i : κ) (T : Finset κ) := 1 - Z (insert i T) / Z T

theorem razon (hZ : ∀ S ⊆ A, 0 < Z S) (i : κ) (S : Finset κ) (hS : S ⊆ A) :
    Z (insert i S) = Z S * (1 - perdida Z i S) := by
  rw [perdida,sub_sub_cancel,mul_div_cancel₀ _ (hZ S hS).ne']

variable {r : κ → ℕ} {V B : κ → Finset κ → ℝ}

def Control (A : Finset κ) (Z : Finset κ → ℝ) (r : κ → ℕ) (V B : κ → Finset κ → ℝ) :=
  ∀ i ∈ A, Guarda (anteriores A r i) Z i (V i) (B i) ∧
    precio (anteriores A r i) (V i) (B i) ≤ 1/2

theorem entrada (i : κ) (hi : i ∈ A) (h : Control A Z r V B)
    (hz : ∀ S ⊆ anteriores A r i, 0 < Z S) :
    normaSitios (anteriores A r i) (perdida Z i) ≤ precio (anteriores A r i) (V i) (B i) :=
  cota (i:=i) (Z:=Z) (A:=anteriores A r i) (p:=perdida Z i) (fun hm => lt_irrefl _ (mem_filter.mp hm).2) (razon hz i) hz (h i hi).1

/-- La positividad sólo se pide en el origen. Al insertar un sitio sólo
    se usa la cota triangular en subconjuntos de sus predecesores. -/
theorem positiva (h0 : 0 < Z ∅) (hr : Set.InjOn r (↑A : Set κ))
    (h : Control A Z r V B) (S : Finset κ) (hS : S ⊆ A) : 0 < Z S := by
  suffices aux : ∀ k : ℕ, ∀ T ⊆ A, (∀ j ∈ T, r j < k) → 0 < Z T by
    exact aux (A.sup r + 1) S hS fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f:=r) (hS hj))
  intro k
  induction' k with k ih
  · intro T _ ht
    have he : T = ∅ := by
      ext j
      exact ⟨fun hj => (Nat.not_lt_zero _ (ht j hj)).elim, fun hj => (Finset.not_mem_empty _ hj).elim⟩
    rwa [he]
  intro T ht hk
  rcases T.eq_empty_or_nonempty with he|he
  · rwa [he]
  obtain ⟨i,hi,hmax⟩ := exists_max_image T r he
  have hs : T.erase i ⊆ anteriores A r i := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨ht hj',lt_of_le_of_ne (hmax j hj')
      (fun e => hne (hr (ht hj') (ht hi) e))⟩
  have hz : ∀ W ⊆ anteriores A r i, 0 < Z W := by
    intro W hw
    exact ih W (hw.trans (filter_subset _ _)) fun j hj =>
      lt_of_lt_of_le (mem_filter.mp (hw hj)).2 (Nat.le_of_lt_succ (hk i hi))
  have hl := ((le_abs_self _).trans ((evaluaSitios (perdida Z i) hs).trans
    (entrada i (ht hi) h hz))).trans (h i (ht hi)).2
  have hx := razon hz i _ hs
  rw [insert_erase hi] at hx
  rw [hx]
  exact mul_pos (hz _ hs) (by linarith only [hl])

theorem locales (h0 : 0 < Z ∅) (hr : Set.InjOn r (↑A : Set κ))
    (h : Control A Z r V B)
    (hu : |Real.log (Z ∅)| + 4*(∑ i ∈ A, precio (anteriores A r i) (V i) (B i)) + 1 ≤ U) :
    Locales A Z U := by
  refine ⟨r,perdida Z,fun i => precio (anteriores A r i) (V i) (B i),hr,h0,hu,?_⟩
  intro i hi
  have hz : ∀ S ⊆ anteriores A r i, 0 < Z S :=
    fun S hS => positiva h0 hr h S (hS.trans (filter_subset _ _))
  exact ⟨entrada i hi h hz,(h i hi).2,razon hz i⟩

theorem carga (hm : 0 < m) (h0 : 0 < Z ∅) (hr : Set.InjOn r (↑A : Set κ))
    (h : Control A Z r V B)
    (hu : |Real.log (Z ∅)| + 4*(∑ i ∈ A, precio (anteriores A r i) (V i) (B i)) + 1 ≤ U) :
    Carga A Z m U :=
  Perdidas.carga hm (locales h0 hr h hu)

end
end ReinasRamas.Residuo
