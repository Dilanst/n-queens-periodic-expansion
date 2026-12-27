import ReinasFibras
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace ReinasRamas.Perdidas
open Finset ReinasInserta ReinasRecorte
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {κ : Type} {A B : Finset κ} {i : κ} {Z : Finset κ → ℝ} {U b : ℝ} {m : ℕ}

def anteriores (A : Finset κ) (r : κ → ℕ) (i : κ) := A.filter fun j => r j < r i

/-- La pérdida es una variación relativa con signo. La ecuación multiplicativa
    evita una división antes de haber probado la positividad de las masas.
    El orden r de los sitios puede diferir del mapa que agrupa por filas. -/
def Locales (A : Finset κ) (Z : Finset κ → ℝ) (U : ℝ) : Prop :=
  ∃ (r : κ → ℕ) (p : κ → Finset κ → ℝ) (δ : κ → ℝ),
    Set.InjOn r (↑A : Set κ) ∧ 0 < Z ∅ ∧
    |Real.log (Z ∅)| + 4*(∑ i ∈ A, δ i) + 1 ≤ U ∧
    ∀ i ∈ A, normaSitios (anteriores A r i) (p i) ≤ δ i ∧ δ i ≤ 1/2 ∧
      ∀ S ⊆ anteriores A r i, Z (insert i S) = Z S * (1 - p i S)

theorem restringe (h : B ⊆ A) (f : Finset κ → ℝ) : normaSitios B f ≤ normaSitios A f := by
  unfold normaSitios
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS
    exact mem_powerset.mpr ((mem_powerset.mp hS).trans h)
  · intro S _ _
    positivity

theorem diferenciaInserta (hi : i ∉ B) (f : Finset κ → ℝ) :
    diferenciaActiva f (insert i B) = diferenciaActiva (fun S => f (insert i S) - f S) B := by
  rw [diferenciaActiva,diferenciaActiva,sum_powerset_insert hi,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hn : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  have hle := card_le_card (mem_powerset.mp hS)
  rw [card_insert_of_not_mem hi,card_insert_of_not_mem hn,
    show B.card + 1 - (S.card + 1) = B.card - S.card by omega,
    show B.card + 1 - S.card = B.card - S.card + 1 by omega,pow_succ]
  ring

/-- Separación exacta de los soportes que contienen el sitio nuevo. -/
theorem normaInserta (hi : i ∉ B) (f : Finset κ → ℝ) :
    normaSitios (insert i B) f = normaSitios B f +
      2 * normaSitios B (fun S => f (insert i S) - f S) := by
  unfold normaSitios
  rw [sum_powerset_insert hi,mul_sum]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun S hS => ?_
  have hn : i ∉ S := fun h => hi (mem_powerset.mp hS h)
  rw [card_insert_of_not_mem hn,pow_succ,diferenciaInserta hn]
  ring

theorem localLog {p : Finset κ → ℝ} {δ : ℝ}
    (hZ : ∀ S ⊆ B, 0 < Z S)
    (hp : normaSitios B p ≤ δ) (hδ : δ ≤ 1/2)
    (he : ∀ S ⊆ B, Z (insert i S) = Z S * (1 - p S)) :
    (∀ S ⊆ B, 0 < Z (insert i S)) ∧
    normaSitios B (fun S => Real.log (Z (insert i S)) - Real.log (Z S)) ≤ 2*δ := by
  have h1 (S : Finset κ) (hS : S ⊆ B) : 0 < 1 - p S := by
    have hu := (abs_le.mp ((evaluaSitios p hS).trans (hp.trans hδ))).2
    linarith
  constructor
  · intro S hS
    rw [he S hS]
    exact mul_pos (hZ S hS) (h1 S hS)
  · have hn : normaSitios B (fun S => -p S) ≤ δ := by
      simpa using ((normaSitios_escala B p (-1)).trans_le (by simpa using hp) :
        normaSitios B (fun S => (-1)*p S) ≤ δ)
    refine (normaSitios_congr (g:=fun S => Real.log (1 + -p S)) ?_).trans_le
      (normaSitios_log hn hδ)
    intro S hS
    rw [he S hS,Real.log_mul (hZ S hS).ne' (h1 S hS).ne',add_sub_cancel_left,sub_eq_add_neg]

/-- Cada sitio paga a lo sumo cuatro veces su norma de pérdida.
    El control se conserva al restringir a cualquier cara. -/
theorem estima (r : κ → ℕ) (p : κ → Finset κ → ℝ) (δ : κ → ℝ)
    (hr : Set.InjOn r (↑A : Set κ)) (hz : 0 < Z ∅)
    (hl : ∀ i ∈ A, normaSitios (anteriores A r i) (p i) ≤ δ i ∧ δ i ≤ 1/2 ∧
      ∀ S ⊆ anteriores A r i, Z (insert i S) = Z S * (1 - p i S))
    (X : Finset κ) (hX : X ⊆ A) :
    (∀ S ⊆ X, 0 < Z S) ∧
    normaSitios X (fun S => Real.log (Z S)) ≤ |Real.log (Z ∅)| + 4*(∑ i ∈ X, δ i) := by
  induction' X using Finset.strongInductionOn with X ih
  rcases X.eq_empty_or_nonempty with h|h
  · subst X
    simp [normaSitios,diferenciaActiva,hz]
  obtain ⟨i,hi,hm⟩ := exists_max_image X r h
  have hs : X.erase i ⊆ anteriores A r i := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨hX hj',lt_of_le_of_ne (hm j hj')
      (fun e => hne (hr (hX hj') (hX hi) e))⟩
  obtain ⟨hZ,hb⟩ := ih (X.erase i) (erase_ssubset hi) ((erase_subset i X).trans hX)
  obtain ⟨hp,hδ,he⟩ := hl i (hX hi)
  obtain ⟨hZ',hb'⟩ := localLog (i:=i) hZ ((restringe hs (p i)).trans hp) hδ
    (fun S hS => he S (hS.trans hs))
  constructor
  · intro S hS
    by_cases hiS : i ∈ S
    · have hv := hZ' (S.erase i) (erase_subset_erase i hS)
      rwa [insert_erase hiS] at hv
    · exact hZ S (fun j hj => mem_erase.mpr ⟨fun e => hiS (e ▸ hj),hS hj⟩)
  · calc
      _ = normaSitios (X.erase i) (fun S => Real.log (Z S)) +
          2 * normaSitios (X.erase i) (fun S => Real.log (Z (insert i S)) - Real.log (Z S)) := by
        have heq := normaInserta (not_mem_erase i X) (fun S => Real.log (Z S))
        rwa [insert_erase hi] at heq
      _ ≤ _ := add_le_add hb (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2))
      _ = _ := by rw [← sum_erase_add _ δ hi]; ring

/-- Una vez acotado el logaritmo en la norma de sitios se toma como
    normalización exacta en Carga. La familia de errores queda vacía. -/
theorem desdeNorma (hm : 0 < m) (hz : ∀ S ⊆ A, 0 < Z S)
    (hb : normaSitios A (fun S => Real.log (Z S)) ≤ b) (hu : b + 1 ≤ U) :
    Carga A Z m U := by
  have hb0 := (normaSitios_nn _ _).trans hb
  let c := 2*(b+1)
  have hc : 0 < c := by unfold c; positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hh : b+1 ≤ c*m/2 := by
    have h := mul_le_mul_of_nonneg_left hm' hc.le
    unfold c at *
    linarith
  have he : Real.exp (-c*m/2) ≤ 1/2 := by
    rw [neg_mul,neg_div,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (2:ℝ) ≤ c*m/2 + 1 by linarith).trans (Real.add_one_le_exp _))
  refine ⟨fun S => Real.log (Z S),fun _ => 0,Z,b,0,c,0,∅,fun _ => ∅,fun _ _ => 0,
    fun _ => 0,hc,hb,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [normaSitios,diferenciaActiva]
  · intro S hS
    simp [Real.exp_log (hz S hS)]
  · simp
  · simp
  · simp
  · linarith
  · linarith
  · linarith

theorem carga (hm : 0 < m) (h : Locales A Z U) : Carga A Z m U := by
  obtain ⟨r,p,δ,hr,hz,hu,hl⟩ := h
  obtain ⟨hZ,hb⟩ := estima r p δ hr hz hl A (Subset.refl _)
  exact desdeNorma hm hZ hb hu

end
end ReinasRamas.Perdidas
