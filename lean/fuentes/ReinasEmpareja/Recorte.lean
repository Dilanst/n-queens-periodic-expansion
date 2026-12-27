import ReinasEmpareja.Oblicuas

/-! La suma sobre vecinos omitidos se calcula antes de acotar la masa
de la cara libre. No hace falta simetría para este paso. -/
namespace ReinasEmpareja.Recorte
open Finset ReinasInserta
open Oblicuas (legal libre toca)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {κ : Type}

def masa (D : κ → κ → Prop) (q : ℝ) (A : Finset κ) :=
  ∑ S ∈ A.powerset, q^S.card * |diferenciaActiva (legal D) S|

theorem vacio (D : κ → κ → Prop) (q : ℝ) : masa D q ∅ = 1 := by
  simp [masa,diferenciaActiva,Oblicuas.vacio]

theorem noNeg (D : κ → κ → Prop) {q : ℝ} (hq : 0 ≤ q) (A : Finset κ) :
    0 ≤ masa D q A := by
  unfold masa
  exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hq _) (abs_nonneg _)

theorem mono (D : κ → κ → Prop) {q : ℝ} (hq : 0 ≤ q) {A B : Finset κ} (h : A ⊆ B) :
    masa D q A ≤ masa D q B := by
  unfold masa
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h)
    (fun _ _ _ => mul_nonneg (pow_nonneg hq _) (abs_nonneg _))

/-- Cada vecino borrado duplica las opciones de la suma, con pesos
relativos uno y q. Se conserva la función de la cara libre. -/
theorem porVecinos (D : κ → κ → Prop) (q : ℝ) (i : κ) (B : Finset κ)
    (f : Finset κ → ℝ) :
    (∑ T ∈ B.powerset, q^T.card * f (libre D i T)) =
      (1+q)^(toca D i B).card * ∑ T ∈ (libre D i B).powerset, q^T.card * f T := by
  induction' B using Finset.strongInductionOn with B ih
  by_cases h : ∀ j ∈ B, ¬D i j
  · have hn : toca D i B = ∅ := by
      ext j
      simp only [toca,mem_filter,not_mem_empty,iff_false]
      exact fun ht => h j ht.1 ht.2
    have hl (T : Finset κ) (ht : T ⊆ B) : libre D i T = T :=
      filter_true_of_mem fun j hj => h j (ht hj)
    rw [hn,hl B (Subset.refl _),card_empty,pow_zero,one_mul]
    refine sum_congr rfl fun T ht => ?_
    rw [hl T (mem_powerset.mp ht)]
  push_neg at h
  obtain ⟨j,hj,hd⟩ := h
  let V := B.erase j
  have hv : j ∉ V := not_mem_erase _ _
  have he : B = insert j V := (insert_erase hj).symm
  have hc : toca D i (insert j V) = insert j (toca D i V) := by
    simp [toca,filter_insert,hd]
  have hl (T : Finset κ) : libre D i (insert j T) = libre D i T := by
    simp [libre,filter_insert,hd]
  have hz : j ∉ toca D i V := fun h => hv (mem_filter.mp h).1
  have hs : (∑ T ∈ V.powerset, q^(insert j T).card * f (libre D i (insert j T))) =
      q * ∑ T ∈ V.powerset, q^T.card * f (libre D i T) := by
    rw [mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have hn : j ∉ T := fun h => hv (mem_powerset.mp ht h)
    rw [hl,card_insert_of_not_mem hn,pow_succ]
    ring
  have hr := ih V (erase_ssubset hj)
  rw [he,sum_powerset_insert hv,hs,hr,hc,hl,card_insert_of_not_mem hz,pow_succ]
  ring

theorem exacta (D : κ → κ → Prop) (q : ℝ) (i : κ) (B : Finset κ) :
    (∑ T ∈ B.powerset, q^T.card * |diferenciaActiva (legal D) (libre D i T)|) =
      (1+q)^(toca D i B).card * masa D q (libre D i B) :=
  porVecinos D q i B (fun T => |diferenciaActiva (legal D) T|)

theorem cota (D : κ → κ → Prop) {q : ℝ} (hq : 0 ≤ q) (i : κ) (B : Finset κ) :
    (∑ T ∈ B.powerset, q^T.card * |diferenciaActiva (legal D) (libre D i T)|) ≤
      (1+q)^(toca D i B).card * masa D q B := by
  rw [exacta]
  exact mul_le_mul_of_nonneg_left (mono D hq (filter_subset _ _))
    (pow_nonneg (add_nonneg zero_le_one hq) _)

end
end ReinasEmpareja.Recorte
