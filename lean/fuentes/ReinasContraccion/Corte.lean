import ReinasContraccion.Filas
import ReinasNexos.Palabras

namespace ReinasContraccion.Corte
open Finset ReinasContraccion.Filas
open ReinasNexos ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {s : ℕ} (a : Finset (Fin s) → ℝ) (x : ℝ)

def chica (S : Finset (Fin s)) := (S.card : ℝ) ≤ x

theorem unica (S : Finset (Fin s)) :
    diferenciaActiva (cuenta a) S = a S := by
  have hf : cuenta a = Palabras.serie univ id a := by
    funext Y
    have hu : Y.powerset = univ.filter (fun U => U ⊆ Y) := by ext; simp
    rw [cuenta,hu,sum_filter]
    unfold Palabras.serie
    refine sum_congr rfl fun U _ => ?_
    by_cases hu : U ⊆ Y <;> simp [hu]
  rw [hf,Palabras.letra]
  rw [sum_eq_single S]
  · exact if_pos rfl
  · intro U _ hne
    exact if_neg hne
  · simp

theorem determinada {b : Finset (Fin s) → ℝ}
    (h : ∀ Y, chica x Y → cuenta a Y = cuenta b Y) {S : Finset (Fin s)}
    (hs : chica x S) : a S = b S := by
  rw [← unica a S,← unica b S]
  unfold diferenciaActiva
  refine sum_congr rfl fun U hU => ?_
  have hu : chica x U := le_trans (Nat.cast_le.mpr
    (card_le_card (mem_powerset.mp hU))) hs
  rw [h _ hu]

def grandes (s : ℕ) (x : ℝ) :=
  (univ : Finset (Finset (Fin s))).filter (fun S => ¬ chica x S)

def agrupa (D : Finset (Fin s)) (S : Finset (Fin s)) : ℝ :=
  if chica x S then a S else if D = S then ∑ U ∈ grandes s x, a U else 0

theorem conserva (D : Finset (Fin s)) (Y : Finset (Fin s)) (h : chica x Y) :
    cuenta (agrupa a x D) Y = cuenta a Y := by
  refine sum_congr rfl fun S hS => ?_
  have hs : chica x S := le_trans (Nat.cast_le.mpr
    (card_le_card (mem_powerset.mp hS))) h
  exact if_pos hs

theorem total (D : Finset (Fin s)) (hD : D ∈ grandes s x) :
    cuenta (agrupa a x D) univ = cuenta a univ := by
  have hs : (univ : Finset (Fin s)).powerset = univ := by ext; simp
  unfold cuenta
  rw [hs, ← sum_filter_add_sum_filter_not _ (chica x),
    ← sum_filter_add_sum_filter_not univ (chica x) a]
  congr 1
  · refine sum_congr rfl fun S hS => if_pos (mem_filter.mp hS).2
  · change ∑ S ∈ grandes s x, agrupa a x D S = ∑ S ∈ grandes s x, a S
    calc
      _ = ∑ S ∈ grandes s x, if D = S then ∑ U ∈ grandes s x, a U else 0 :=
        sum_congr rfl fun S hS => if_neg (mem_filter.mp hS).2
      _ = _ := by rw [sum_ite_eq,if_pos hD]

theorem gasto (D : Finset (Fin s)) (hD : D ∈ grandes s x)
    (hm : ∀ S ∈ grandes s x, D.card ≤ S.card) :
    precio (agrupa a x D) ≤ precio a := by
  unfold precio
  rw [← sum_filter_add_sum_filter_not _ (chica x),
    ← sum_filter_add_sum_filter_not univ (chica x) (fun S => |a S| * 4^S.card)]
  apply add_le_add
  · refine sum_le_sum fun S hS => ?_
    rw [agrupa,if_pos (mem_filter.mp hS).2]
  · calc
      _ = ∑ S ∈ grandes s x, if D = S then |∑ U ∈ grandes s x, a U| * 4^D.card else 0 := by
        refine sum_congr rfl fun S hS => ?_
        rw [agrupa,if_neg (mem_filter.mp hS).2]
        by_cases hd : D = S
        · subst S; simp
        simp [hd]
      _ = |∑ U ∈ grandes s x, a U| * 4^D.card := by rw [sum_ite_eq,if_pos hD]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
          (hm _ hS)) (abs_nonneg _)

theorem optimo (D : Finset (Fin s)) (hD : D ∈ grandes s x)
    (hm : ∀ S ∈ grandes s x, D.card ≤ S.card) (b : Finset (Fin s) → ℝ)
    (h : ∀ Y, chica x Y → cuenta a Y = cuenta b Y)
    (hT : cuenta a univ = cuenta b univ) :
    precio (agrupa a x D) ≤ precio b := by
  have hs : (univ : Finset (Fin s)).powerset = univ := by ext; simp
  unfold cuenta at hT
  rw [hs,← sum_filter_add_sum_filter_not univ (chica x) a,
    ← sum_filter_add_sum_filter_not univ (chica x) b] at hT
  have ha : ∑ U ∈ univ.filter (chica x), a U = ∑ U ∈ univ.filter (chica x), b U :=
    sum_congr rfl fun U hU => determinada a x h (mem_filter.mp hU).2
  rw [ha] at hT
  have hsum : ∑ U ∈ grandes s x, a U = ∑ U ∈ grandes s x, b U := add_left_cancel hT
  have eq : agrupa a x D = agrupa b x D := by
    funext S
    unfold agrupa
    by_cases hd : chica x S
    · rw [if_pos hd,if_pos hd,determinada a x h hd]
    rw [if_neg hd, if_neg hd, hsum]
  rw [eq]
  exact gasto b x D hD hm

def simple (a : Finset (Fin s) → ℝ) (x : ℝ) : Prop :=
  ∃ D : Finset (Fin s), (∀ S ∈ grandes s x, D.card ≤ S.card) ∧
      ∀ S ∈ grandes s x, S ≠ D → a S = 0

theorem minimo : ∃ b, simple b x ∧ (∀ Y, chica x Y → cuenta b Y = cuenta a Y) ∧
    cuenta b univ = cuenta a univ ∧
    ∀ c, (∀ Y, chica x Y → cuenta a Y = cuenta c Y) → cuenta a univ = cuenta c univ →
      precio b ≤ precio c := by
  by_cases h : (grandes s x).Nonempty
  · obtain ⟨D,hD,hm⟩ := exists_min_image (grandes s x) card h
    refine ⟨agrupa a x D,⟨D,hm,?_⟩,conserva a x D,total a x D hD,optimo a x D hD hm⟩
    intro S hS hne
    rw [agrupa, if_neg (mem_filter.mp hS).2, if_neg (Ne.symm hne)]
  · have hx (Y : Finset (Fin s)) : chica x Y := by
      by_contra hn
      exact h ⟨Y,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    refine ⟨a,⟨∅,fun S hS => False.elim (h ⟨_,hS⟩),
      fun S hS => False.elim (h ⟨_,hS⟩)⟩,fun _ _ => rfl,rfl,?_⟩
    intro c hc _
    have hh : a = c := funext fun S => determinada a x hc (hx S)
    rw [hh]

end
end ReinasContraccion.Corte

