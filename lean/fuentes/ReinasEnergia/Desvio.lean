import ReinasEnergia.Objetivo
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical


variable {n : ℕ}
set_option maxHeartbeats 900000

theorem errorLinea {ι : Type} [Fintype ι] {s ε : ℝ} {w : ι → ℝ}
    (hs : 0 ≤ s) (f : ι → ℝ) (hw : ∀ i, |w i - 1| ≤ ε) :
    |mediaLinea s (fun i => w i * f i ^2) - mediaLinea s (fun i => f i ^2)| ≤
      ε * mediaLinea s (fun i => f i ^2) := by
  unfold mediaLinea
  rw [← mul_sub,abs_mul,abs_of_nonneg hs,← sum_sub_distrib, mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [show w i * f i ^ 2 - f i ^ 2 = (w i - 1) * f i ^2 by ring, abs_mul,
    abs_of_nonneg (sq_nonneg (f i))]
  exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

theorem errorEje {s ε : ℝ} (hs : 0 ≤ s) (p : Fin n → Fin n → ℝ)
    (r : Fin n → ℝ) (h : ∀ i, |s * (∑ j, p i j) - 1| ≤ ε) :
    |mediaCelda s (fun i j => p i j * r i ^2) - mediaLinea s (fun i => r i ^ 2)| ≤
      ε * mediaLinea s (fun i => r i ^2) := by
  have a := errorLinea (w:=fun i => s * (∑ j, p i j)) hs r h
  simp only [mediaCelda,mediaLinea,mul_assoc,← sum_mul] at a ⊢
  exact a

theorem mediaCambio (s : ℝ) (p : Fin n → Fin n → ℝ) :
    mediaCelda s p = mediaCelda s (fun i j => p j i) := by
  simp only [mediaCelda,mediaLinea,← mul_sum]
  rw [sum_comm]

theorem sumaFibra {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℝ)
    (p : Fin n → Fin n → ℝ) (D : Fin n → Fin n → ι) (d : ι → ℝ) :
    mediaCelda s (fun i j => p i j * d (D i j) ^2) =
    mediaLinea s (fun k => (s*(∑ i, ∑ j, if D i j = k then p i j else 0)) * d k ^2) := by
  unfold mediaCelda mediaLinea
  simp only [mul_assoc, ← mul_sum]
  congr 1
  congr 1
  simp only [sum_mul,ite_mul, zero_mul]
  rw [sum_comm (s:=Finset.univ (α:=ι)) (t:=Finset.univ (α:=Fin n))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=Finset.univ (α:=ι)) (t:=Finset.univ (α:=Fin n))]
  simp

theorem errorOblicua {ι : Type} [Fintype ι] [DecidableEq ι] {s ε : ℝ}
    (hs : 0 ≤ s) (p : Fin n → Fin n → ℝ) (D : Fin n → Fin n → ι) (d u : ι → ℝ)
    (h : ∀ k, |s * (∑ i, ∑ j, if D i j = k then p i j else 0) - (1-u k)| ≤ ε) :
    |mediaCelda s (fun i j => p i j * d (D i j)^2) +
      mediaLinea s (fun k => u k * d k ^2) - mediaLinea s (fun k => d k ^2)| ≤
      ε * mediaLinea s (fun k => d k ^2) := by
  rw [sumaFibra,← energiaMediaAdd]
  simp only [← add_mul]
  apply errorLinea hs
  intro k
  rw [show ∀ a b : ℝ, a + b - 1 = a - (1-b) by intros;ring]
  exact h k

end
end ReinasEnergia
