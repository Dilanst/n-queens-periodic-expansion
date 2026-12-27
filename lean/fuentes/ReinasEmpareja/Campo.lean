import ReinasEmpareja.Oblicuas

namespace ReinasEmpareja.Campo
open Finset ReinasRecorte ReinasExtraccion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {s : ℕ} {A : Finset (Fin s × Fin s)}
    {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop}
    {M : Fin s → Fin s → ℝ}

def parcial (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (Y : Finset (Fin s)) (σ : Equiv.Perm (Fin s)) :=
  (∀ i, (i,σ i) ∈ A) ∧ ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ¬D (i,σ i) (j,σ j)

def masa (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (Y : Finset (Fin s)) : ℝ :=
  ((univ.filter (parcial A D Y)).card:ℝ)

theorem enFila {σ : Equiv.Perm (Fin s)} (h : ∀ i, (i,σ i) ∈ A) (Y : Finset (Fin s)) :
    Oblicuas.vale D ((A.filter fun p => p.1 ∈ Y).filter fun e => σ e.1 = e.2) ↔
      ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ¬D (i,σ i) (j,σ j) := by
  constructor
  · intro hv i hi j hj hij
    exact hv (i,σ i) (mem_filter.mpr ⟨mem_filter.mpr ⟨h i,hi⟩,rfl⟩)
      (j,σ j) (mem_filter.mpr ⟨mem_filter.mpr ⟨h j,hj⟩,rfl⟩)
      (fun e => hij (congrArg Prod.fst e))
  · rintro hv ⟨i,u⟩ hi ⟨j,v⟩ hj hij
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨hj',he'⟩ := mem_filter.mp hj
    change σ i = u at he
    change σ j = v at he'
    subst u v
    exact hv i (mem_filter.mp hi').2 j (mem_filter.mp hj').2 (by intro e; subst j; exact hij rfl)

theorem fibra (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (Y : Finset (Fin s)) (σ : Equiv.Perm (Fin s)) :
    (if parcial A D Y σ then (1:ℝ) else 0) =
      (∏ i, if (i,σ i) ∈ A then (1:ℝ) else 0) *
        Oblicuas.legal D ((A.filter fun p => p.1 ∈ Y).filter fun e => σ e.1 = e.2) := by
  by_cases h : ∀ i, (i,σ i) ∈ A
  · simp [parcial,Oblicuas.legal,enFila h,h]
  · have hn := h
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (by rw [if_neg hi]),zero_mul,if_neg (fun e => h e.1)]

/-- El mismo factor sirve para el extremo lleno y para cada conjunto de filas activas. -/
theorem normaliza (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    {a b : Fin s → ℝ}
    (hd : ∀ i j, (if (i,j) ∈ A then (1:ℝ) else 0) = a i * b j * M i j)
    (hp : 0 < perHoja M)
    (hf : 0 < (∏ i, a i) * ∏ j, b j)
    (Y : Finset (Fin s)) :
    masa A D Y =
      Real.exp (Real.log ((∏ i, a i) * ∏ j, b j) + Real.log (perHoja M)) *
        activaMenor M (Oblicuas.legal D) (A.filter fun p => p.1 ∈ Y) := by
  rw [Real.exp_add,Real.exp_log hf,Real.exp_log hp,activaMenor,mul_assoc,
    ← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne',mul_sum]
  classical
  have he : masa A D Y = ∑ σ : Equiv.Perm (Fin s), if parcial A D Y σ then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [he]
  refine sum_congr rfl fun σ _ => ?_
  rw [fibra]
  simp_rw [hd]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp σ b,mul_assoc]

theorem lleno (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) :
    masa A D univ = ((univ.filter fun σ : Equiv.Perm (Fin s) =>
      (∀ i, (i,σ i) ∈ A) ∧ ∀ i j, i ≠ j → ¬D (i,σ i) (j,σ j)).card:ℝ) := by
  have h : parcial A D univ = (fun σ => (∀ i, (i,σ i) ∈ A) ∧ ∀ i j, i ≠ j → ¬D (i,σ i) (j,σ j)) := by
    funext σ
    simp [parcial]
  unfold masa
  refine congrArg (fun W : Finset (Equiv.Perm (Fin s)) => (W.card:ℝ)) ?_
  ext σ
  simp only [mem_filter,h]

end
end ReinasEmpareja.Campo
