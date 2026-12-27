import GaussR6A

/-! Absorción de un vértice cuadrático en un anillo donde su exponencial es una suma finita exacta. -/
namespace FilasR6.Gau
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {α R : Type} [CommRing R]

/-- Exponencial cortada en n, con los inversos factoriales c. -/
def expo {A : Type} [CommRing A] (c : ℕ → A) (n : ℕ) (V : A) : A := ∑ k ∈ range (n+1), c k * V^k

/-- Si V es nilpotente, el corte no se ve al derivar. -/
theorem derivaExpo (c : ℕ → R) (hc : ∀ k, ((k+1:ℕ):R) * c (k+1) = c k) (n : ℕ) (V : MvPolynomial α R)
    (hV : V^(n+1) = 0) (q : α) :
    pderiv q (expo (fun k => C (c k)) n V) = expo (fun k => C (c k)) n V * pderiv q V := by
  have e (k : ℕ) : pderiv q (C (c (k+1)) * V^(k+1)) = C (c k) * V^k * pderiv q V := by
    rw [pderiv_C_mul,Derivation.leibniz_pow,Nat.add_sub_cancel,← hc k,C_mul,map_natCast,
      nsmul_eq_mul,smul_eq_mul]
    ring
  have h0 : C (c n) * V^n * pderiv q V = 0 := by rw [← e,hV,mul_zero,map_zero]
  unfold expo
  rw [map_sum,sum_range_succ',sum_range_succ _ n,add_mul,h0,sum_mul]
  simp only [e,pow_zero,mul_one,pderiv_C]

section Cuadratico
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → α) (Q : α → α → R) (H : Matrix ι ι R) (m : R)

/-- El vértice cuadrático. El escalar m es un medio. -/
def cuad : MvPolynomial α R := ∑ i, ∑ j, C (m * H i j) * (X (e i) * X (e j))

def sitiosM : Matrix ι ι R := fun i j => Q (e i) (e j)

def vestido (n : ℕ) : Matrix ι ι R := H * ∑ l ∈ range (n+1), (sitiosM e Q * H)^l

variable {e Q H m} (he : Function.Injective e) (hh : ∀ i j, H i j = H j i) (hm : m + m = 1)

include he hh hm in
theorem derivaCuad (i : ι) : pderiv (e i) (cuad e H m) = ∑ j, C (H i j) * X (e j) := by
  unfold cuad
  have hx (a : ι) : pderiv (e i) (X (e a) : MvPolynomial α R) = if a = i then 1 else 0 := by
    rw [pderiv_X]
    by_cases h : a = i
    · subst h; simp
    · rw [if_neg h,Pi.single_eq_of_ne (fun k => h (he k))]
  have ht (a b : ι) : pderiv (e i) (C (m * H a b) * (X (e a) * X (e b))) =
      (if a = i then C (m * H a b) * X (e b) else 0) + (if b = i then C (m * H a b) * X (e a) else 0) := by
    rw [pderiv_C_mul,Derivation.leibniz,hx,hx]
    split_ifs
    all_goals simp [mul_add]
    all_goals ring
  simp only [map_sum,ht,sum_add_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hh j i,← add_mul,← C_add,← add_mul,hm,one_mul]

omit [DecidableEq ι] in
theorem derivaFuera (q : α) (hq : ∀ i, e i ≠ q) : pderiv q (cuad e H m) = 0 := by
  unfold cuad
  simp only [map_sum]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [pderiv_C_mul,Derivation.leibniz,pderiv_X_of_ne (hq i),pderiv_X_of_ne (hq j)]
  simp

variable (hp : LeyPaso) (hs : ∀ a b, Q a b = Q b a) {c : ℕ → R} (hc : ∀ k, ((k+1:ℕ):R) * c (k+1) = c k)
  {n : ℕ} (hC : (cuad e H m)^(n+1) = 0) (hM : (sitiosM e Q * H)^(n+1) = 0)

include he hh hm hp hs hc hC hM in
/-- El funcional con el vértice dentro cumple la recurrencia con la entrada vestida. -/
theorem pasoVestido (p : α) (F : MvPolynomial α R) :
    gaussL Q (expo (fun k => C (c k)) n (cuad e H m) * (X p * F)) =
      ∑ q ∈ F.vars, (Q p q + ∑ i, ∑ k, Q p (e i) * vestido e Q H n i k * Q (e k) q) *
        gaussL Q (expo (fun k => C (c k)) n (cuad e H m) * pderiv q F) := by
  set E := expo (fun k => C (c k)) n (cuad e H m) with hE
  let T := (E*F).vars ∪ F.vars ∪ univ.image e
  let D : α → R := fun p => ∑ q ∈ T, Q p q * gaussL Q (E * pderiv q F)
  let v : ι → R := fun j => gaussL Q (E * (X (e j) * F))
  have h1 (p : α) : gaussL Q (E * (X p * F)) = D p + ∑ i, Q p (e i) * (H.mulVec v) i := by
    rw [mul_left_comm,pasoEn hp hs p (E*F) T (subset_union_left.trans subset_union_left)]
    have hd (q : α) : pderiv q (E*F) = E * pderiv q F + E * (pderiv q (cuad e H m) * F) := by
      rw [Derivation.leibniz,hE,derivaExpo c hc n _ hC,smul_eq_mul,smul_eq_mul]
      ring
    simp only [hd,map_add,mul_add,sum_add_distrib]
    congr 1
    rw [← sum_subset (s₁:=univ.image e) subset_union_right (fun q _ hq => by
      rw [derivaFuera q (fun i h => hq (mem_image.mpr ⟨i,mem_univ _,h⟩)),zero_mul,mul_zero,map_zero,mul_zero]),
      sum_image (fun a _ b _ h => he h)]
    refine sum_congr rfl fun i _ => congrArg (Q p (e i) * ·) ?_
    rw [derivaCuad he hh hm i,sum_mul,mul_sum,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show E * (C (H i j) * X (e j) * F) = C (H i j) * (E * (X (e j) * F)) by ring,gaussC]
  have h2 : v = (fun i => D (e i)) + (sitiosM e Q * H).mulVec v := by
    funext i
    rw [Pi.add_apply,← Matrix.mulVec_mulVec]
    exact h1 (e i)
  have h3 : v = (∑ l ∈ range (n+1), (sitiosM e Q * H)^l).mulVec (fun i => D (e i)) := by
    have hg : (∑ l ∈ range (n+1), (sitiosM e Q * H)^l) * (1 - sitiosM e Q * H) = 1 := by
      rw [geom_sum_mul_neg,hM,sub_zero]
    have hw : (fun i => D (e i)) = (1 - sitiosM e Q * H).mulVec v := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec]
      exact eq_sub_of_add_eq h2.symm
    rw [hw,Matrix.mulVec_mulVec,hg,Matrix.one_mulVec]
  have h4 : H.mulVec v = (vestido e Q H n).mulVec (fun i => D (e i)) := by
    conv_lhs => rw [h3]
    rw [Matrix.mulVec_mulVec]
    rfl
  rw [h1,h4,sum_subset (s₁:=F.vars) (s₂:=T) (subset_union_right.trans subset_union_left)
    (fun q _ hq => by rw [pderiv_eq_zero_of_not_mem_vars hq,mul_zero,map_zero,mul_zero])]
  simp only [add_mul,sum_add_distrib,D,Matrix.mulVec,dotProduct,mul_sum,sum_mul]
  congr 1
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=T)]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => by ring

include he hh hm hp hs hc hC hM in
/-- Absorción exacta: el valor con el vértice es el factor común por el valor con la entrada vestida. -/
theorem absorbe (K : α → α → R) (hK : ∀ a b, K a b = K b a)
    (hv : ∀ p q, K p q = Q p q + ∑ i, ∑ k, Q p (e i) * vestido e Q H n i k * Q (e k) q)
    (F : MvPolynomial α R) :
    gaussL Q (expo (fun k => C (c k)) n (cuad e H m) * F) =
      gaussL Q (expo (fun k => C (c k)) n (cuad e H m)) * gaussL K F := by
  have h := unicidad K ((gaussL Q).comp (LinearMap.mulLeft R (expo (fun k => C (c k)) n (cuad e H m))))
    (gaussL K) (fun p F => by
      simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply]
      rw [pasoVestido he hh hm hp hs hc hC hM]
      exact sum_congr rfl fun q _ => by rw [hv])
    (fun p F => pasoEn hp hK p F _ (Subset.refl _)) F
  simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,gauss1,mul_one] using h

end Cuadratico
end
end FilasR6.Gau
