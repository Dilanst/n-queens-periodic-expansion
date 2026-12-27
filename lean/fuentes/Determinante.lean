import Maximos

/-! det(S + E) es el producto de los valores propios no nulos de S. -/
namespace Elemental
open Finset Matrix
noncomputable section

/-- Caso general: matriz simétrica con núcleo de dimensión uno, generado por ξ. -/
theorem pdetMas {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {ξ : ι → ℝ}
    (h0 : M *ᵥ ξ = 0) (hk : ∀ x, M *ᵥ x = 0 → ∃ c : ℝ, x = c • ξ) :
    (M + Matrix.of fun i j => ξ i * ξ j / ∑ k, ξ k^2).det = pdet M := by
  classical
  obtain ⟨U,V,hV,hVU,hUV,hd⟩ : ∃ U V : Matrix ι ι ℝ, V = Uᵀ ∧ V*U=1 ∧ U*V=1 ∧
      V*M*U = diagonal hM.eigenvalues := by
    refine ⟨hM.eigenvectorUnitary,star (hM.eigenvectorUnitary : Matrix ι ι ℝ),?_,?_,?_,?_⟩
    · rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
    · exact unitary.coe_star_mul_self _
    · exact unitary.coe_mul_star_self _
    · exact hM.star_mul_self_mul_eq_diagonal
  set lam := hM.eigenvalues with hl
  let y := V *ᵥ ξ
  have hy (i) : lam i * y i = 0 := by
    have : diagonal lam *ᵥ y = 0 := by
      rw [← hd]
      change (V*M*U) *ᵥ (V *ᵥ ξ) = 0
      rw [mulVec_mulVec,Matrix.mul_assoc,hUV,Matrix.mul_one,← mulVec_mulVec,h0,mulVec_zero]
    have := congrFun this i
    rwa [mulVec_diagonal] at this
  have hc (i) (hi : lam i = 0) : ∃ c : ℝ, (Pi.single i 1 : ι → ℝ) = c • y := by
    have : M *ᵥ (U *ᵥ Pi.single i 1) = 0 := by
      have a : V *ᵥ (M *ᵥ (U *ᵥ Pi.single i 1)) = 0 := by
        rw [mulVec_mulVec,mulVec_mulVec,hd]
        funext k
        rw [mulVec_diagonal]
        by_cases hki : k = i
        · subst hki; simp [hi]
        · simp [hki]
      have b := congrArg (U *ᵥ ·) a
      simp only [mulVec_zero] at b
      rwa [mulVec_mulVec,hUV,one_mulVec] at b
    obtain ⟨c,h⟩ := hk _ this
    refine ⟨c,?_⟩
    have b := congrArg (V *ᵥ ·) h
    simp only [mulVec_mulVec,hVU,one_mulVec,mulVec_smul] at b
    exact b
  have hN : ∑ k, y k^2 = ∑ k, ξ k^2 := by
    have : y ⬝ᵥ y = ξ ⬝ᵥ ξ := by
      change (V *ᵥ ξ) ⬝ᵥ (V *ᵥ ξ) = _
      rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hV,transpose_transpose,← hV,hUV,one_mulVec]
    simpa only [dotProduct,pow_two] using this
  have hE : V * (Matrix.of fun i j => ξ i * ξ j / ∑ k, ξ k^2) * U =
      Matrix.of fun i j => y i * y j / ∑ k, ξ k^2 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.of_apply,y,mulVec,dotProduct,sum_mul,mul_sum,sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show V j a = U a j by rw [hV]; rfl]
    ring
  have hT : V * (M + Matrix.of fun i j => ξ i * ξ j / ∑ k, ξ k^2) * U =
      diagonal fun i => if lam i = 0 then 1 else lam i := by
    rw [Matrix.mul_add,Matrix.add_mul,hd,hE]
    ext i j
    rw [Matrix.add_apply,Matrix.of_apply,diagonal_apply,diagonal_apply]
    by_cases hi : lam i = 0
    · obtain ⟨c,h⟩ := hc i hi
      have h1 : 1 = c * y i := by simpa using congrFun h i
      have hc0 : c ≠ 0 := by rintro rfl; simp at h1
      have h2 (k) (hk : k ≠ i) : y k = 0 := by
        have : 0 = c * y k := by simpa [hk] using congrFun h k
        exact (mul_eq_zero.mp this.symm).resolve_left hc0
      have h3 : ∑ k, ξ k^2 = y i^2 := by
        rw [← hN,sum_eq_single i (fun k _ hk => by rw [h2 k hk]; ring) (fun h => (h (mem_univ _)).elim)]
      have hy0 : y i ≠ 0 := by rintro e; rw [e] at h1; simp at h1
      rw [h3,if_pos hi]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl,if_pos rfl,hi,zero_add,← pow_two,div_self (pow_ne_zero 2 hy0)]
      · rw [if_neg hij,if_neg hij,h2 j (Ne.symm hij)]; simp
    · have : y i = 0 := (mul_eq_zero.mp (hy i)).resolve_left hi
      rw [this,if_neg hi]; simp
  have hdet := congrArg det hT
  rw [det_mul,det_mul,det_diagonal] at hdet
  have hu : V.det * U.det = 1 := by rw [← det_mul,hVU,det_one]
  rw [pdet,dif_pos hM]
  calc _ = V.det * U.det * (M + Matrix.of fun i j => ξ i * ξ j / ∑ k, ξ k^2).det := by rw [hu,one_mul]
    _ = _ := by rw [← hdet]; ring

variable {n : ℕ}

/-- +1 en filas, -1 en columnas, 0 en oblicuas. -/
def xi : Linea n → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr _ => 0

theorem xiDos (n : ℕ) : ∑ k : Linea n, xi k^2 = 2*n := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [xi]
  ring

theorem simetrica (p : Fin n → Fin n → ℝ) : (S p).IsHermitian := by
  classical
  ext f f'
  simp only [S,conjTranspose_apply,Matrix.of_apply,star_trivial]
  congr 1
  · by_cases h : f = f'
    · subst h; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def dia (p : Fin n → Fin n → ℝ) : Linea n → ℝ
  | .inl _ => 0
  | .inr o => vac p o

open Classical in
theorem aplicaS (p : Fin n → Fin n → ℝ) (x : Linea n → ℝ) (f) : (S p *ᵥ x) f =
    dia p f * x f +
      ∑ i, ∑ j, (if toca f i j then 1 else 0) * g p i j * lee x i j := by
  simp only [mulVec,dotProduct,S,Matrix.of_apply,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_eq_single f (fun k _ hk => by rw [if_neg (Ne.symm hk),zero_mul])
      (fun h => (h (mem_univ _)).elim),if_pos rfl]
    cases f <;> rfl
  · simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold lee
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

/-- En un punto interior el pseudodeterminante es det(S+E). -/
theorem pdetS (hn : 0 < n) {p : Fin n → Fin n → ℝ} (hp : ∀ i j, 0 < p i j ∧ p i j < 1/4)
    (hv : ∀ o, 0 < vac p o) :
    (S p + Matrix.of fun i j => xi i * xi j / ∑ k : Linea n, xi k^2).det = pdet (S p) := by
  classical
  have hg (i j) : 0 < g p i j := by
    have := hp i j
    unfold g
    exact div_pos (mul_pos this.1 (by linarith)) (by linarith)
  refine pdetMas (simetrica p) ?_ ?_
  · funext f
    rw [aplicaS]
    have : ∀ i j, lee (xi (n:=n)) i j = 0 := fun i j => by rw [abreLee]; simp [xi]
    simp only [this,mul_zero,sum_const_zero,add_zero,Pi.zero_apply]
    rcases f with f | f <;> simp [dia,xi]
  · intro x hx
    have k1 : ∑ f, x f * ∑ i, ∑ j, (if toca f i j then 1 else 0) * g p i j * lee x i j =
        ∑ i, ∑ j, g p i j * (lee x i j)^2 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have : (lee x i j)^2 = (∑ f, if toca f i j then x f else 0) * lee x i j := by
        rw [pow_two]; congr 1
      rw [this,sum_mul,mul_sum]
      refine sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    have e : ∑ o, vac p o * x (.inr o)^2 + ∑ i, ∑ j, g p i j * (lee x i j)^2 = 0 := by
      have h : ∑ f, x f * (S p *ᵥ x) f = 0 := by simp [hx]
      have k2 : ∑ f, x f * (dia p f * x f) = ∑ o, vac p o * x (.inr o)^2 := by
        rw [Fintype.sum_sum_type]
        simp only [dia,zero_mul,mul_zero,sum_const_zero,zero_add]
        exact sum_congr rfl fun o _ => by ring
      rw [← h,← k1,← k2,← sum_add_distrib]
      exact sum_congr rfl fun f _ => by rw [aplicaS,mul_add]
    have a1 := sum_nonneg fun o (_ : o ∈ univ) => mul_nonneg (hv o).le (sq_nonneg (x (.inr o)))
    have a2 := sum_nonneg fun i (_ : i ∈ univ) => sum_nonneg fun j (_ : j ∈ univ) =>
      mul_nonneg (hg i j).le (sq_nonneg (lee x i j))
    have b1 (o) : x (.inr o) = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun o _ => mul_nonneg (hv o).le (sq_nonneg (x (.inr o)))).mp
        (by linarith) o (mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp this).resolve_left (hv o).ne')
    have b2 (i j) : lee x i j = 0 := by
      have t := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (hg i j).le (sq_nonneg (lee x i j))).mp (by linarith) i (mem_univ _)
      have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hg i j).le (sq_nonneg (lee x i j))).mp
        t j (mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp this).resolve_left (hg i j).ne')
    have b3 (i j : Fin n) : x (.inl (.inl i)) + x (.inl (.inr j)) = 0 := by
      have := b2 i j
      rw [abreLee,b1,b1] at this
      linarith
    let z : Fin n := ⟨0,hn⟩
    refine ⟨x (.inl (.inl z)),?_⟩
    funext f
    rcases f with (i | j) | o
    · have := b3 i z; have := b3 z z
      simp [xi]; linarith
    · have := b3 z j
      simp [xi]; linarith
    · simp [xi,b1]

end
end Elemental
