import ReinasLlegadaSeis.MasasComunes
import Mathlib.Algebra.Order.Chebyshev

/-!
# L5, primera parte: Newton en norma del supremo y formas de los ejes

Sin máscaras todavía. Las filas y columnas son índices de `Fin s`; las que faltan llevan desplazamiento cero.

* `ccNewton`: si el jacobiano en cero de los márgenes tiene inversa acotada por K en la norma del supremo y el
  error de los márgenes es ≤ ε con 128 K² ε ≤ 1/2, hay un equilibrio con desplazamiento ≤ 2Kε.
* `ccEje`: brecha de las filas y columnas para masas N cercanas a la matriz equilibrada M.
* `ccCota`: esa brecha acota el inverso en la norma del supremo.
* `ccForma`: brecha completa, con las oblicuas, cuando cada vacante es al menos 3/4.
-/

namespace ReinasLlegadaSeis
open Finset Metric ReinasNexos
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-! ## Newton -/

theorem ccExp {δ x y : ℝ} (hδ : δ ≤ 1) (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
    |Real.exp x - Real.exp y - (x-y)| ≤ 2*δ*|x-y| := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp t - t) (Real.exp t - 1) t :=
    (Real.hasDerivAt_exp t).sub (hasDerivAt_id t)
  have h := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=2*δ)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => ?_) (abs_le.mp hy) (abs_le.mp hx)
  · simp only [Real.norm_eq_abs] at h
    rwa [show Real.exp x - Real.exp y - (x-y) = Real.exp x - x - (Real.exp y - y) by ring]
  · have ht' : |t| ≤ δ := abs_le.mpr ht
    have h1 := Real.abs_exp_sub_one_le (ht'.trans hδ)
    rw [Real.norm_eq_abs]
    linarith

theorem ccNewton {ι κ : Type} [Fintype ι] (I : Finset κ) (c : κ → ι → ℝ) (p : κ → ℝ)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hs : 128*K^2*ε ≤ 1/2)
    (hp : ∀ a ∈ I, 0 ≤ p a) (hc : ∀ a k, 0 ≤ c a k) (h4 : ∀ a ∈ I, ∑ k, c a k ≤ 4)
    (hm : ∀ k, |∑ a ∈ I, p a * c a k - 1| ≤ ε)
    (hJ : ∀ x : ι → ℝ, ‖x‖ ≤ K*‖fun k => ∑ a ∈ I, p a * c a k * ∑ l, c a l * x l + P x k‖) :
    ∃ x : ι → ℝ, ‖x‖ ≤ 2*K*ε ∧
      ∀ k, ∑ a ∈ I, p a * c a k * Real.exp (∑ l, c a l * x l) + P x k = 1 := by
  have hK0 : 0 < K := by linarith
  let r := 2*K*ε
  have hr : 0 ≤ r := by positivity
  have hKK : K*ε ≤ K^2*ε := mul_le_mul_of_nonneg_right (by nlinarith) hε
  have hr4 : 4*r ≤ 1 := by change 4*(2*K*ε) ≤ 1; linarith
  have hε1 : ε ≤ 1 := by nlinarith
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x k => ∑ a ∈ I, p a * c a k * ∑ l, c a l * x l + P x k
      map_add' := by
        intro x y
        funext k
        simp only [Pi.add_apply,mul_add,sum_add_distrib,map_add]
        ring
      map_smul' := by
        intro t x
        funext k
        simp only [Pi.smul_apply,smul_eq_mul,map_smul,RingHom.id_apply,mul_add,mul_sum]
        congr 1
        refine sum_congr rfl fun a _ => sum_congr rfl fun l _ => by ring }
  have hL : ∀ x, ‖x‖ ≤ K*‖L x‖ := hJ
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := hL x
    rw [hx,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  let e := LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  have he (u) : ‖e.symm u‖ ≤ K*‖u‖ := by
    have h := hL (e.symm u)
    change ‖e.symm u‖ ≤ K*‖e (e.symm u)‖ at h
    rwa [e.apply_symm_apply] at h
  let F : (ι → ℝ) → ι → ℝ := fun x k => ∑ a ∈ I, p a * c a k * Real.exp (∑ l, c a l * x l) + P x k - 1
  let T : (ι → ℝ) → ι → ℝ := fun x => x - e.symm (F x)
  have hlin (x : ι → ℝ) (a) (ha : a ∈ I) : |∑ l, c a l * x l| ≤ 4*‖x‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun l _ => ?_ : _ ≤ ∑ l, c a l * ‖x‖).trans ?_
    · rw [abs_mul,abs_of_nonneg (hc a l)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x l) (hc a l)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (h4 a ha) (norm_nonneg _)
  have hcon (x y : ι → ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖T x - T y‖ ≤ 1/2*‖x-y‖ := by
    have e1 : T x - T y = e.symm (L (x-y) - (F x - F y)) := by
      rw [map_sub]
      have : e.symm (L (x-y)) = x-y := e.symm_apply_apply (x-y)
      rw [this,map_sub]
      simp only [T]
      abel
    rw [e1]
    refine (he _).trans ?_
    have h2 : ‖L (x-y) - (F x - F y)‖ ≤ 64*r*‖x-y‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
      have e2 : (L (x-y) - (F x - F y)) k = ∑ a ∈ I, p a * c a k * (-(Real.exp (∑ l, c a l * x l) -
          Real.exp (∑ l, c a l * y l) - (∑ l, c a l * x l - ∑ l, c a l * y l))) := by
        change (∑ a ∈ I, p a * c a k * ∑ l, c a l * (x-y) l + P (x-y) k) -
          ((∑ a ∈ I, p a * c a k * Real.exp (∑ l, c a l * x l) + P x k - 1) -
            (∑ a ∈ I, p a * c a k * Real.exp (∑ l, c a l * y l) + P y k - 1)) = _
        simp only [map_sub,Pi.sub_apply,mul_sub,sum_sub_distrib,mul_neg,sum_neg_distrib]
        ring
      rw [e2,Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ a ∈ I, |p a * c a k * (-(Real.exp (∑ l, c a l * x l) -
          Real.exp (∑ l, c a l * y l) - (∑ l, c a l * x l - ∑ l, c a l * y l)))| ≤
          p a * c a k * (32*r*‖x-y‖) := by
        intro a ha
        have hpc := mul_nonneg (hp a ha) (hc a k)
        rw [abs_mul,abs_of_nonneg hpc,abs_neg]
        refine mul_le_mul_of_nonneg_left ?_ hpc
        have h5 := ccExp hr4 ((hlin x a ha).trans (by linarith)) ((hlin y a ha).trans (by linarith))
        have h6 : |∑ l, c a l * x l - ∑ l, c a l * y l| ≤ 4*‖x-y‖ := by
          have h7 := hlin (x-y) a ha
          simpa only [Pi.sub_apply,mul_sub,sum_sub_distrib] using h7
        refine h5.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq (by ring)))
      refine (sum_le_sum h3).trans ?_
      rw [← sum_mul]
      have h8 := (abs_le.mp (hm k)).2
      have h9 : 0 ≤ 32*r*‖x-y‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (show ∑ a ∈ I, p a * c a k ≤ 2 by linarith) h9]
    refine (mul_le_mul_of_nonneg_left h2 hK0.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    change K*(64*(2*K*ε)) ≤ 1/2
    linarith
  have h0 : ‖T 0‖ ≤ r/2 := by
    have e1 : T 0 = -e.symm (F 0) := by simp [T]
    rw [e1,norm_neg]
    refine (he _).trans ?_
    have : ‖F 0‖ ≤ ε := by
      refine (pi_norm_le_iff_of_nonneg hε).mpr fun k => ?_
      have e2 : F 0 k = ∑ a ∈ I, p a * c a k - 1 := by simp [F]
      rw [e2,Real.norm_eq_abs]
      exact hm k
    change _ ≤ 2*K*ε/2
    linarith [mul_le_mul_of_nonneg_left this hK0.le]
  have hmap : Set.MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    have hx' := mem_closedBall_zero_iff.mp hx
    refine mem_closedBall_zero_iff.mpr ?_
    have h1 := hcon x 0 hx' (by rw [norm_zero]; exact hr)
    rw [sub_zero] at h1
    have h2 := norm_add_le (T x - T 0) (T 0)
    rw [sub_add_cancel] at h2
    linarith
  have hC : ContractingWith (1/2 : ℝ≥0) (hmap.restrict T _ _) := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    simpa using hcon x y (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmap hC
    (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨x,mem_closedBall_zero_iff.mp hx,fun k => ?_⟩
  have h1 : e.symm (F x) = 0 := by
    have : x - e.symm (F x) = x := hfix
    exact sub_eq_self.mp this
  have h2 : F x = 0 := by simpa using h1
  have h3 := congrFun h2 k
  simp only [F,Pi.zero_apply] at h3
  linarith

/-! ## Brecha de los ejes -/

section Ejes
variable {s m : ℕ} {C σ θ ε : ℝ} {M N : Fin s → Fin s → ℝ} {F E : Finset (Fin s)} {X Y : Fin s → ℝ}

/-- Diferencia de las sumas de filas y columnas, repartida. -/
def ccDelta (m : ℕ) (X Y : Fin s → ℝ) : ℝ := (∑ i, X i - ∑ j, Y j)/(2*m)

/-- Término cruzado: la matriz equilibrada más una perturbación de filas y columnas pequeñas. -/
theorem ccCruce (hD : ReinasFisica.Newton.Datos M C (1-σ)) (hm : 0 < m) (hms : m ≤ s)
    (hX : ∀ i, i ∉ F → X i = 0) (hY : ∀ j, j ∉ E → Y j = 0)
    (hf : ∀ i ∈ F, ∑ j ∈ E, |N i j - M i j| ≤ θ) (hc : ∀ j ∈ E, ∑ i ∈ F, |N i j - M i j| ≤ θ) :
    -(σ+θ)*(∑ i, X i^2 + ∑ j, Y j^2) ≤
      2*∑ i, ∑ j, N i j*(X i*Y j) + (∑ i, X i - ∑ j, Y j)^2/(2*m) := by
  have hs : (0:ℝ) < s := by exact_mod_cast hD.pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hms' : (m:ℝ) ≤ s := by exact_mod_cast hms
  have h1 := Escala.energia hD.pos hD.filas hD.gap hD.g1 (X,Y)
  have h2 : (∑ i, X i * (Escala.J M (X,Y)).1 i) + ∑ j, Y j * (Escala.J M (X,Y)).2 j =
      (∑ i, X i^2 + ∑ j, Y j^2) + 2*∑ i, ∑ j, Escala.cen M i j*(X i*Y j) := by
    have e1 : ∑ i, X i * (Escala.J M (X,Y)).1 i = ∑ i, X i^2 + ∑ i, ∑ j, Escala.cen M i j*(X i*Y j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change X i * (X i + ∑ j, Escala.cen M i j * Y j) = _
      rw [mul_add,mul_sum,sq]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, Y j * (Escala.J M (X,Y)).2 j = ∑ j, Y j^2 + ∑ i, ∑ j, Escala.cen M i j*(X i*Y j) := by
      rw [sum_comm,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      change Y j * (Y j + ∑ i, Escala.cen M i j * X i) = _
      rw [mul_add,mul_sum,sq]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e1,e2]
    ring
  rw [h2] at h1
  have h3 : ∑ i, ∑ j, Escala.cen M i j*(X i*Y j) =
      ∑ i, ∑ j, M i j*(X i*Y j) - (s:ℝ)⁻¹*((∑ i, X i)*∑ j, Y j) := by
    simp only [Escala.cen,sub_mul,sum_sub_distrib,sum_mul_sum,← mul_sum]
  have h4 : |∑ i, ∑ j, (N i j - M i j)*(X i*Y j)| ≤ θ/2*(∑ i, X i^2 + ∑ j, Y j^2) := by
    have a1 : ∀ i j, |(N i j - M i j)*(X i*Y j)| ≤
        (if i ∈ F then if j ∈ E then |N i j - M i j| else 0 else 0)*((X i^2+Y j^2)/2) := by
      intro i j
      by_cases hi : i ∈ F
      · by_cases hj : j ∈ E
        · rw [if_pos hi,if_pos hj,abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (X i+Y j),sq_nonneg (X i-Y j)]
        · simp [hY j hj,hj]
      · simp [hX i hi,hi]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => a1 i j)).trans ?_)
    have a2 : ∑ i, ∑ j, (if i ∈ F then if j ∈ E then |N i j - M i j| else 0 else 0)*((X i^2+Y j^2)/2) =
        ∑ i, (if i ∈ F then ∑ j ∈ E, |N i j - M i j| else 0)*(X i^2/2) +
        ∑ j, (if j ∈ E then ∑ i ∈ F, |N i j - M i j| else 0)*(Y j^2/2) := by
      have b1 (i) : (if i ∈ F then ∑ j ∈ E, |N i j - M i j| else 0) =
          ∑ j, if i ∈ F then if j ∈ E then |N i j - M i j| else 0 else 0 := by
        split_ifs
        · rw [← sum_filter]
          simp
        · simp
      have b2 (j) : (if j ∈ E then ∑ i ∈ F, |N i j - M i j| else 0) =
          ∑ i, if i ∈ F then if j ∈ E then |N i j - M i j| else 0 else 0 := by
        split_ifs
        · rw [← sum_filter]
          simp
        · simp
      simp only [b1,b2,sum_mul]
      rw [sum_comm (s:=univ (α:=Fin s)) (f:=fun j i => (if i ∈ F then if j ∈ E then |N i j - M i j| else 0
        else 0)*(Y j^2/2)),← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [a2,mul_add,mul_sum,mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun j _ => ?_)
    · by_cases hi : i ∈ F
      · rw [if_pos hi]
        nlinarith [mul_le_mul_of_nonneg_right (hf i hi) (sq_nonneg (X i))]
      · simp [hX i hi]
    · by_cases hj : j ∈ E
      · rw [if_pos hj]
        nlinarith [mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg (Y j))]
      · simp [hY j hj]
  have h5 : ∑ i, ∑ j, (N i j - M i j)*(X i*Y j) =
      ∑ i, ∑ j, N i j*(X i*Y j) - ∑ i, ∑ j, M i j*(X i*Y j) := by
    simp only [sub_mul,sum_sub_distrib]
  have h6 := (abs_le.mp h4).1
  rw [h5] at h6
  rw [h3] at h1
  have h7 : 0 ≤ 2*(s:ℝ)⁻¹*((∑ i, X i)*∑ j, Y j) + (∑ i, X i - ∑ j, Y j)^2/(2*m) := by
    have c1 : (∑ i, X i - ∑ j, Y j)^2/(2*s) ≤ (∑ i, X i - ∑ j, Y j)^2/(2*m) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have c2 : 2*(s:ℝ)⁻¹*((∑ i, X i)*∑ j, Y j) + (∑ i, X i - ∑ j, Y j)^2/(2*s) =
        (∑ i, X i + ∑ j, Y j)^2/(2*s) := by
      field_simp
      ring
    have c3 : 0 ≤ (∑ i, X i + ∑ j, Y j)^2/(2*s) := by positivity
    linarith
  linarith

/-- Suma de cuadrados de los ejes, desarrollada. -/
theorem ccCuadrado : ∑ i, ∑ j, N i j*(X i+Y j)^2 =
    ∑ i, (∑ j, N i j)*X i^2 + ∑ j, (∑ i, N i j)*Y j^2 + 2*∑ i, ∑ j, N i j*(X i*Y j) := by
  simp only [sum_mul]
  rw [sum_comm (s:=univ (α:=Fin s)) (f:=fun j i => N i j*Y j^2),mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem ccEje (hD : ReinasFisica.Newton.Datos M C (1-σ)) (hm : 0 < m) (hms : m ≤ s)
    (hX : ∀ i, i ∉ F → X i = 0) (hY : ∀ j, j ∉ E → Y j = 0)
    (hf : ∀ i ∈ F, ∑ j ∈ E, |N i j - M i j| ≤ θ) (hc : ∀ j ∈ E, ∑ i ∈ F, |N i j - M i j| ≤ θ)
    (hf' : ∀ i ∈ F, 1-ε ≤ ∑ j, N i j) (hc' : ∀ j ∈ E, 1-ε ≤ ∑ i, N i j) :
    (1-σ-θ-ε)*(∑ i, X i^2 + ∑ j, Y j^2) ≤
      ∑ i, ∑ j, N i j*(X i+Y j)^2 + (∑ i, X i - ∑ j, Y j)^2/(2*m) := by
  have h1 := ccCruce hD hm hms hX hY hf hc
  have h2 : (1-ε)*∑ i, X i^2 ≤ ∑ i, (∑ j, N i j)*X i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ F
    · exact mul_le_mul_of_nonneg_right (hf' i hi) (sq_nonneg _)
    · simp [hX i hi]
  have h3 : (1-ε)*∑ j, Y j^2 ≤ ∑ j, (∑ i, N i j)*Y j^2 := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ E
    · exact mul_le_mul_of_nonneg_right (hc' j hj) (sq_nonneg _)
    · simp [hY j hj]
  rw [ccCuadrado]
  linarith

/-- La brecha de los ejes acota el desplazamiento en la norma del supremo. -/
theorem ccCota {γ β : ℝ} (hm : 0 < m) (hms : m ≤ s) (hC : 0 ≤ C) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hF : F.card = m) (hE : E.card = m)
    (hX : ∀ i, i ∉ F → X i = 0) (hY : ∀ j, j ∉ E → Y j = 0)
    (hN : ∀ i j, 0 ≤ N i j ∧ N i j ≤ C/s)
    (hf' : ∀ i ∈ F, 1/2 ≤ ∑ j, N i j) (hc' : ∀ j ∈ E, 1/2 ≤ ∑ i, N i j)
    (hg : γ*(∑ i, X i^2 + ∑ j, Y j^2) ≤
      ∑ i, ∑ j, N i j*(X i+Y j)^2 + (∑ i, X i - ∑ j, Y j)^2/(2*m))
    (hf : ∀ i ∈ F, |∑ j, N i j*(X i+Y j) + ccDelta m X Y| ≤ β)
    (hc : ∀ j ∈ E, |∑ i, N i j*(X i+Y j) - ccDelta m X Y| ≤ β) :
    (∀ i, |X i| ≤ 2*(1+(2*C+1)/γ)*β) ∧ ∀ j, |Y j| ≤ 2*(1+(2*C+1)/γ)*β := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hms' : (m:ℝ) ≤ s := by exact_mod_cast hms
  let T := ∑ i, |X i| + ∑ j, |Y j|
  have hT : 0 ≤ T := by positivity
  have hsX : ∑ i, |X i| = ∑ i ∈ F, |X i| :=
    (sum_subset (subset_univ F) fun i _ hi => by rw [hX i hi,abs_zero]).symm
  have hsY : ∑ j, |Y j| = ∑ j ∈ E, |Y j| :=
    (sum_subset (subset_univ E) fun j _ hj => by rw [hY j hj,abs_zero]).symm
  have h1 : T^2 ≤ 2*m*(∑ i, X i^2 + ∑ j, Y j^2) := by
    have a1 : (∑ i, |X i|)^2 ≤ m*∑ i, X i^2 := by
      rw [hsX,← hF]
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      simp only [sq_abs]
      exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    have a2 : (∑ j, |Y j|)^2 ≤ m*∑ j, Y j^2 := by
      rw [hsY,← hE]
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      simp only [sq_abs]
      exact sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
    change (∑ i, |X i| + ∑ j, |Y j|)^2 ≤ _
    nlinarith [sq_nonneg (∑ i, |X i| - ∑ j, |Y j|)]
  have h2 : ∑ i, ∑ j, N i j*(X i+Y j)^2 + (∑ i, X i - ∑ j, Y j)^2/(2*m) =
      ∑ i, X i*(∑ j, N i j*(X i+Y j) + ccDelta m X Y) +
        ∑ j, Y j*(∑ i, N i j*(X i+Y j) - ccDelta m X Y) := by
    have b1 : ∑ i, X i*(∑ j, N i j*(X i+Y j) + ccDelta m X Y) =
        ∑ i, (∑ j, N i j)*X i^2 + ∑ i, ∑ j, N i j*(X i*Y j) + (∑ i, X i)*ccDelta m X Y := by
      rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_add,mul_sum,sum_mul,← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have b2 : ∑ j, Y j*(∑ i, N i j*(X i+Y j) - ccDelta m X Y) =
        ∑ j, (∑ i, N i j)*Y j^2 + ∑ i, ∑ j, N i j*(X i*Y j) - (∑ j, Y j)*ccDelta m X Y := by
      rw [sum_mul,sum_comm (s:=univ (α:=Fin s)) (f:=fun i j => N i j*(X i*Y j)),← sum_add_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sub,mul_sum,sum_mul,← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [b1,b2,ccCuadrado]
    unfold ccDelta
    field_simp
    ring
  have h3 : ∑ i, X i*(∑ j, N i j*(X i+Y j) + ccDelta m X Y) +
      ∑ j, Y j*(∑ i, N i j*(X i+Y j) - ccDelta m X Y) ≤ β*T := by
    change _ ≤ β*(∑ i, |X i| + ∑ j, |Y j|)
    rw [mul_add,mul_sum,mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun j _ => ?_)
    · by_cases hi : i ∈ F
      · refine (le_abs_self _).trans ?_
        rw [abs_mul,mul_comm β]
        exact mul_le_mul_of_nonneg_left (hf i hi) (abs_nonneg _)
      · simp [hX i hi]
    · by_cases hj : j ∈ E
      · refine (le_abs_self _).trans ?_
        rw [abs_mul,mul_comm β]
        exact mul_le_mul_of_nonneg_left (hc j hj) (abs_nonneg _)
      · simp [hY j hj]
  have h4 : γ*T ≤ 2*m*β := by
    rcases hT.eq_or_lt with h0 | h0
    · rw [← h0,mul_zero]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      have := mul_le_mul_of_nonneg_left h1 hγ.le
      nlinarith [mul_le_mul_of_nonneg_left (hg.trans (h2.le.trans h3)) (by positivity : (0:ℝ) ≤ 2*m)]
  have h5 : T ≤ 2*m*β/γ := (le_div_iff₀ hγ).mpr (by rw [mul_comm]; exact h4)
  have h6 : C/s*T + T/(2*m) ≤ (2*C+1)/γ*β := by
    have a1 : C/s*T ≤ C/m*T :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hm' hms') hT
    have a2 : C/m*T + T/(2*m) = (C/m+1/(2*m))*T := by ring
    have a3 : (C/m+1/(2*m))*T ≤ (C/m+1/(2*m))*(2*m*β/γ) := mul_le_mul_of_nonneg_left h5 (by positivity)
    have a4 : (C/m+1/(2*m))*(2*m*β/γ) = (2*C+1)/γ*β := by field_simp; ring
    linarith
  have h7 : |ccDelta m X Y| ≤ T/(2*m) := by
    unfold ccDelta
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*m)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
    exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
  have key (a b c d : ℝ) (ha : 1/2 ≤ a) (hb : |a*b + c + d| ≤ β) (hc : |c| ≤ C/s*T) (hd : |d| ≤ T/(2*m)) :
      |b| ≤ 2*(1+(2*C+1)/γ)*β := by
    have e1 : |a*b| ≤ β + (C/s*T + T/(2*m)) := by
      have := abs_sub (a*b+c+d) (c+d)
      rw [show a*b+c+d-(c+d) = a*b by ring] at this
      linarith [abs_add c d]
    rw [abs_mul,abs_of_pos (by linarith : 0 < a)] at e1
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg b)]
  have hNs (i j) : |N i j| ≤ C/s := by rw [abs_of_nonneg (hN i j).1]; exact (hN i j).2
  have hCs : 0 ≤ C/s := div_nonneg hC (Nat.cast_nonneg _)
  constructor
  · intro i
    by_cases hi : i ∈ F
    · refine key (∑ j, N i j) (X i) (∑ j, N i j*Y j) (ccDelta m X Y) (hf' i hi) ?_ ?_ h7
      · have := hf i hi
        simpa only [mul_add,sum_add_distrib,← sum_mul] using this
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun j _ => ?_ : _ ≤ ∑ j, C/s*|Y j|).trans ?_
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hNs i j) (abs_nonneg _)
        · rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hCs
    · rw [hX i hi,abs_zero]
      positivity
  · intro j
    by_cases hj : j ∈ E
    · refine key (∑ i, N i j) (Y j) (∑ i, N i j*X i) (-ccDelta m X Y) (hc' j hj) ?_ ?_ (by rwa [abs_neg])
      · have := hc j hj
        rw [← sub_eq_add_neg]
        rw [show (∑ i, N i j)*Y j + ∑ i, N i j*X i = ∑ i, N i j*(X i+Y j) by
          simp only [mul_add,sum_add_distrib,← sum_mul]; ring]
        exact this
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum fun i _ => ?_ : _ ≤ ∑ i, C/s*|X i|).trans ?_
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hNs i j) (abs_nonneg _)
        · rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hCs
    · rw [hY j hj,abs_zero]
      positivity

/-- Brecha completa: cada oblicua se paga con su vacante. -/
theorem ccForma {γ₀ γ : ℝ} (O : Finset ℕ) (κ : Fin s → Fin s → Finset ℕ) (z t : ℕ → ℝ)
    (hγ : γ ≤ γ₀/2) (hγ' : γ ≤ 1/4) (hN : ∀ i j, 0 ≤ N i j)
    (hκ : ∀ i j, (κ i j).card ≤ 2) (hO : ∀ i j, N i j ≠ 0 → κ i j ⊆ O)
    (ht : ∀ k ∈ O, t k + ∑ i, ∑ j, (if k ∈ κ i j then N i j else 0) = 1) (ht' : ∀ k ∈ O, 3/4 ≤ t k)
    (hg : γ₀*(∑ i, X i^2 + ∑ j, Y j^2) ≤
      ∑ i, ∑ j, N i j*(X i+Y j)^2 + (∑ i, X i - ∑ j, Y j)^2/(2*m)) :
    γ*(∑ i, X i^2 + ∑ j, Y j^2 + ∑ k ∈ O, z k^2) ≤
      ∑ i, ∑ j, N i j*(X i+Y j+∑ k ∈ κ i j, z k)^2 + ∑ k ∈ O, t k*z k^2 +
        (∑ i, X i - ∑ j, Y j)^2/(2*m) := by
  have h1 : ∀ i j, N i j*(X i+Y j)^2/2 - 2*∑ k ∈ O, (if k ∈ κ i j then N i j else 0)*z k^2 ≤
      N i j*(X i+Y j+∑ k ∈ κ i j, z k)^2 := by
    intro i j
    by_cases h0 : N i j = 0
    · simp [h0]
    let W := ∑ k ∈ κ i j, z k
    have a1 : W^2 ≤ 2*∑ k ∈ κ i j, z k^2 := by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
      exact_mod_cast hκ i j
    have a2 : ∑ k ∈ O, (if k ∈ κ i j then N i j else 0)*z k^2 = N i j*∑ k ∈ κ i j, z k^2 := by
      simp only [ite_mul,zero_mul]
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hO i j h0),mul_sum]
    rw [a2]
    change _ ≤ N i j*(X i+Y j+W)^2
    have a3 : (X i+Y j)^2/2 - 2*∑ k ∈ κ i j, z k^2 ≤ (X i+Y j+W)^2 := by
      nlinarith [sq_nonneg (X i+Y j+2*W)]
    have := mul_le_mul_of_nonneg_left a3 (hN i j)
    linarith
  have h2 : ∑ i, ∑ j, ∑ k ∈ O, (if k ∈ κ i j then N i j else 0)*z k^2 = ∑ k ∈ O, (1-t k)*z k^2 := by
    rw [sum_congr rfl fun i _ => sum_comm,sum_comm]
    refine sum_congr rfl fun k hk => ?_
    simp only [← sum_mul]
    rw [← ht k hk]
    ring
  have h3 := sum_le_sum fun i (_ : i ∈ univ (α:=Fin s)) => sum_le_sum fun j (_ : j ∈ univ (α:=Fin s)) => h1 i j
  simp only [sum_sub_distrib,← mul_sum,← sum_div] at h3
  rw [h2] at h3
  have h4 : 1/4*∑ k ∈ O, z k^2 ≤ ∑ k ∈ O, t k*z k^2 - 2*∑ k ∈ O, (1-t k)*z k^2 := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun k hk => ?_
    nlinarith [mul_le_mul_of_nonneg_right (ht' k hk) (sq_nonneg (z k))]
  have h5 : 0 ≤ ∑ i, X i^2 + ∑ j, Y j^2 := by positivity
  have h6 : 0 ≤ ∑ k ∈ O, z k^2 := by positivity
  have h7 : 0 ≤ (∑ i, X i - ∑ j, Y j)^2/(2*m) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hγ h5,mul_le_mul_of_nonneg_right hγ' h6]

end Ejes

end
end ReinasLlegadaSeis
