import ReinasFormulas.LazosMB

/-! # Las potencias de R, del lado n al lado 2n

Las potencias de R están en la clase `lz_Cl` con constantes de la envolvente (1 + s)³ ρ^s: su norma es a lo
sumo la cota `md_B` de `ReinasCoste` y su paso sale del conmutador `md_conm`. -/
namespace ReinasTercero
open Finset ReinasCoste
noncomputable section
open scoped Classical
attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpIsBoundedSMul

variable {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {p : ℝ → ℝ → ℝ} {K Lp ε c₀ θ A : ℝ}

/-! ## 1. La envolvente -/

/-- La envolvente (1 + s)³ ρ^s, con ρ = 1 − θ c₀. -/
def lz_t (c₀ θ : ℝ) (s : ℕ) : ℝ := (1+(s:ℝ))^3 * (1-θ*c₀)^s

/-- La constante de las potencias en la envolvente. -/
def lz_E (θ A : ℝ) : ℝ := 1 + 4*θ*A

/-- La constante de las potencias en la clase. -/
def lz_q (K Lp ε θ A : ℝ) : ℝ := lz_E θ A + 2*θ*(lz_E θ A)^2 * lz_a K Lp ε

theorem lz_tPos (h : 0 ≤ 1-θ*c₀) (s : ℕ) : 0 ≤ lz_t c₀ θ s := by unfold lz_t; positivity

theorem lz_EPos (hθ : 0 < θ) (hA : 0 ≤ A) : 0 ≤ lz_E θ A := by unfold lz_E; positivity

theorem lz_qPos (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (hθ : 0 < θ) (hA : 0 ≤ A) : 0 ≤ lz_q K Lp ε θ A := by
  have h1 := lz_aPos hK hL he
  have h2 := lz_EPos hθ hA
  unfold lz_q; positivity

theorem lz_Bcota (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1/5) (hA : 0 ≤ A) (s : ℕ) :
    md_B c₀ θ A s ≤ lz_E θ A * lz_t c₀ θ s := by
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith
  refine (md_B_env hc hc1 hθ hθ5 hA s).trans ?_
  have h1 : (1:ℝ) ≤ 1+s := by have := Nat.cast_nonneg (α := ℝ) s; linarith
  have h2 : (1+(s:ℝ)) ≤ (1+s)^3 := by
    calc (1+(s:ℝ)) = (1+s)^1 := (pow_one _).symm
      _ ≤ (1+s)^3 := pow_le_pow_right₀ h1 (by norm_num)
  unfold lz_t lz_E
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ s)) (by positivity)

/-! ## 2. Las potencias de R -/

theorem lz_datoA {m : ℕ} {x : Fin m → Fin m → ℝ} (hm : 0 < m) (h : ∀ a, ∑ b, |matH m x a b| ≤ A) : 0 ≤ A := by
  have h0 : ((.R,0) : Fam × ℤ) ∈ todasFis m := by rw [fa_mem_todas]; simp [lineasFis,hm]
  exact (sum_nonneg fun b _ => abs_nonneg _).trans (h ⟨_,h0⟩)

theorem lz_potNorma {m : ℕ} {x : Fin m → Fin m → ℝ} (hm : 0 < m) (hB : BrechaFis c₀ 5 m x) (hc1 : c₀ ≤ 1)
    (hθ : 0 < θ) (hθ5 : θ ≤ 1/5) (hrow : ∀ a, ∑ b, |matH m x a b| ≤ A) (hent : ∀ a b, |matH m x a b| ≤ A/m)
    (s : ℕ) : ‖matR m x θ ^ s‖ ≤ md_B c₀ θ A s := by
  refine lz_accion (md_B_nonneg hB.1.le hc1 hθ hθ5 (lz_datoA hm hrow) s) fun v hv a => ?_
  simpa only [mul_one] using md_inf hm hB hc1 hθ hθ5 hrow hent v 1 hv s a

theorem lz_pasoPot (hn : 0 < n) (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A) (s : ℕ) :
    ‖lz_paso (fun n => lz_R T θ n ^ s) n‖ ≤
      θ * ‖lz_paso (lz_H T) n‖ * ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s-1-i) := by
  have hA := lz_datoA hn G.rn
  have hB := md_B_nonneg G.bn.1.le G.c1 G.t0 G.t5 hA
  have e0 : lz_R T θ (2*n) * md_J n (2*n) - md_J n (2*n) * lz_R T θ n = (-θ) • lz_paso (lz_H T) n := by
    unfold lz_R lz_paso lz_H matR
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.add_mul,Matrix.mul_add,smul_sub,smul_add,neg_smul]
    abel
  have e : lz_paso (fun n => lz_R T θ n ^ s) n = ∑ i ∈ range s,
      lz_R T θ (2*n) ^ i * ((-θ) • lz_paso (lz_H T) n) * lz_R T θ n ^ (s-1-i) := by
    rw [← e0]; exact md_conm _ _ _ s
  rw [e,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have h1 : ‖lz_R T θ (2*n) ^ i‖ ≤ md_B c₀ θ A i := lz_potNorma (by omega) G.bN G.c1 G.t0 G.t5 G.rN G.eN i
  have h2 : ‖lz_R T θ n ^ (s-1-i)‖ ≤ md_B c₀ θ A (s-1-i) := lz_potNorma hn G.bn G.c1 G.t0 G.t5 G.rn G.en _
  have h3 : ‖(-θ) • lz_paso (lz_H T) n‖ ≤ θ * ‖lz_paso (lz_H T) n‖ := by
    have := lz_escalaNorma (-θ) (lz_paso (lz_H T) n)
    rwa [abs_neg,abs_of_pos G.t0] at this
  have h4 : 0 ≤ θ * ‖lz_paso (lz_H T) n‖ := mul_nonneg G.t0.le (norm_nonneg _)
  calc _ ≤ ‖lz_R T θ (2*n) ^ i * ((-θ) • lz_paso (lz_H T) n)‖ * ‖lz_R T θ n ^ (s-1-i)‖ := lz_porNorma _ _
    _ ≤ (md_B c₀ θ A i * (θ * ‖lz_paso (lz_H T) n‖)) * md_B c₀ θ A (s-1-i) :=
        mul_le_mul ((lz_porNorma _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) (hB i))) h2 (norm_nonneg _)
          (mul_nonneg (hB i) h4)
    _ = _ := by ring

/-- Las potencias de R en la clase, con la envolvente. -/
theorem lz_clasePot (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A)
    (s : ℕ) : lz_Cl (fun n => lz_R T θ n ^ s) n (lz_q K Lp ε θ A * lz_t c₀ θ s) := by
  have hn := H.hn
  have hA := lz_datoA hn G.rn
  have hc := G.bn.1
  have hθ := G.t0
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith [G.c1,G.t5]
  have ht := lz_tPos hρ s
  have ha := lz_aPos H.K0 H.L0 H.e0
  have hE := lz_EPos hθ hA
  have hB := lz_Bcota hc G.c1 hθ G.t5 hA s
  have hq : lz_E θ A * lz_t c₀ θ s ≤ lz_q K Lp ε θ A * lz_t c₀ θ s := by
    refine mul_le_mul_of_nonneg_right ?_ ht
    unfold lz_q
    have : 0 ≤ 2*θ*(lz_E θ A)^2 * lz_a K Lp ε := by positivity
    linarith
  refine ⟨(lz_potNorma hn G.bn G.c1 hθ G.t5 G.rn G.en s).trans (hB.trans hq),
    (lz_potNorma (by omega) G.bN G.c1 hθ G.t5 G.rN G.eN s).trans (hB.trans hq),(lz_pasoPot hn G s).trans ?_⟩
  have h1 := (lz_claseH H).paso
  have h2 : ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s-1-i) ≤ 2*(lz_E θ A)^2 * lz_t c₀ θ s := by
    refine (md_conv_env hc G.c1 hθ G.t5 hA s).trans (le_of_eq ?_)
    unfold lz_E lz_t; ring
  have h3 : 0 ≤ ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s-1-i) := sum_nonneg fun i _ =>
    mul_nonneg (md_B_nonneg hc.le G.c1 hθ G.t5 hA i) (md_B_nonneg hc.le G.c1 hθ G.t5 hA _)
  calc _ ≤ θ * (lz_a K Lp ε/n) * (2*(lz_E θ A)^2 * lz_t c₀ θ s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hθ.le) h2 h3 (by positivity)
    _ = (2*θ*(lz_E θ A)^2 * lz_a K Lp ε) * lz_t c₀ θ s/n := by ring
    _ ≤ lz_q K Lp ε θ A * lz_t c₀ θ s/n := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht) (Nat.cast_nonneg _)
        unfold lz_q; linarith

end
end ReinasTercero
#print axioms ReinasTercero.lz_clasePot
