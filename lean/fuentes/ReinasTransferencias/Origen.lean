import ReinasNudos

/-! El bloque de origen y la variación por entrada. -/
namespace ReinasTransferencias.Origen
open ReinasNudos ReinasNudos.Disco ReinasFisica ReinasFisica.Newton ReinasFisica.Coordenadas
open ReinasComponentes.Llegada ReinasDiscos.Ancla ReinasCatalogo ReinasCatalogo.Masa
open ReinasEtiquetas Finset Metric Matrix
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1500

variable {s : ℕ} {M : Fin s → Fin s → ℝ} {C γ t δ σ : ℝ}
    {u v : Campo s} {x : E s}

theorem accion (B : Matrix (Fin s) (Fin s) ℂ) (hB : ‖B‖ ≤ σ) (y : Fin s → ℂ) :
    ∑ i, ‖(B *ᵥ y) i‖^2 ≤ σ^2 * ∑ i, ‖y i‖^2 := by
  let w := (EuclideanSpace.equiv (Fin s) ℂ).symm y
  have he := (B.l2_opNorm_mulVec w).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have he' := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at he'
  exact he'

theorem original (h : ‖axial M‖ ≤ σ) : ‖Canonico.axial M‖ ≤ σ := by
  have hσ := (norm_nonneg _).trans h
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hσ
  intro z
  have h₁ := accion (axial M) h (fun j => z (.inr j))
  have h₂ := accion (axial M)ᴴ ((Matrix.l2_opNorm_conjTranspose _).le.trans h)
    (fun i => z (.inl i))
  have hl (i : Fin s) : (Canonico.axial M *ᵥ z) (.inl i) =
      (axial M *ᵥ fun j => z (.inr j)) i := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Canonico.axial,axial]
  have hr (j : Fin s) : (Canonico.axial M *ᵥ z) (.inr j) =
      ((axial M)ᴴ *ᵥ fun i => z (.inl i)) j := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Canonico.axial,axial]
  change ‖vector ((Canonico.axial M).mulVec z)‖ ≤ σ * ‖z‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  change ∑ i, ‖(Canonico.axial M *ᵥ z) i‖^2 ≤ _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  simp only [hl,hr]
  exact (add_le_add h₁ h₂).trans_eq (add_comm _ _)

theorem variacionExp {z : ℂ} {d : ℝ} (hz : ‖z‖ ≤ d) :
    ‖Complex.exp z - 1‖ ≤ Real.exp d - 1 := by
  have hh : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  exact hh.trans (sub_le_sub (Real.exp_le_exp.mpr hz) le_rfl)
  
def variacion (C t δ : ℝ) := (C*(Real.exp (2*δ)-1)+t*(C+1))/(1-t)

theorem entrada (hM : Newton.Datos M C γ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : Centro.Campos M u v t δ) (hx : x ∈ ball (0:E s) (t*s)) (i j : Fin s) :
    ‖Centro.valor M u v x i j - (centrada M (i,j):ℂ)‖ ≤ variacion C t δ / s := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast hM.pos
  have hC := zero_lt_one.trans_le hM.capacidad
  have hL : 0 < 1-t := by linarith only [ht']
  have hdiff : ‖(s:ℂ) - Integral.tam x‖ ≤ t*s := by
    rw [norm_sub_rev]
    exact (Integral.tamCerca x).trans (mem_ball_zero_iff.mp hx).le
  have hlow : (1-t)*s ≤ ‖Integral.tam x‖ := by
    have hlo := norm_sub_norm_le (s:ℂ) (Integral.tam x)
    rw [Complex.norm_natCast] at hlo
    linarith only [hlo,hdiff]
  have hpos := lt_of_lt_of_le (mul_pos hL hs) hlow
  have hh : Integral.tam x ≠ 0 := norm_pos_iff.mp hpos
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hM.pos.ne'
  have hm : ‖(M i j:ℂ)‖ ≤ C/s := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hM.entrada i j).1]
    exact (hM.entrada i j).2
  have he := variacionExp (z := u i x + v j x) (d := 2*δ)
    ((norm_add_le _ _).trans ((add_le_add (h.ca i x hx) (h.cb j x hx)).trans_eq (two_mul δ).symm))
  have hz : ‖(centrada M (i,j):ℂ)‖ ≤ (C+1)/s := by
    simp only [centrada,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast]
    apply (norm_sub_le _ _).trans
    rw [norm_inv,Complex.norm_natCast,add_div,one_div]
    exact add_le_add hm le_rfl
  have hid : (Centro.valor M u v x i j - (centrada M (i,j):ℂ)) * Integral.tam x =
      (s:ℂ) * (M i j:ℂ) * (Complex.exp (u i x + v j x) - 1) +
        ((s:ℂ)-Integral.tam x) * (centrada M (i,j):ℂ) := by
    simp only [Centro.valor,centrada,Complex.ofReal_sub,Complex.ofReal_inv,
      Complex.ofReal_natCast]
    field_simp
    ring
  have hB : 0 ≤ variacion C t δ / s := by
    have hE := (norm_nonneg _).trans he
    unfold variacion
    exact div_nonneg (div_nonneg (add_nonneg (mul_nonneg hC.le hE)
      (mul_nonneg ht (by positivity))) hL.le) hs.le
  apply le_of_mul_le_mul_right _ hpos
  rw [←norm_mul,hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast]
  refine (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hm hs.le) he (norm_nonneg _) (by positivity))
    (mul_le_mul hdiff hz (norm_nonneg _) (by positivity))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow hB)
  unfold variacion
  have sc (d : ℝ) : (s:ℝ) * (d/s) = d := by field_simp
  have dc (d : ℝ) : d/(1-t)/s *((1-t)*s) = d := by field_simp
  rw [sc,mul_assoc t (s:ℝ),sc,dc]

theorem diferencia (hM : Newton.Datos M C γ) (hr : Radios C γ t δ) (ht : t ≤ 1/2)
    (h : Centro.Campos M u v t δ) (hx : x ∈ ball (0:E s) (t*s)) (i j : Lado s) :
    ‖Centro.bloque M u v x i j - Canonico.axial M i j‖ ≤ variacion C t δ / s := by
  have hp : 0 ≤ variacion C t δ / s := by
    have hd := hr.d0
    have hC := zero_lt_one.trans_le hM.capacidad
    have h1 : 0 ≤ 1-t := by linarith only [ht]
    have h₂ : 0 ≤ Real.exp (2*δ)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
    have ht' := hr.c0
    unfold variacion
    exact div_nonneg (div_nonneg (add_nonneg (mul_nonneg hC.le h₂)
      (mul_nonneg ht'.le (by positivity))) h1) (by positivity)
  have hv : ‖(0:ℂ)-0‖ ≤ variacion C t δ / s := by simpa only [sub_zero,norm_zero] using hp
  rcases i with i|i <;> rcases j with j|j
  · exact hv
  · exact entrada hM hr.c0.le ht h hx i j
  · exact entrada hM hr.c0.le ht h hx j i
  · exact hv

end
end ReinasTransferencias.Origen
