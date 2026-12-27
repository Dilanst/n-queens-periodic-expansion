import ReinasLimites.TensorMetaV2
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open Filter Topology

theorem planoDeDos {f : ℕ → ℝ} {t : ℝ} (h : ErrorO 2 (fun n => f n - t)) : plano2 f := by
  refine ⟨t,h,?_⟩
  obtain ⟨C,N,hC,hc⟩ := h
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (C/ε)
  refine ⟨max N K,?_⟩
  intro n hn hp
  have hr : (0:ℝ) < n := by exact_mod_cast hp
  rw [abs_mul,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (hc n (le_of_max_le_left hn) hp) hr.le).trans
  have h' : C/ε ≤ (n:ℝ) := hK.le.trans (by exact_mod_cast le_of_max_le_right hn)
  rw [show (n:ℝ)*(C/(n:ℝ)^2) = C/n by field_simp; ring]
  exact (div_le_iff₀ hr).mpr (by linarith only [(div_le_iff₀ he).mp h'])

theorem cerca : LeyCerca := by
  intro A f ha hf
  have h0 : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (𝓝 0) :=
    by
      have h : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [div_pow] using (h.pow 2)
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have h := (h0.const_mul A).eventually (gt_mem_nhds
      (show A*(0:ℝ) < ε/2 by linarith))
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    refine ⟨N+1,fun a hab b hbb => ?_⟩
    rw [Real.dist_eq]
    have h1 : A*(1/(a:ℝ)^2) < ε/2 := hN a (by omega)
    have h2 : A*(1/(b:ℝ)^2) < ε/2 := hN b (by omega)
    exact (hf a b (by omega) (by omega)).trans_lt (by linarith only [h1,h2])
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete hc
  have he (n : ℕ) (hn : 0 < n) : |f n - t| ≤ A/(n:ℝ)^2 := by
    have h := (h0.const_add (1/(n:ℝ)^2)).const_mul A
    have h' := (tendsto_const_nhds (x:=f n) |>.sub ht).abs
    rw [show A/(n:ℝ)^2 = A*(1/(n:ℝ)^2+0) by ring]
    exact le_of_tendsto_of_tendsto h' h (by
      filter_upwards [eventually_gt_atTop 0] with m hm using hf n m hn hm)
  exact ⟨⟨t,he⟩,planoDeDos (t:=t) ⟨A,0,ha,fun n _ => he n⟩⟩

theorem escalaPlano {f : ℕ → ℝ} (a : ℝ) (hf : plano2 f) :
    plano2 (fun n => a * f n) := by
  obtain ⟨t,⟨C,N,hC,h⟩,_⟩ := hf
  apply planoDeDos (t:=a*t)
  refine ⟨|a| * C,N,by positivity,?_⟩
  intro n hn hp
  dsimp only
  rw [← mul_sub,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h n hn hp) (abs_nonneg _)

theorem transportaPlano {f g : ℕ → ℝ} (h : ErrorO 2 (fun n => f n - g n)) (hg : plano2 g) :
    plano2 f := by
  obtain ⟨t,⟨C,N,hC,hu⟩,_⟩ := hg
  obtain ⟨B,M,hB,hv⟩ := h
  apply planoDeDos (t:=t)
  refine ⟨B+C,max M N,by positivity,?_⟩
  intro n hn hp
  rw [add_div]
  exact (abs_sub_le (f n) (g n) t).trans (add_le_add (hv n (le_of_max_le_left hn) hp)
    (hu n (le_of_max_le_right hn) hp))

theorem transporte : LeyTransporte := by
  intro l f F h
  funext n
  unfold bloque EnPasos
  rw [sum_div,sum_div]
  apply sum_congr rfl
  intro j _
  by_cases hj : l*j.val < n
  · rw [if_pos hj]
    let z := ((l*j.val:ℕ):ℝ)/n
    have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have hm : (0:ℝ) < ((n-l*j.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    have hz : 1-z = ((n-l*j.val:ℕ):ℝ)/n := by
      rw [Nat.cast_sub hj.le]
      dsimp [z]
      field_simp
    simp only [h n j.val hj,cuadradoS,centroS,←sum_div]
    change _ = _ * ((1-z)^2 * _) / _
    rw [hz]
    field_simp
    <;> ring
  · rw [if_neg hj]
    have hz : n-l*j.val = 0 := by omega
    have ht : IsEmpty (Fin (n-l*j.val)) := by rw [hz]; infer_instance
    simp

end
end ReinasLimites
