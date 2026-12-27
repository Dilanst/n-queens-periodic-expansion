import ReinasNewton.CambioMeta
import ReinasNewton.Respuesta
import ReinasNewton.FirmeTasa
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem cuadradoSalto {F : Perfil} {Y : Caminos} (hf : Fisico F) (hg : Normal F)
    (hy : valida F Y) : ∃ N : ℕ, 128 ≤ N ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
      ∀ i, Real.exp (Y n (k+1) i) - Real.exp (Y n k i) -
        Real.exp (Y n k i)*(Y n (k+1) i-Y n k i) ∈
          Set.Icc (0:ℝ) (C/(n:ℝ)^(2^(k+2):ℕ)) := by
  obtain ⟨N,hN,h⟩ := fuerte hf hg
  refine ⟨N,hN,fun k => ?_⟩
  obtain ⟨C,hC,hk⟩ := h k
  obtain ⟨D,hD,hk'⟩ := h (k+1)
  have hu := altoPos
  refine ⟨alto * Real.exp 1 * Real.exp 1 * (C+D)^2,by positivity,?_⟩
  intro n he i
  have hn : 0 < n := by omega
  have hreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x,⟨hx,hc⟩,_⟩ := unaTabla n (hN.trans he)
  obtain ⟨ha,ha'⟩ := hk n he (Y n) (hy n hn) x hx hc i
  obtain ⟨hb,hb'⟩ := hk' n he (Y n) (hy n hn) x hx hc i
  have ht := abs_sub_le (Y n k i) (levanta x i) (Y n (k+1) i)
  rw [abs_sub_comm (levanta x i)] at ht
  have herr : |Y n k i - Y n (k+1) i| ≤ (C+D)/(n:ℝ)^(2^(k+1):ℕ) := by
    rw [add_div]
    exact ht.trans (add_le_add ha (hb.trans
      (div_le_div_of_nonneg_left hD (by positivity)
        (pow_le_pow_right₀ hreal (by rw [pow_succ 2 (k+1)];omega)))))
  have hone : |Y n k i - Y n (k+1) i| ≤ 1 := by linarith only [ht,ha',hb']
  have htop : Real.exp (Y n (k+1) i) ∈ Set.Icc (0:ℝ) (alto * Real.exp 1) := by
    refine ⟨(Real.exp_pos _).le,?_⟩
    have e : Y n (k+1) i ≤ levanta x i + 1 := by linarith only [(abs_le.mp hb').2]
    apply (Real.exp_le_exp.mpr e).trans
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (bandaLevanta hx i).2 (Real.exp_pos _).le
  have hbr := (restoNewtonExp htop (abs_nonneg _) hone le_rfl).2
  refine ⟨hbr.1,hbr.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) herr 2)
    (show 0 ≤ alto * Real.exp 1 * Real.exp 1 by positivity)).trans
  rw [div_pow,← mul_div_assoc,pow_succ 2 (k+1),pow_mul (n:ℝ)]

theorem controlFuerte : LeyControlFuerte := by
  intro F Y hf hg hy
  obtain ⟨N,hN,h⟩ := cuadradoSalto hf hg hy
  refine ⟨N,hN,fun k => ?_⟩
  obtain ⟨C,hC,hk⟩ := h k
  refine ⟨2*C,by positivity,?_⟩
  intro b n he
  have hn : 0 < n := by omega
  unfold cambio respuesta toma
  by_cases h : b.lado n
  · rw [dif_pos h,dif_pos h,vistaResta,vistaLineal hn (hy n hn) 0]
    have hv := vistaCota (by positivity : 0 ≤ C/(n:ℝ)^(2^(k+2):ℕ)) hn (b.et h) _ (hk n he)
    rw [vistaResta,vistaResta,vistaLineal hn (hy n hn) k,← mul_div_assoc] at hv
    convert hv using 1
    ring
  rw [dif_neg h,dif_neg h,sub_zero]
  exact ⟨le_rfl,by positivity⟩

theorem umbralSalto (k : ℕ) : 2*((2^k : ℕ)+1) ≤ 2^(k+2) := by
  rw [pow_succ 2 (k+1),pow_succ 2 k]
  have := Nat.one_le_pow k 2 (by decide)
  omega

theorem controlD : LeyControlD := by
  intro F Y hf hg hy
  obtain ⟨N,hN,h⟩ := controlFuerte hf hg hy
  refine ⟨N,hN,fun k => ?_⟩
  obtain ⟨C,hC,hk⟩ := h k
  refine ⟨C,hC,?_⟩
  intro b n he
  have hn : 1 ≤ n := by omega
  have hreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨(hk b n he).1,(hk b n he).2.trans
    (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hreal (umbralSalto k)))⟩

end
end ReinasNewton
