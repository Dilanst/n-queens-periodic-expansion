import ReinasEstabilidad.Trayecto
import ReinasEstabilidad.PulsoMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

theorem pulsoPaso {A C : ℝ} (hn : 0 < n) (hc : 0 < C) (k : ℕ) :
    C*(n:ℝ)*(pulso A C n k)^2 = pulso A C n (k+1) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  unfold pulso
  rw [pow_succ 2 k,pow_mul]
  field_simp
  ring

theorem pulsoPotencia {A C : ℝ} (hn : 0 < n) (hc : 0 < C) (k : ℕ) :
    pulso A C n k = ((C*A)^(2^k : ℕ)/C)*(1/(n:ℝ))^((2^k : ℕ)+1) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  unfold pulso
  rw [div_pow,pow_succ,div_pow,one_pow]
  field_simp
  left; ring

theorem pulsoUnico : LeyPulso := by
  intro F hf hn
  obtain ⟨A,hA,hi⟩ := inicialFisico hf hn
  obtain ⟨C,hC,paso⟩ := newtonError bajoPos altoPos
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*C*A) (1/C))
  refine ⟨A,C,max 128 N,hA,hC,le_max_left _ _,?_⟩
  intro n h Y hY x hx hg
  have h₁ : 128 ≤ n := le_of_max_le_left h
  have h₂ : N ≤ n := le_of_max_le_right h
  have hn' : 0 < n := by omega
  have pn : (0:ℝ) < n := by exact_mod_cast hn'
  have hm := hN.le.trans (show (N:ℝ) ≤ n by exact_mod_cast h₂)
  have hca : C*A/(n:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ pn (by norm_num : (0:ℝ)<2)]
    linarith only [le_of_max_le_left hm]
  have hcn : 1 ≤ C*(n:ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hC).mp (le_of_max_le_right hm)
  have hlim (k : ℕ) : pulso A C n k ≤ ((1:ℝ)/2)^(2^k : ℕ) :=
    le_trans (div_le_self (by positivity) hcn)
      (pow_le_pow_left₀ (by positivity) hca _)
  have hlo (k : ℕ) : 0 ≤ pulso A C n k := by unfold pulso; positivity
  have hup (k : ℕ) : pulso A C n k ≤ 1 :=
    (hlim k).trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨y,_,hr,hc,hd,ha,hz⟩ := hi n h₁
  obtain ⟨hw,hw',_⟩ := levantaFisico n hn'
  have h₀ : Y 0 = levanta y := hY.1.trans (congrArg levanta (logInicio hr hc hd ha))
  have hab (k) : ∀ i, |Y k i - levanta x i| ≤ pulso A C n k := by
    induction k with
    | zero =>
      rw [h₀,show pulso A C n 0 = A/(n:ℝ)^2 by
        unfold pulso; rw [pow_zero,pow_one]; field_simp; ring]
      exact (hz x hx hg).2.2
    | succ k ih =>
      rw [← pulsoPaso hn' hC k]
      exact paso hn' hw hw' (raizTabla hx) (bandaLevanta hx) (hlo k) (hup k) ih (hY.2 k)
  intro k
  refine ⟨hlim k,hab k,fun i j => ?_⟩
  have h' := hab k (.inl (i,j))
  exact amplio (bandaLevanta hx (.inl (i,j))) h' (h'.trans (hup k))

theorem ordenCorto : LeyOrdenCorto := by
  intro F hf hn
  obtain ⟨A,C,N,hA,hC,hN,h⟩ := pulsoUnico hf hn
  refine ⟨N,hN,?_⟩
  intro k
  have hU := altoPos
  refine ⟨alto*Real.exp 1*((C*A)^(2^k : ℕ)/C),by positivity,?_⟩
  intro n h' Y hy x hx he q hq i j
  have hn' : 0 < n := by omega
  have pn : (1:ℝ) ≤ n := by exact_mod_cast hn'
  apply ((h n h' Y hy x hx he k).2.2 i j).trans
  rw [pulsoPotencia hn' hC,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) pn |>.trans (by norm_num)) (Nat.succ_le_succ hq)) (by positivity)

theorem propagadorCorto : LeyPropagadorCorto := by
  intro F hp hF
  obtain ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,aplica⟩ := fisicaInversa.2 hp hF
  refine ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,?_⟩
  intro T C
  obtain ⟨a,ha,por,perfil,_⟩ := aplica
  refine ⟨a,ha,perfil,?_⟩
  intro k
  obtain ⟨m,hm,hk⟩ := ordenCorto hp hF
  obtain ⟨e,he,hm'⟩ := hk k
  obtain ⟨n₀,_,h₀⟩ := por e he.le
  refine ⟨e,max m n₀,he,hm.trans (le_max_left _ _),?_⟩
  intro n hn kn Y hY x hx heq q h₁ h₂
  exact h₀ n (le_of_max_le_right hn) kn x hx heq _ _ (hm' n (le_of_max_le_left hn) Y hY x hx heq q h₂)
    (fun hh => by omega)

end
end ReinasEstabilidad
