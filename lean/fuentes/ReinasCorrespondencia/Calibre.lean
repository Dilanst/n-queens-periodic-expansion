import ReinasExtraccion
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasOperador ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {U : Atomos} {L : Finset ℕ} {w x : Finset ℕ → ℂ → ℂ}
    {Z Y P H v : ℂ → ℂ} {b r K : ℝ} {J n : ℕ}

def Calibre (U : Atomos) (L : Finset ℕ) (w x : Finset ℕ → ℂ → ℂ)
    (u : ℕ → ℂ → ℂ) : Prop :=
  ∀ e ∈ fibrasFila U L, ∀ z, x e z = w e z * Complex.exp (∑ j ∈ e, u j z)

def sumaCampo (L : Finset ℕ) (u : ℕ → ℂ → ℂ) (z : ℂ) := ∑ j ∈ L, u j z

theorem sumaDeLineas {X : Atomos} (hX : X ∈ familiaFila U L) (f : ℕ → ℂ) :
    ∑ e ∈ X, ∑ j ∈ e, f j = ∑ j ∈ L, f j := by
  obtain ⟨hs,hu⟩ := enFamilia.mp hX
  have una (e) (he : e ∈ X) :
      ∑ j ∈ e, f j = ∑ j ∈ L, if j ∈ e then f j else 0 := by
    rw [← sum_filter]
    congr 1
    exact Finset.ext fun j => ⟨fun hj => mem_filter.mpr
      ⟨(mem_filter.mp (hs he)).2 hj,hj⟩,fun hj => (mem_filter.mp hj).2⟩
  rw [sum_congr rfl una,sum_comm]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨e,⟨he,hj'⟩,heq⟩ := hu j hj
  rw [sum_eq_single_of_mem e he,if_pos hj']
  intro a ha hne
  exact if_neg (fun hh => hne (heq a ⟨ha,hh⟩))

theorem particionCalibre {u : ℕ → ℂ → ℂ} (h : Calibre U L w x u) (z : ℂ) :
    particionMascara U x L z = particionMascara U w L z * Complex.exp (sumaCampo L u z) := by
  unfold particionMascara Zfila sumaCampo
  rw [sum_mul]
  apply sum_congr rfl
  intro X hX
  rw [prod_congr rfl (fun e he => h e ((enFamilia.mp hX).1 he) z),
    prod_mul_distrib,← Complex.exp_sum,sumaDeLineas hX]

theorem logLocal (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0) :
    ∀ᶠ z in 𝓝 0, Complex.log (Complex.exp (v z)) = v z := by
  have lim : Tendsto (fun z => (v z).im) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,hv0,Complex.zero_im] using
      (Complex.continuous_im.continuousAt.comp hv.continuousAt).tendsto
  filter_upwards [lim (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with z hz
  exact Complex.log_exp hz.1 hz.2.le

theorem logCambia (hz : AnalyticAt ℂ Z 0) (hn : Z 0 ≠ 0)
    (hv : AnalyticAt ℂ v 0) (he : ∀ z, Y z = Z z * Complex.exp (v z)) :
    ∀ᶠ z in 𝓝 0, Complex.log (Y z / Y 0) =
      Complex.log (Z z / Z 0) + (v z - v 0) := by
  have ha : AnalyticAt ℂ (fun z => Z z / Z 0) 0 := hz.div analyticAt_const hn
  have hb : AnalyticAt ℂ (fun z => Complex.log (Z z / Z 0) + (v z - v 0)) 0 :=
    (ha.clog (by simp [div_self hn])).add (hv.sub analyticAt_const)
  filter_upwards [logLocal hb (by simp [div_self hn]),hz.continuousAt.eventually_ne hn] with z h hne
  rw [Complex.exp_add,Complex.exp_log (div_ne_zero hne hn),Complex.exp_sub,
    div_mul_div_comm,← he,← he] at h
  exact h

/-- Se puede emplear un potencial de líneas diferente en cada hija.
    El desplazamiento se retira de la acción y del potencial simultáneamente. -/
theorem vuelveApertura (hz : AnalyticAt ℂ Z 0) (hv : AnalyticAt ℂ v 0)
    (he : ∀ z, Y z = Z z * Complex.exp (v z))
    (hh : Apertura Y (fun z => P z + v z) r b K J n) :
    Apertura Z P r b K J n := by
  obtain ⟨s,A,W,M,hb,hs,ho,ha,h0,hw,hm,hf,hg⟩ := hh
  have hp : Complex.exp (P 0) = Z 0 := by
    rw [Complex.exp_add,he] at h0
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h0
  have hn : Z 0 ≠ 0 := hp ▸ Complex.exp_ne_zero _
  have eq : ReinasRecorte.desfase Z (fun z => A z - v z) =ᶠ[𝓝 0] ReinasRecorte.desfase Y A := by
    filter_upwards [logCambia hz hn hv he] with z h
    unfold ReinasRecorte.desfase
    rw [h]
    ring
  have ep : relativo P (fun z => A z - v z) = relativo (fun z => P z + v z) A := by
    ext1 z
    unfold relativo
    ring
  refine ⟨s,(fun z => A z - v z),W,M,hb,hs,ho,ha.sub hv,hp,hw,hm,?_,?_⟩
  · intro a h
    have h' : coefGermen (ReinasRecorte.desfase Z (fun z => A z - v z)) a =
        coefGermen (ReinasRecorte.desfase Y A) a := jetCongr eq (a+1)
    rw [h']
    exact hf a h
  · intro a h
    rw [ep]
    exact hg a h

end
end ReinasCorrespondencia
