import ReinasPaso.FilasMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem restoExponencial : LeyRestoExponencial := by
  intro A b c hc
  obtain ⟨L,N,hL,hN⟩ := colaPotencia 4 b c hc
  refine ⟨|A| * L,N,by positivity,?_⟩
  intro n hn hp
  have ht : 0 ≤ (n:ℝ)^b * Real.exp (-c*(n:ℝ)) := by positivity
  rw [abs_mul,abs_of_nonneg ht,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hN n hn hp) (abs_nonneg A)

theorem cortasPrevias : LeyCortasPrevias := by
  intro D h
  obtain ⟨lam,cara,fuera,σ,hl,hc,hf,h⟩ := h
  refine ⟨lam,cara,fuera,σ 2,hl,hc,hf,?_⟩
  intro J hJ
  obtain ⟨C,A,c,d,E,L,N,hC,hA,pc,pd,hE,hL,hN⟩ := h 2 J (by decide) hJ
  refine ⟨fun _ => 0,C,A,c,d,E,L,N,⟨0,0,le_rfl,by intros; simp⟩,hC,hA,pc,pd,hE,hL,?_⟩
  intro n hn hp
  obtain ⟨hmedia,rutas⟩ := hN n hn hp
  refine ⟨hmedia,?_⟩
  intro i hi hw
  obtain ⟨ht,ht',filas,buenos,malos⟩ := rutas i hi hw
  refine ⟨ht,ht',?_,buenos,malos⟩
  intro t ht j hj
  obtain ⟨m,a,s,e,ha,hl',hs,hm,he,heq⟩ := filas t ht j hj
  exact ⟨m,a,s,e,ha,hl',hs,hm,he,by simp [heq]⟩

/-- El umbral depende del radio común, de la tasa exterior y del resto
uniforme. Se fija antes de elegir cualquier fila o su número de grados. -/
theorem recorteCuatro : LeyRecorteCuatro := by
  intro J lam cara fuera σ L η hJ hL hη
  obtain ⟨B,N,hB,hN⟩ := hη
  obtain ⟨R,hR,radio⟩ := radioFila J L hL
  have hR0 := zero_le_one.trans hR
  have h4 : (4:ℝ) ≤ fuera * ((J:ℝ)+1) := by
    have h := hJ.2.2.2.2
    norm_num at h
    exact h
  have hf : 0 < fuera := by
    by_contra! h
    linarith only [h4,mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ (J:ℝ)+1)]
  obtain ⟨M,hM⟩ := exists_nat_gt ((R^2)^fuera⁻¹)
  obtain ⟨P,hP⟩ := exists_nat_gt (2*(B+R))
  refine ⟨2*(B+R),N+M+P,by positivity,?_⟩
  intro n hn hp x hx
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have h0 : 0 < (n:ℝ) := zero_lt_one.trans_le h1
  have hesc : R^2 ≤ (n:ℝ)^fuera := by
    have hm : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    have hw := Real.rpow_le_rpow (by positivity) (hM.le.trans hm) hf.le
    rwa [← Real.rpow_mul (sq_nonneg _),inv_mul_cancel₀ hf.ne',Real.rpow_one] at hw
  obtain ⟨m,a,s,e,ha,hl,hs,hm,he,hr⟩ := hx
  have hrs := hesc.trans hs
  obtain ⟨hu,hv,_,hk⟩ := radio ha hl hrs hm
  have hpow : (n:ℝ)^4 ≤ s^(J+1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs (J+1))
    rw [← Real.rpow_natCast _ 4,← Real.rpow_natCast _ (J+1),← Real.rpow_mul h0.le]
    apply Real.rpow_le_rpow_of_exponent_le h1
    simpa using h4
  have herr : |∑ l ∈ range m, e l| ≤ R/(n:ℝ)^4 := by
    have hcost : 0 ≤ costeIns a J := by unfold costeIns; positivity
    calc
      _ ≤ ∑ l ∈ range m, |e l| := abs_sum_le_sum_abs _ _
      _ ≤ costeIns a J / s^(J+1) := insercionLocal ha ((one_le_pow₀ hR).trans hrs) hu hv he
      _ ≤ costeIns a J / (n:ℝ)^4 := div_le_div_of_nonneg_left hcost (by positivity) hpow
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hk,hR0]) (by positivity)
  let δ := (B+R)/(n:ℝ)^4
  have hd : |x-1| ≤ δ := by
    calc
      _ = |(x-1-∑ l ∈ range m, e l) + ∑ l ∈ range m, e l| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hr.trans (hN n (by omega) hp)) herr)
      _ = δ := (add_div _ _ _).symm
  have hd0 := (abs_nonneg _).trans hd
  have hsmall : δ ≤ 1/2 := by
    have hpn : (P:ℝ) ≤ n := by exact_mod_cast (show P ≤ n by omega)
    rw [show δ = (B+R)/(n:ℝ)^4 by rfl,div_le_iff₀ (pow_pos h0 4)]
    linarith only [hP,hpn,le_self_pow₀ h1 (by decide : 4 ≠ 0)]
  have hmid : 1/2 ≤ x := by linarith only [(abs_le.mp hd).1,hsmall]
  have hpos : 0 < x := by linarith only [hmid]
  refine ⟨hpos,?_⟩
  rw [mul_div_assoc]
  change |Real.log x| ≤ 2*δ
  refine abs_le.mpr ⟨?_,?_⟩
  · have hi : x⁻¹ ≤ 2*δ+1 := by
      rw [inv_eq_one_div,div_le_iff₀ hpos]
      linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hmid hd0]
    linarith only [hi,Real.one_sub_inv_le_log_of_pos hpos]
  · linarith only [(abs_le.mp hd).2,hd0,Real.log_le_sub_one_of_pos hpos]

theorem viaDeCortas : LeyViaDeCortas := by
  intro D J lam cara fuera σ hJ h
  obtain ⟨η,C,A,c,d,E,L,N,hη,hC,hA,hc,hd,hE,hL,hN⟩ := h
  obtain ⟨B,M,hB,hM⟩ := recorteCuatro hJ hL hη
  obtain ⟨F,P,_,hP⟩ := cotaCosteLlegada hJ hd
  refine ⟨max B (C*F),A,c,fun n => E * (1 + (n:ℝ)^(2/3:ℝ)),N+M+P,
    hB.trans (le_max_left _ _),hA,hc,dosTercios E hE,?_⟩
  intro n hn hp
  obtain ⟨hmedia,rutas⟩ := hN n (by omega) hp
  refine ⟨hmedia,?_⟩
  intro i hi hw
  obtain ⟨ht,ht',filas,buenos,malos⟩ := rutas i hi hw
  refine ⟨ht,ht',?_,?_,malos⟩
  · intro t ht j hj
    obtain ⟨pos,err⟩ := hM n (by omega) hp _ (filas t ht j hj)
    exact ⟨pos,err.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · intro j hj hj'
    obtain ⟨I,z,card,eq,pos,err⟩ := buenos j hj hj'
    refine ⟨I,z,card,eq,pos,err.trans ?_⟩
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hP n (by omega) hp) hC

end
end ReinasPaso
