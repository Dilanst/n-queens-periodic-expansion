import ReinasMomentos.ClasesMeta

namespace ReinasMomentos
open ReinasAnaliticas ReinasExistencia ReinasEstabilidad Filter
noncomputable section
set_option maxHeartbeats 1000000

theorem repiteSeis {e : ℕ → ℝ} (hp : Periodo e 6) (r m : ℕ) : e (6*m+r) = e r := by
  rw [Nat.add_comm, Nat.mul_comm 6, repeticionMalla hp]

theorem reduceSeis {e : ℕ → ℝ} (hp : Periodo e 6) (n : ℕ) : e n = e (n%6) := by
  have h := repiteSeis hp (n%6) (n/6)
  rw [Nat.add_comm, Nat.mod_add_div] at h
  exact h

theorem periodoSeis (K B b : ℝ) : Periodo (c3 K B b) 6 := by
  intro n
  unfold c3 signo tercio
  rw [show (n+6)%2 = n%2 by omega, show (n+6)%3 = n%3 by omega]

theorem lecturaSeis : LeyLecturaSeis := by
  constructor
  · intro K B b
    refine ⟨⟨periodoSeis K B b, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      norm_num [mediaSeis, alternaSeis, terciosSeis, c3, signo, tercio] <;> ring
  · rintro e ⟨hp,h₁,h₂,h₃⟩
    have ht : terciosSeis e = e 0 - e 2 := by
      unfold terciosSeis
      linarith only [h₁,h₂,h₃]
    refine ⟨?_,ht⟩
    funext n
    rw [reduceSeis hp n, reduceSeis (periodoSeis _ _ _) n, ht]
    generalize h : n%6 = r
    have hr : r < 6 := by omega
    interval_cases r <;> norm_num [mediaSeis, alternaSeis, c3, signo, tercio] <;>
      linarith only [h₁,h₂,h₃]

theorem diferenciaPorTres (K B b : ℝ) (n : ℕ) :
    c3 K B b (n+3) - c3 K B b n = -2*B*signo n := by
  unfold c3 signo tercio
  rw [show (n+3)%3 = n%3 by omega]
  by_cases hn : n%2 = 0
  · rw [if_neg (show ¬ (n+3)%2 = 0 by omega), if_pos hn]
    ring
  · rw [if_pos (show (n+3)%2 = 0 by omega), if_neg hn]
    ring

theorem periodoPorFactores (K B b : ℝ) (hb : b ≠ 0) (q : ℕ) :
    Periodo (c3 K B b) q ↔ 3 ∣ q ∧ (B = 0 ∨ 2 ∣ q) := by
  constructor
  · intro hq
    have hg := diferenciaPorTres K B b q
    have hzero : c3 K B b q = c3 K B b 0 := by simpa using hq 0
    rw [Nat.add_comm q, hq 3, hzero, diferenciaPorTres K B b 0] at hg
    have he : B = 0 ∨ 2 ∣ q := by
      by_cases hp : q%2 = 0
      · exact Or.inr (Nat.dvd_of_mod_eq_zero hp)
      · left
        norm_num [signo, hp] at hg
        linarith only [hg]
    refine ⟨?_,he⟩
    by_contra ht
    have ht' : ¬ q%3 = 0 := by omega
    apply hb
    rcases he with h | h
    · norm_num [c3, tercio, ht', h] at hzero
      linarith only [hzero]
    · norm_num [c3, tercio, signo, ht', show q%2 = 0 by omega] at hzero
      linarith only [hzero]
  · rintro ⟨ht,he⟩ n
    unfold c3 signo tercio
    rw [show (n+q)%3 = n%3 by omega]
    rcases he with h | h
    · simp [h]
    · rw [show (n+q)%2 = n%2 by omega]

theorem periodoExacto : LeyPeriodoExacto := by
  intro K B b hb
  have h := periodoPorFactores K B b hb
  refine ⟨h, ?_, ?_⟩
  · intro hz
    refine ⟨by decide,(h 3).2 ⟨dvd_refl _,Or.inl hz⟩,?_⟩
    exact fun q hq => ((h q).1 hq).1
  · intro hn
    refine ⟨by decide,periodoSeis K B b,?_⟩
    intro q hq
    obtain ⟨ht,he⟩ := (h q).1 hq
    have hd := he.resolve_left hn
    omega

theorem limiteEscaladoPorClase {z C : ℝ} {N : ℕ} {g : ℕ → ℕ} {f : ℕ → ℝ}
    (hg : ∀ m, m ≤ g m)
    (hc : ∀ m, N ≤ g m → 0 < g m → |f m-z| ≤ C/(g m:ℝ)) :
    Tendsto f atTop (nhds z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop M] with m hm hm'
  have hr : M < g m := lt_of_lt_of_le hm' (hg m)
  have hr' : (M:ℝ) < (g m:ℝ) := by exact_mod_cast hr
  have hn : 0 < g m := (Nat.zero_le M).trans_lt hr
  have hn' : (0:ℝ) < (g m:ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (hc m (hm.trans (hg m)) hn)
  rw [div_lt_iff₀ hn', mul_comm]
  exact (div_lt_iff₀ hε).mp (lt_trans hM hr')

theorem recobraTres : LeyRecobraTres := by
  intro R a x y K B b ha hx hy h₃
  obtain ⟨C,N,hC,hu⟩ := recuperacion R a ha 3 (by decide)
  have hc (n : ℕ) (hN : N ≤ n) (hn : 0 < n) :
      |residualTres R x y n - c3 K B b n| ≤ C / (n:ℝ) := by
    have h := hu n hN hn
    have hp : parcial a (3-1) n = x / n + y / (n:ℝ)^2 := by
      change parcial a 2 n = _
      simp [parcial, Finset.sum_range_succ, hx, hy]
    rw [hp,h₃] at h
    exact h
  constructor
  · refine ⟨C,N,hC,?_⟩
    intro n hN hn
    rw [← reduceSeis (periodoSeis K B b) n]
    exact hc n hN hn
  · intro r
    refine limiteEscaladoPorClase (g:=fun m => 6*m+r) (N:=N) (C:=C)
      (fun m => show m ≤ 6*m + r by omega) ?_
    intro m hm hm'
    have hlim := hc (6*m+r) hm hm'
    rw [repiteSeis (periodoSeis K B b) r m] at hlim
    exact hlim

theorem puenteTercero : LeyPuenteTercero := by
  intro R u a e x y d₂ τ₄ JR JD ht h₁ h₂ h₃ ha he hp hR hD hd K B b
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨⟨c,hc,_⟩,A,_,_,hA⟩ := ht
  obtain ⟨heq,hb'⟩ := lecturaSeis.2 e hp
  have hform (f : ℕ → ℤ → ℝ) (hf : SerieZ R f) :
      (fun n : ℕ => f 3 n) = c3 K B b := by
    have ht' := (((hA f hf).2 x y h₁ h₂).2.2 τ₄ h₃ a ha)
    funext n
    change f 3 n = _
    rw [ht', he n]
    have hf' := congrFun heq n
    rw [hb',hd] at hf'
    rw [hf']
    unfold c3 K B b
    ring
  have hxy := ((hA c hc).2 x y h₁ h₂).1
  exact ⟨hb,hform,recobraTres R (fun j n => c j n) x y K B b hc.2.2
    (fun n => (hxy n).1) (fun n => (hxy n).2) (hform c hc),
    (periodoExacto K B b hb.ne').2⟩

end
end ReinasMomentos
