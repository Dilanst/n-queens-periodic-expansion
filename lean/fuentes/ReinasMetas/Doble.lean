import ReinasMetas.Empalme

namespace ReinasMetas.Doble
open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- No hay pérdida de constante al reconstruir el término independiente.
    Cada violación estricta se duplicaría a todos los niveles siguientes. -/
theorem sinPerdida {g : ℕ → ℝ} {ε : ℝ} {N : ℕ}
    (he : 0 ≤ ε) (h : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0))
    (hd : ∀ n ≥ N, |2*g n - g (2*n)| ≤ ε) {n : ℕ} (hn : N ≤ n) (hp : 0 < n) :
    |g n| ≤ ε := by
  by_contra! bad
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  let δ := (|g n| - ε)/(n:ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr bad) hn'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h δ hδ)
  have amp (k : ℕ) : ∃ m : ℕ, n ≤ m ∧ k ≤ m ∧ δ*m + ε ≤ |g m| := by
    induction k with
    | zero =>
      refine ⟨n,le_rfl,Nat.zero_le _,?_⟩
      unfold δ
      rw [div_mul_cancel₀ _ hn'.ne',sub_add_cancel]
    | succ k ih =>
      obtain ⟨m,hm,hk,hg⟩ := ih
      refine ⟨2*m,by omega,by omega,?_⟩
      have h0 := hd m (hn.trans hm)
      have h1 := abs_add_le (2*g m - g (2*m)) (g (2*m))
      rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
      push_cast
      linarith only [h0,h1,hg]
  obtain ⟨m,hm,hk,hg⟩ := amp M
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hp.trans_le hm
  have ht := hM m hk
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hm',div_lt_iff₀ hm'] at ht
  linarith only [ht,hg,he]

/-- Un límite de primer orden sin tasa permite emplear sólo n y 2n.
    La resta de dos copias incluye todos los términos de la segunda fila. -/
theorem duplicacionIff {F : ℕ → ℝ} {a : ℝ} (b : ℝ)
    (ha : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => F n - n*a) atTop (𝓝 b) ↔
    Tendsto (fun n : ℕ => 2 * F n - F (2*n)) atTop (𝓝 b) := by
  have dbl : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  constructor
  · intro h
    have t := (h.const_mul 2).sub (h.comp dbl)
    rw [show 2*b-b=b by ring] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · intro h
    let g := fun n : ℕ => F n - n*a - b
    have hg : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0) := by
      have tb : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have t := (ha.sub_const a).sub tb
      rw [sub_self,sub_zero] at t
      apply t.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n:ℝ) ≠ 0 := by positivity
      unfold g
      field_simp
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h (ε/2) (half_pos he))
    have hh (n : ℕ) (hn : N ≤ n) : |2*g n - g (2*n)| ≤ ε/2 := by
      have ht := hN n hn
      rw [Real.dist_eq] at ht
      rw [show 2*g n - g (2*n) = 2*F n - F (2*n) - b by unfold g; push_cast; ring]
      exact ht.le
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hp
    rw [Real.dist_eq]
    exact (sinPerdida (half_pos he).le hg hh hn hp).trans_lt (half_lt_self he)

theorem malla (a b : ℝ)
    (ha : Tendsto (fun n : ℕ => Malla.juntaExterior 0 n / n) atTop (𝓝 a)) :
    Tendsto (Malla.juntaExterior a) atTop (𝓝 b) ↔
    Tendsto (fun n : ℕ => 2 * Malla.juntaExterior 0 n - Malla.juntaExterior 0 (2*n))
      atTop (𝓝 b) := by
  rw [← duplicacionIff b ha]
  rw [show (fun n : ℕ => Malla.juntaExterior 0 n - n*a) = Malla.juntaExterior a by
    funext n; unfold Malla.juntaExterior; ring]

end
end ReinasMetas.Doble

