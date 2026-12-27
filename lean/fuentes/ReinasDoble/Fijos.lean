import ReinasMetas.Doble

namespace ReinasDoble.Fijos
open Filter Topology ReinasTasas ReinasPaso ReinasTramo ReinasPuente
open ReinasFila ReinasFila.Fisico ReinasConjunto ReinasExistencia
noncomputable section
set_option maxHeartbeats 1500000

/-- No hay uniformidad en p y no se pide una tasa de convergencia. -/
def Estable (u : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → Tendsto (fun k : ℕ => u (p*k) - u k) atTop (𝓝 0)

theorem porFijo {p : ℕ} (hp : 0 < p) : Tendsto (fun k : ℕ => p*k) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact hk.trans (Nat.le_mul_of_pos_left k hp)

theorem deLimite {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) : Estable u := by
  intro p hp
  have v := (h.comp (porFijo hp)).sub h
  rw [sub_self] at v
  exact v

theorem transfiere {u v : ℕ → ℝ} (h : Estable v)
    (ht : Tendsto (fun k => u k - v k) atTop (𝓝 0)) : Estable u := by
  intro p hp
  have t := (deLimite ht p hp).add (h p hp)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with k
  ring

/-- Se congela un par n,m antes de aplicar el control de duplicación al argumento k.
El umbral de la duplicación sólo interviene en n,m. -/
theorem compara {f : ℕ → ℝ} {N : ℕ} {ε : ℝ}
    (h : Estable (fun k : ℕ => f k / k)) (he : 0 ≤ ε)
    (hd : ∀ i ≥ N, |2*f i - f (2*i)| ≤ ε)
    {n m : ℕ} (hn : N ≤ n) (hp : 0 < n) (hm : n ≤ m) :
    (n:ℝ)*|f m/m - f n/n| ≤ 2*ε := by
  have hq := hp.trans_le hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hq
  let g := fun k : ℕ => (n:ℝ)*f (m*k) - (m:ℝ)*f (n*k)
  have hlim : Tendsto (fun k : ℕ => g k / k) atTop (𝓝 0) := by
    have t := ((h m hq).sub (h n hp)).const_mul ((n:ℝ)*m)
    rw [sub_zero,mul_zero] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (k:ℝ) ≠ 0 := by positivity
    unfold g
    push_cast
    field_simp <;> ring
  have hg (k : ℕ) (hk : k ≥ 1) :
      |2*g k - g (2*k)| ≤ (n:ℝ)*ε + (m:ℝ)*ε := by
    have t₁ := hd (m*k) ((hn.trans hm).trans (Nat.le_mul_of_pos_right m hk))
    have t₂ := hd (n*k) (hn.trans (Nat.le_mul_of_pos_right n hk))
    rw [show 2*g k - g (2*k) = (n:ℝ)*(2*f (m*k) - f (2*(m*k))) -
      m*(2*f (n*k) - f (2*(n*k))) by
        unfold g
        rw [Nat.mul_left_comm m 2 k,Nat.mul_left_comm n 2 k]
        ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hn',abs_of_pos hm']
    exact add_le_add (mul_le_mul_of_nonneg_left t₁ hn'.le) (mul_le_mul_of_nonneg_left t₂ hm'.le)
  have hh := ReinasMetas.Doble.sinPerdida (by positivity) hlim hg (le_refl 1) (by decide)
  simp only [g,mul_one] at hh
  have eq : (n:ℝ)*(f m/m - f n/n) = (n*f m - m*f n)/m := by
    field_simp
    ring
  have v := congrArg (fun t : ℝ => |t|) eq
  simp only [abs_mul,abs_div,abs_of_pos hn',abs_of_pos hm'] at v
  rw [v,div_le_iff₀ hm']
  linarith only [hh,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (n:ℝ) ≤ m) he]

/-- De la comparación para factores fijos al límite afín.
Una sola diferencia doble controla ahora la cola de todos los factores. -/
theorem afina {F : ℕ → ℝ} {b : ℝ} (h : Estable (fun k : ℕ => F k / k))
    (d : Tendsto (fun n : ℕ => 2*F n - F (2*n)) atTop (𝓝 b)) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => F n - n*a) atTop (𝓝 b) := by
  let f := fun n => F n - b
  have hf : Estable (fun k : ℕ => f k / k) := by
    apply transfiere h
    have t : Tendsto (fun k : ℕ => -b/(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply t.congr'
    filter_upwards with k
    unfold f
    ring
  have ht : ∃ a : ℝ, Plano (fun k : ℕ => f k / k) a := by
    apply bandaPlanoIff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp d (ε/2) (half_pos he))
    have hd (n : ℕ) (hn : N ≤ n) : |2*f n - f (2*n)| ≤ ε/2 := by
      have v := hN n hn
      rw [Real.dist_eq] at v
      rw [show 2*f n - f (2*n) = 2*F n - F (2*n) - b by unfold f; ring]
      exact v.le
    refine ⟨N+1,by omega,?_⟩
    intro n hn m hm _
    exact (compara hf (half_pos he).le hd (show N ≤ n by omega) (by omega) hm).trans_eq (by ring)
  obtain ⟨a,ha⟩ := ht
  have t := (limitePlano ha).add_const b
  rw [zero_add] at t
  refine ⟨a,t.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  change (n:ℝ)*((F n-b)/n-a) + b = F n - n*a
  field_simp
  ring

end
end ReinasDoble.Fijos
