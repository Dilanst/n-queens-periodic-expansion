import ReinasMomentos.ClasesDosMeta

namespace ReinasMomentos
open ReinasAnaliticas ReinasExistencia ReinasEstabilidad ReinasOperador Filter
noncomputable section
set_option maxHeartbeats 900000

theorem dosFilasParcial (u : ℕ → ℕ → ℝ) (n : ℕ) :
    parcial u 2 n = u 1 n / n + u 2 n / (n:ℝ)^2 := by
  simp [parcial,Finset.sum_range_succ]

theorem tasaDePlano {u : ℕ → ℝ} {x : ℝ} (h : Plano u x) :
    ErrorO 1 (fun n => u n - x) := by
  obtain ⟨N,hN⟩ := h 1 (by norm_num)
  refine ⟨1,N,by norm_num,?_⟩
  intro n hn hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have he := hN n hn hp
  rw [abs_mul,abs_of_pos hn',mul_comm] at he
  rw [pow_one,le_div_iff₀ hn']
  exact he

theorem limiteDePlano {u : ℕ → ℝ} {x : ℝ} (h : Plano u x) :
    Tendsto u atTop (nhds x) := by
  obtain ⟨C,N,_,hN⟩ := tasaDePlano h
  simp only [pow_one] at hN
  exact limiteEscaladoPorClase (g:=fun m => m) (C:=C) (N:=N) (fun _ => le_rfl) hN

theorem limiteDos : LeyLimiteDos := by
  intro R u x y ht hx hy
  obtain ⟨C,N,_,hN⟩ := ht
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)^2 * (R n - parcial u 2 n)) atTop (nhds 0) := by
    refine limiteEscaladoPorClase (g:=fun m => m) (N:=N) (C:=C) (fun _ => le_rfl) ?_
    intro n hn hp
    have hn' : (0:ℝ) < n := by exact_mod_cast hp
    rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^2)]
    apply (mul_le_mul_of_nonneg_left (hN n hn hp) (sq_nonneg (n:ℝ))).trans
    exact le_of_eq (by field_simp; ring)
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) * (u 1 n - x)) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := hx (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with n hn hp
    rw [Real.dist_eq,sub_zero]
    exact (hM n hn hp).trans_lt (half_lt_self hε)
  have ht' := (h0.add h1).add hy
  rw [add_zero,zero_add] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  change (n:ℝ)^2 * (R n - parcial u 2 n) + n * (u 1 n-x) + u 2 n =
    (n:ℝ)^2 * (R n - x/n)
  rw [dosFilasParcial]
  field_simp
  ring

theorem equivaleDos : LeyEquivaleDos := by
  intro R u x y ht h2
  have h := sumarError ht (desplazar h2 2)
  constructor
  · intro hr
    have hneg : ErrorO 3 (fun n =>
        -(R n - parcial u 2 n + (u 2 n - y)/(n:ℝ)^2)) := by
      obtain ⟨C,N,hC,hN⟩ := h
      refine ⟨C,N,hC,fun n hn hp => ?_⟩
      rw [abs_neg]
      exact hN n hn hp
    obtain ⟨C,N,hC,hN⟩ := sumarError hr hneg
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    have hn' : (0:ℝ) < n := by exact_mod_cast hp
    have he := hN n hn hp
    dsimp only at he ⊢
    rw [dosFilasParcial, show
      R n - (x / n + y / (n:ℝ)^2) +
      -(R n - (u 1 n / n + u 2 n / (n:ℝ)^2) + (u 2 n - y)/(n:ℝ)^2) =
      (u 1 n - x) / n by ring, abs_div,abs_of_pos hn', div_le_iff₀ hn'] at he
    exact he.trans_eq (by field_simp; ring)
  · intro h1
    have hs := sumarError h (desplazar h1 1)
    convert hs using 1
    funext n
    rw [dosFilasParcial]
    ring

theorem dosPorPartes : LeyDosPorPartes := by
  intro R a B d₀ d₁ τ₂ τ₃ ht ha hb hc hd
  have h1 := juntaPlana (a:=a) (B:=B) (j:=1) ha hb
  have h2 := juntaPlana (a:=a) (B:=B) (j:=2) hc hd
  refine ⟨limiteDos ht h1 (limiteDePlano h2),?_⟩
  intro c he
  exact (equivaleDos ht (tasaDePlano h2)).2 (inicio he h1).2.2

end
end ReinasMomentos
