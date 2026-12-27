import ReinasEnergia.StirlingPulso

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


def mayoranteStirling (j n : ℕ) := (pulsos j).B / (n:ℝ)^(j+1)

/-- La integral de una potencia inversa es la diferencia de los valores
de la potencia anterior, con la normalización j+1. -/
theorem integralPotencia {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Integral (fun t => ((j:ℝ)+1)*(((n:ℝ)+t)⁻¹)^(j+1+1))
      (1/(n:ℝ)^(j+1) - 1/((n+1:ℕ):ℝ)^(j+1)) := by
  have hz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨fun t => -1 * (((n:ℝ)+t)⁻¹)^(j+1), ?_, ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one,neg_mul,one_mul,neg_neg] using
      (pendientePotencia hz (j+1)).por producto (-1)
  · dsimp only
    rw [add_zero,Nat.cast_add,Nat.cast_one]
    simp only [one_div, inv_pow]
    ring

theorem telescopioStirling (j : ℕ) {n : ℕ} (hn : 0 < n) :
    |masaStirling j n - masaStirling j (n+1)| ≤
      mayoranteStirling j n - mayoranteStirling j (n+1) := by
  have hd := pasoPulso hn j (pulsos j) 0 _ (diferenciasPulso j hn)
  simp only [zero_div, sub_zero] at hd
  have ayuda (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |((j:ℝ)+1)*(pulsos j).U t*(((n:ℝ)+t)⁻¹)^(j+1+1)| ≤
      (pulsos j).B*(((j:ℝ)+1)*(((n:ℝ)+t)⁻¹)^(j+1+1)) := by
    have ht0 := ht.1
    rw [mul_comm ((j:ℝ)+1) _, mul_assoc, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((j:ℝ)+1)*(((n:ℝ)+t)⁻¹)^(j+1+1))]
    exact mul_le_mul_of_nonneg_right (topePrimitiva _ _ ht) (by positivity)
  have hi := integralPotencia hn j
  have lo := intOrden (intPor hi (-(pulsos j).B)) hd
    (fun t ht => by rw [neg_mul]; exact (abs_le.mp (ayuda _ ht)).1)
  have up := intOrden hd (intPor hi (pulsos j).B) (fun t ht => (abs_le.mp (ayuda _ ht)).2)
  have eq : mayoranteStirling j n - mayoranteStirling j (n+1) =
      (pulsos j).B * (1/(n:ℝ)^(j+1) - 1/((n+1:ℕ):ℝ)^(j+1)) := by
    unfold mayoranteStirling
    rw [mul_sub, mul_one_div, mul_one_div]
  rw [eq, abs_le, ← neg_mul]
  exact ⟨lo,up⟩

theorem restoDosPuntos (j : ℕ) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    |masaStirling j n - masaStirling j m| ≤ mayoranteStirling j n := by
  have h : |masaStirling j n - masaStirling j m| ≤
      mayoranteStirling j n - mayoranteStirling j m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hinc := telescopioStirling j (hn.trans_le hm)
      rw [← sub_add_sub_cancel (masaStirling j n) (masaStirling j m)
        (masaStirling j (m+1))]
      exact (abs_add_le _ _).trans ((add_le_add ih hinc).trans_eq (sub_add_sub_cancel _ _ _))
  exact h.trans (sub_le_self _ (div_nonneg (pulsos j).pos (by positivity)))

theorem potenciaCero (k : ℕ) (a : ℝ) :
    Tendsto (fun n : ℕ => a / (n:ℝ)^(k+1)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  simpa [one_div,inv_pow,div_eq_mul_inv] using (hh.pow (k+1)).const_mul a

theorem constanteStirling : ∃ a : ℝ, Tendsto restoInicial atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.2
  intro ε he
  obtain ⟨N,hp,hN⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((potenciaCero 0 (pulsos 0).B).eventually (gt_mem_nhds he))).exists
  refine ⟨N, ?_⟩
  intro n hn
  rw [dist_comm, Real.dist_eq]
  have h := (restoDosPuntos 0 hp hn).trans_lt hN
  simpa [masaStirling,parcial] using h

theorem limiteMasa {a : ℝ} (ha : Tendsto restoInicial atTop (𝓝 a)) (j : ℕ) :
    Tendsto (masaStirling j) atTop (𝓝 a) := by
  induction j with
  | zero => rw [show masaStirling 0 = restoInicial by funext n; simp [masaStirling,parcial]]; exact ha
  | succ j ih =>
    simpa only [sub_zero, funext (pasoMasa j)] using
      ih.sub (potenciaCero j (mediaPulso (pulsos j)))

theorem restoStirling {a : ℝ} (ha : Tendsto restoInicial atTop (𝓝 a))
    (j : ℕ) : ErrorO (j+1) (residuoStirling (cabezaStirling a) coefStirling j) := by
  refine ⟨(pulsos j).B, 1, (pulsos j).pos, ?_⟩
  intro n _ hn
  have lim : Tendsto (fun m => |masaStirling j n - masaStirling j m|) atTop
      (𝓝 |masaStirling j n - a|) := (tendsto_const_nhds.sub (limiteMasa ha j)).abs
  have h : |masaStirling j n - a| ≤ mayoranteStirling j n :=
    le_of_tendsto lim ((eventually_ge_atTop n).mono fun _ hm => restoDosPuntos j hn hm)
  have eq : residuoStirling (cabezaStirling a) coefStirling j n = masaStirling j n - a := by
    unfold residuoStirling cabezaStirling masaStirling restoInicial
    ring
  rw [eq]
  exact h

theorem stirlingCon : LeyStirlingCon := by
  intro a ha
  exact ⟨coefStirling, fun j _ => restoStirling ha j⟩

theorem stirling : LeyStirling := by
  obtain ⟨a,ha⟩ := constanteStirling
  exact ⟨a,coefStirling,ha,fun j _ => restoStirling ha j⟩

end
end ReinasEnergia
