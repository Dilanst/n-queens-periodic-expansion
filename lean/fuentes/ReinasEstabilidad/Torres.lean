import ReinasEstabilidad.TorresMeta

namespace ReinasEstabilidad
open Finset ReinasAnaliticas ReinasExistencia ReinasGanancia ReinasEnergia ReinasOperador
noncomputable section

/-- Se fija k antes de tomar el máximo de los umbrales de las k torres. -/
theorem torresPorCorte {T t} (ht : TorresHomogeneas T t) (k : ℕ) :
    ∃ m : ℕ, ∀ n ≥ m, 0 < n → ∀ i < k, T (i+1) n = t (i+1) / (n:ℝ)^(i+1) := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨r,hr⟩ := ht (k+1) (Nat.succ_pos k)
    refine ⟨max m r,?_⟩
    intro n hn hp i hi
    obtain ⟨hnm,hnr⟩ := max_le_iff.mp hn
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · exact hr n hnr hp
    · exact hm n hnm hp i h

theorem restoTorresIff {T t} (ht : TorresHomogeneas T t) :
    RestoTorres T ↔ ∀ k : ℕ, 1 ≤ k → ErrorO (k+1) (residuoStirling principalExacto t k) := by
  have eq (k : ℕ) : ∃ m : ℕ, ∀ n ≥ m, 0 < n →
      (n:ℝ) + Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - principalExacto n -
        (∑ i ∈ range k, T (i+1) n) = residuoStirling principalExacto t k n := by
    obtain ⟨m,hm⟩ := torresPorCorte ht k
    refine ⟨m,?_⟩
    intro n hn hp
    unfold residuoStirling parcial
    exact congrArg (_ - ·) (sum_congr rfl (fun i hi => hm n hn hp i (mem_range.mp hi)))
  constructor
  · intro h k hk
    obtain ⟨m,hm⟩ := eq k
    obtain ⟨C,N,hC,hN⟩ := h k hk
    refine ⟨C,max m N,hC,?_⟩
    intro n hn hp
    obtain ⟨hnm,hnN⟩ := max_le_iff.mp hn
    rw [← hm n hnm hp]
    exact hN n hnN hp
  · intro h k hk
    obtain ⟨m,hm⟩ := eq k
    obtain ⟨C,N,hC,hN⟩ := h k hk
    refine ⟨C,max m N,hC,?_⟩
    intro n hn hp
    obtain ⟨hnm,hnN⟩ := max_le_iff.mp hn
    dsimp only
    rw [hm n hnm hp]
    exact hN n hnN hp

theorem torresStirling : LeyTorresStirling := by
  intro T t ht
  let R := fun n : ℕ => (n:ℝ) + Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - principalExacto n
  have dev (a : ℕ → ℝ)
      (ha : ∀ k : ℕ, 1 ≤ k → ErrorO (k+1) (residuoStirling principalExacto a k)) :
      Desarrollo R (fun j _ => a j) :=
    ⟨fun _ _ => ⟨1,one_pos,fun _ => rfl⟩,ha⟩
  constructor
  · intro h j hj
    have eq := ReinasAnaliticas.unicidad R _ _ (dev t ((restoTorresIff ht).mp h))
      (dev coefStirling stirlingPi) j hj
    exact congrFun eq 0
  · intro h
    have hc : TorresHomogeneas T coefStirling := by
      intro j hj
      rw [← h j hj]
      exact ht j hj
    exact (restoTorresIff hc).mpr stirlingPi

theorem normalizacionRaiz : LeyNormalizacionRaiz := by
  intro D P det B T t hd ht hr k hk
  have hcoef := (torresStirling ht).mp hr
  obtain ⟨m,hm⟩ := hd k hk
  obtain ⟨r,hR⟩ := torresPorCorte ht k
  refine ⟨max m r,?_⟩
  intro n hn hp
  obtain ⟨hnm,hnr⟩ := max_le_iff.mp hn
  refine ⟨hm n hnm hp,?_⟩
  intro i hi
  rw [hR n hnr hp i hi,hcoef (i+1) (Nat.succ_pos i)]

end
end ReinasEstabilidad
