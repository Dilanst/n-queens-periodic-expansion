import ReinasExistencia.EnunciadosEnteros
import ReinasExistencia.Ruta

namespace ReinasExistencia
open ReinasAnaliticas

theorem extensionZ : LeyExtensionZ := by
  rintro f ⟨p,hp,hf⟩
  refine ⟨fun z => f (z % p).toNat, ⟨p,hp,?_⟩, ?_⟩
  · intro z
    simp only [Int.add_emod_right]
  · intro n
    simp only [← Int.natCast_emod, Int.toNat_natCast]
    exact (repeticionMalla hf (n/p) (n%p)).symm.trans
      (by rw [Nat.mul_comm (n/p), Nat.mod_add_div])

theorem identidadZ : LeyIdentidadZ := by
  intro f g p q hp hq hf hg he
  funext z
  have rep (h : ℤ → ℝ) (m : ℕ) (hh : PeriodoZ h m) (k : ℕ) :
      h (z + ((k*m : ℕ) : ℤ)) = h z := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hh, ih]
  let t := (-z).toNat
  have hpos : 0 ≤ z + (((t*q)*p : ℕ) : ℤ) := by
    have hle : t ≤ t*q*p :=
      (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hp)
    unfold t at *
    omega
  have hid := he (z + (((t*q)*p : ℕ) : ℤ)).toNat
  rw [Int.toNat_of_nonneg hpos, rep f p hf (t*q), Nat.mul_right_comm t q p,
      rep g q hg (t*p)] at hid
  exact hid

theorem serieZ : LeySerieZ := by
  intro R a ha
  have disponible (j : ℕ) : ∃ f : ℤ → ℝ,
      (j = 0 → f = fun _ => 0) ∧
      (1 ≤ j → (∃ p, 0 < p ∧ PeriodoZ f p) ∧ ∀ n : ℕ, f n = a j n) := by
    by_cases h : 1 ≤ j
    · obtain ⟨f,hf⟩ := extensionZ (a j) (ha.1 j h)
      exact ⟨f,fun hz => by omega,fun _ => hf⟩
    · exact ⟨fun _ => 0, fun _ => rfl, fun hj => (h hj).elim⟩
  choose c hc using disponible
  have per (j : ℕ) (hj : 1 ≤ j) : ∃ p, 0 < p ∧ PeriodoZ (c j) p :=
    ((hc j).2 hj).1
  have dev : Desarrollo R (fun j n => c j n) := by
    refine ⟨?_,?_⟩
    · intro j hj
      dsimp only
      rw [show (fun n : ℕ => c j n) = a j from funext ((hc j).2 hj).2]
      exact ha.1 j hj
    · intro k hk
      have eq : parcial (fun j n => c j n) k = parcial a k := by
        funext n
        unfold parcial
        exact Finset.sum_congr rfl (fun i _ => by
          simp only [((hc (i+1)).2 (Nat.succ_pos i)).2 n])
      rw [eq]
      exact ha.2 k hk
  refine ⟨c, ⟨(hc 0).1 rfl, per, dev⟩, ?_⟩
  rintro d ⟨hd0,hd,hd'⟩
  funext j
  by_cases hj : j = 0
  · subst j
    exact hd0.trans ((hc 0).1 rfl).symm
  have h : 1 ≤ j := by omega
  obtain ⟨p,hp,fp⟩ := hd j h
  obtain ⟨q,hq,fq⟩ := per j h
  apply identidadZ _ _ p q hp hq fp fq
  exact congrFun (unicidad R _ _ hd' dev j h)

theorem periodica : LeyPeriodica := by
  intro M ℓ u hr ht he
  obtain ⟨hq,A,_,dev,_⟩ := ordenFijo M ℓ u hr ht he
  exact ⟨hq, serieZ _ (Diagonal A) dev⟩

end ReinasExistencia
