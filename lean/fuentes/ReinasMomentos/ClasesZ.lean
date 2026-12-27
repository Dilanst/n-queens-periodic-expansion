import ReinasMomentos.ClasesZMeta

namespace ReinasMomentos
open ReinasAnaliticas ReinasExistencia ReinasEstabilidad Filter
noncomputable section

theorem restringirPeriodo {f : ℤ → ℝ} {q : ℕ} (h : PeriodoZ f q) :
    Periodo (fun n : ℕ => f n) q := by
  intro n
  change f ((n+q:ℕ):ℤ) = f n
  rw [Nat.cast_add, h]

theorem clasesEnteras : LeyClasesEnteras := by
  intro R c K B b hs hb hnat
  obtain ⟨p,hp,hper⟩ := hs.2.1 3 (by decide)
  constructor
  · apply identidadZ _ _ p 6 hp (by decide) hper
    · intro z
      unfold c3Z
      rw [show (z + (6:ℕ))%2 = z%2 by omega, show (z + (6:ℕ))%3 = z%3 by omega]
    · intro n
      have h : c 3 n = c3 K B b n := congrFun hnat n
      rw [h]
      unfold c3 signo tercio c3Z
      split_ifs <;> first | rfl | omega
  · intro q
    rw [← periodoPorFactores K B b hb q, ← hnat]
    exact ⟨restringirPeriodo,traslacionZ hp hper⟩

theorem representanteEntero {f : ℤ → ℝ} {p : ℕ} (hp : 0 < p) (hf : PeriodoZ f p) (z : ℤ) :
    f (z%p).toNat = f z := by
  have h : (fun w : ℤ => f (w%p).toNat) = f := by
    refine identidadZ _ _ p p hp hp ?_ hf ?_
    · intro w
      simp only [Int.add_emod_right]
    · intro n
      simp only [← Int.natCast_emod, Int.toNat_natCast]
      have hx : f (((n%p+n/p*p:ℕ)):ℤ) = f (n%p:ℕ) :=
        repeticionMalla (restringirPeriodo hf) (n/p) (n%p)
      rw [Nat.mul_comm (n/p), Nat.mod_add_div] at hx
      exact hx.symm
  exact congrFun h z

theorem recuperacionEntera : LeyRecuperacionEntera := by
  intro R c hs k hk p hp hper z
  obtain ⟨C,N,_,hC⟩ := recuperacion R _ hs.2.2 k hk
  let r := (z%p).toNat
  refine limiteEscaladoPorClase (g:=fun m => r + m*p) (C:=C) (N:=N)
    (fun m => (Nat.le_mul_of_pos_right m hp).trans (Nat.le_add_left _ _)) ?_
  intro m hN hn
  have h := hC (r + m*p) hN hn
  have he : c k (r + m*p : ℕ) = c k z :=
    (repeticionMalla (restringirPeriodo hper) m r).trans (representanteEntero hp hper z)
  rw [he] at h
  exact h

end
end ReinasMomentos
