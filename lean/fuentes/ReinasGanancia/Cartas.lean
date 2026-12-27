import ReinasGanancia.EnunciadosCartas
import ReinasTaylor.Fisica

namespace ReinasGanancia
open Set Finset ReinasTaylor

/-- La preimagen de un intervalo por una escala negativa invierte los extremos. -/
theorem normalizaCarta : LeyNormalizaCarta := by
  intro a b u v p f arg h m i hm ha
  obtain ⟨c, d, hcd, dentro, B, hf⟩ := h
  have intervalo : ∃ l r : ℝ, l ≤ r ∧ ∀ z : ℝ, z ∈ Icc l r ↔ m*z ∈ Icc c d := by
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · refine ⟨d/m, c/m, (div_le_iff_of_neg' hneg).mpr ?_, ?_⟩
      · rw [mul_div_cancel₀ _ hm]
        exact hcd
      · intro z
        rw [Set.mem_Icc, Set.mem_Icc, div_le_iff_of_neg' hneg, le_div_iff_of_neg' hneg, and_comm]
    · refine ⟨c/m, d/m, div_le_div_of_nonneg_right hcd hpos.le, ?_⟩
      intro z
      rw [Set.mem_Icc, Set.mem_Icc, div_le_iff₀' hpos, le_div_iff₀' hpos]
  obtain ⟨l, r, hlr, hmap⟩ := intervalo
  refine ⟨l, r, hlr, ?_, (max 1 |m|)^(p+1)*B, ?_⟩
  · intro x hx z hz
    rw [hmap, ← ha]
    exact dentro x hx z hz
  · have hh : ∀ z ∈ Icc l r, m*z+0 ∈ Icc c d := by
      intro z hz
      rw [add_zero]
      exact (hmap z).mp hz
    simpa only [add_zero] using afinSuave hf (le_max_left 1 |m|) (le_max_right 1 |m|) hh

theorem cartaCon (ht : LeyTri) : LeyCarta := by
  intro p a b l r s t u v I f g h A H T caja hf hg hh hI m i n j w k hm hn hw hA hH hT
  apply ht p caja (normalizaCarta hf m i hm hA) (normalizaCarta hg n j hn hH)
    (normalizaCarta hh w k hw hT)
  have eq : tri i j k (fun z => f (m*z)) (fun z => g (n*z)) (fun z => h (w*z)) =
      fun x y => f (A x y) * g (H x y) * h (T x y) := by
    funext x y
    unfold tri
    rw [hA, hH, hT, mul_assoc]
  rw [eq]
  exact hI

theorem cartaFilaCon (ht : LeyTri) : LeyCartaFila := by
  intro p a b l r s t u v I P caja hf hg hh hI
  refine cartaCon ht p caja hf hg hh hI 1 0 (-1) (-1) 1 1
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro x y <;> ring

theorem cartaColumnaCon (ht : LeyTri) : LeyCartaColumna := by
  intro p a b l r s t u v I P caja hf hg hh hI
  refine cartaCon ht p caja hf hg hh hI 1 0 1 (-1) 1 1
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro y x <;> ring

/-- En la diferencia d la tercera coordenada es d + 2y = 2(y + d/2). -/
theorem cartaRestaCon (ht : LeyTri) : LeyCartaResta := by
  intro p a b l r s t u v I P caja hf hg hh hI
  refine cartaCon ht p caja hf hg hh hI 1 1 1 0 2 (1/2)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro d y <;> ring

/-- En la suma q la tercera coordenada es q − 2y = −2(y − q/2). -/
theorem cartaSumaCon (ht : LeyTri) : LeyCartaSuma := by
  intro p a b l r s t u v I P caja hf hg hh hI
  refine cartaCon ht p caja hf hg hh hI (-1) (-1) 1 0 (-2) (-1/2)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ <;> intro q y <;> ring

theorem sumaCartas : LeySumaCartas := by
  intro a b p n I J hJ he
  have finita (m : ℕ) (hm : m ≤ n) : Reg a b (p+1) (fun x => ∑ i ∈ range m, J i x) := by
    induction m with
    | zero =>
      simp only [range_zero, sum_empty]
      exact ⟨_, constante a b 0 (p+1)⟩
    | succ m ih =>
      obtain ⟨C, hc⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨D, hd⟩ := hJ m hm
      simp only [sum_range_succ]
      exact ⟨C+D, sumaSuave hc hd⟩
  obtain ⟨B, hs⟩ := finita n le_rfl
  rw [Suave] at hs
  obtain ⟨h0, g, hd, hg⟩ := hs
  refine ⟨B, ?_⟩
  rw [Suave]
  refine ⟨⟨h0.1, ?_, ?_⟩, g, ?_, hg⟩
  · intro x hx
    rw [he x hx]
    exact h0.2.1 x hx
  · intro x hx y hy
    rw [he y hy, he x hx]
    exact h0.2.2 x hx y hy
  · intro x hx ε hε
    obtain ⟨δ, hδ, hlim⟩ := hd x hx ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hy hxy
    rw [he y hy, he x hx]
    exact hlim y hy hxy

end ReinasGanancia
