import ReinasTaylor.EnunciadosCampo
import ReinasTaylor.Producto
import ReinasTaylor.Algebra

namespace ReinasTaylor

/-- Cada derivación de la composición aporta un factor s y la cota
Lipschitz aporta un factor adicional. Se permite invertir la orientación. -/
theorem afinSuave : LeyAfinSuave := by
  intro a b c d B s t S p f hf hS hs hmap
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hs
  have escalaCero {Q : ℝ} {g : ℝ → ℝ} (h : Cero a b Q g) :
      Cero a b (S*Q) (fun y => s * g y) := by
    refine ⟨mul_nonneg hS0 h.1, ?_, ?_⟩
    · intro x hx
      rw [abs_mul]
      exact mul_le_mul hs (h.2.1 x hx) (abs_nonneg _) hS0
    · intro x hx y hy
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul hs (h.2.2 x hx y hy) (abs_nonneg _) hS0
  have escala {Q : ℝ} {k : ℕ} {g : ℝ → ℝ} (h : Suave a b k Q g) :
      Suave a b k (S*Q) (fun y => s * g y) := by
    induction k generalizing g with
    | zero =>
      rw [Suave] at h ⊢
      exact escalaCero h
    | succ k ih =>
      rw [Suave] at h ⊢
      obtain ⟨hz, g', hd, hg'⟩ := h
      exact ⟨escalaCero hz, _, Deriva.por producto hd s, ih hg'⟩
  have traza (k : ℕ) {g : ℝ → ℝ} (h : Cero c d B g) :
      Cero a b (S^(k+1)*B) (fun y => g (s*y+t)) := by
    have hpot : S ≤ S^(k+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hS (Nat.succ_le_succ (Nat.zero_le k))
    have hB : B ≤ S^(k+1)*B := le_mul_of_one_le_left h.1 (hS.trans hpot)
    refine ⟨h.1.trans hB, ?_, ?_⟩
    · intro x hx
      exact (h.2.1 _ (hmap x hx)).trans hB
    · intro x hx y hy
      apply (h.2.2 _ (hmap x hx) _ (hmap y hy)).trans
      rw [show s*y+t-(s*x+t) = s*(y-x) by ring, abs_mul, ← mul_assoc, mul_comm B]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hs.trans hpot) h.1) (abs_nonneg _)
  induction p generalizing f with
  | zero =>
    rw [Suave] at hf ⊢
    exact traza 0 hf
  | succ p ih =>
    rw [Suave] at hf ⊢
    obtain ⟨hz, g, hd, hg⟩ := hf
    refine ⟨traza (p+1) hz, fun y => s * g (s*y+t), ?_, ?_⟩
    · intro x hx
      exact afin hmap (hd _ (hmap x hx))
    · rw [pow_succ', mul_assoc]
      exact escala (ih hg)

end ReinasTaylor
