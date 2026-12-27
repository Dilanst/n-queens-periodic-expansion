import ReinasTaylor.EnunciadosCampo
import ReinasTaylor.Producto
import ReinasTaylor.Algebra

namespace ReinasTaylor

theorem aumenta : LeyAumenta := by
  intro a b B C p
  have base {f : ℝ → ℝ} (hf : Cero a b B f) (h : B ≤ C) : Cero a b C f := by
    refine ⟨hf.1.trans h, fun x hx => (hf.2.1 x hx).trans h, ?_⟩
    intro x hx y hy
    exact (hf.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  induction p with
  | zero =>
    intro f hf h
    rw [Suave] at hf ⊢
    exact base hf h
  | succ p ih =>
    intro f hf h
    rw [Suave] at hf ⊢
    obtain ⟨hf0, g, hd, hg⟩ := hf
    exact ⟨base hf0 h, g, hd, ih hg h⟩

theorem sumaSuave : LeySumaSuave := by
  intro a b B C p
  have base {f g : ℝ → ℝ} (hf : Cero a b B f) (hg : Cero a b C g) :
      Cero a b (B+C) (fun y => f y + g y) := by
    refine ⟨add_nonneg hf.1 hg.1, ?_, ?_⟩
    · intro x hx
      exact (abs_add_le _ _).trans (add_le_add (hf.2.1 x hx) (hg.2.1 x hx))
    · intro x hx y hy
      calc
        _ = |f y - f x + (g y - g x)| := by congr 1; ring
        _ ≤ |f y - f x| + |g y - g x| := abs_add_le _ _
        _ ≤ B * |y-x| + C * |y-x| := add_le_add (hf.2.2 x hx y hy) (hg.2.2 x hx y hy)
        _ = (B+C) * |y-x| := (add_mul _ _ _).symm
  induction p with
  | zero =>
    intro f g hf hg
    rw [Suave] at hf hg ⊢
    exact base hf hg
  | succ p ih =>
    intro f g hf hg
    rw [Suave] at hf hg ⊢
    obtain ⟨hf0, F, df, hF⟩ := hf
    obtain ⟨hg0, G, dg, hG⟩ := hg
    exact ⟨base hf0 hg0, _, df.suma dg, ih hF hG⟩

/-- La cota de orden cero usa dos incrementos. A cada derivación se
suman los mayorantes de las dos ramas de la regla del producto. -/
theorem productoSuave : LeyProductoSuave := by
  intro a b B C p
  have baja {D : ℝ} (k : ℕ) :
      ∀ {f : ℝ → ℝ}, Suave a b (k+1) D f → Suave a b k D f := by
    induction k with
    | zero =>
      intro f h
      change Cero a b D f ∧ ∃ F, Deriva a b f F ∧ Suave a b 0 D F at h
      exact h.1
    | succ k ih =>
      intro f h
      rw [Suave] at h ⊢
      obtain ⟨h0, F, hd, hF⟩ := h
      exact ⟨h0, F, hd, ih hF⟩
  have base (k : ℕ) {f g : ℝ → ℝ} (hf : Cero a b B f) (hg : Cero a b C g) :
      Cero a b (2^(k+1)*B*C) (fun y => f y * g y) := by
    have h2 : (2:ℝ) ≤ 2^(k+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (Nat.succ_le_succ (Nat.zero_le k))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hf.1) hg.1
    have hbc := mul_nonneg hf.1 hg.1
    refine ⟨le_trans (by linarith only [hbc]) hm, ?_, ?_⟩
    · intro x hx
      rw [abs_mul]
      exact (mul_le_mul (hf.2.1 x hx) (hg.2.1 x hx) (abs_nonneg _) hf.1).trans
        (le_trans (by linarith only [hbc]) hm)
    · intro x hx y hy
      calc
        _ = |(f y - f x) * g y + f x * (g y - g x)| := by congr 1; ring
        _ ≤ |(f y - f x) * g y| + |f x * (g y - g x)| := abs_add_le _ _
        _ ≤ B * |y-x| * C + B * (C * |y-x|) := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul (hf.2.2 x hx y hy) (hg.2.1 y hy) (abs_nonneg _)
              (mul_nonneg hf.1 (abs_nonneg _)))
            (mul_le_mul (hf.2.1 x hx) (hg.2.2 x hx y hy) (abs_nonneg _) hf.1)
        _ = 2 * B * C * |y-x| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  induction p with
  | zero =>
    intro f g hf hg
    rw [Suave] at hf hg ⊢
    exact base 0 hf hg
  | succ p ih =>
    intro f g hf hg
    have hf' := baja p hf
    have hg' := baja p hg
    rw [Suave] at hf hg ⊢
    obtain ⟨hf0, F, df, hF⟩ := hf
    obtain ⟨hg0, G, dg, hG⟩ := hg
    refine ⟨base (p+1) hf0 hg0, fun y => F y * g y + f y * G y, ?_, ?_⟩
    · intro x hx
      exact producto (df x hx) (dg x hx)
    · rw [show 2^(p+1+1)*B*C = 2^(p+1)*B*C + 2^(p+1)*B*C by
        rw [pow_succ _ (p+1)]; ring]
      exact sumaSuave (ih hF hg') (ih hf' hG)

end ReinasTaylor
