import ReinasTaylor.EnunciadosReciproca
import ReinasTaylor.Trazas
import ReinasTaylor.Suave

namespace ReinasTaylor

/-- En cada orden la derivada se estima con dos productos. La suma de
su mayorante y el de orden cero controla toda la cadena del recíproco. -/
theorem invCon (h0 : LeyInv0) (hd : LeyDerivaInv) : LeyInv := by
  intro a b B U p
  have neg0 {g : ℝ → ℝ} (h : Cero a b B g) : Cero a b B (fun x => -g x) := by
    refine ⟨h.1, ?_, ?_⟩
    · intro x hx
      rw [abs_neg]
      exact h.2.1 x hx
    · intro x hx y hy
      rw [show -g y - -g x = -(g y - g x) by ring, abs_neg]
      exact h.2.2 x hx y hy
  have negar {k : ℕ} {g : ℝ → ℝ} (h : Suave a b k B g) :
      Suave a b k B (fun x => -g x) := by
    induction k generalizing g with
    | zero => exact neg0 h
    | succ k ih =>
      obtain ⟨hg, G, dg, hG⟩ := h
      refine ⟨neg0 hg, fun x => -G x, ?_, ih hG⟩
      simpa only [neg_one_mul] using dg.por producto (-1)
  have baja (k : ℕ) {f : ℝ → ℝ} (h : Suave a b (k+1) B f) : Suave a b k B f := by
    induction k generalizing f with
    | zero => exact baseSuave h
    | succ k ih =>
      obtain ⟨hf, g, df, hg⟩ := h
      exact ⟨hf, g, df, ih hg⟩
  induction p with
  | zero =>
    intro f hf hsep
    exact h0 hf hsep
  | succ p ih =>
    intro f hf hsep
    have hi := ih (baja p hf) hsep
    obtain ⟨hc, g, df, hg⟩ := hf
    have hz : Suave a b 0 (inv0 B U) (fun x => (f x)⁻¹) := h0 hc hsep
    have hs := productoSuave (negar hg) (productoSuave hi hi)
    refine ⟨?_, _, hd hc hsep df, ?_⟩
    · exact baseSuave (aumenta hz (le_add_of_nonneg_right (baseSuave hs).1))
    · exact aumenta hs (le_add_of_nonneg_left (baseSuave hz).1)

end ReinasTaylor
