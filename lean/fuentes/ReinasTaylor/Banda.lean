import ReinasTaylor.EnunciadosIntegral
import ReinasTaylor.Primitiva
import ReinasTaylor.Trazas

namespace ReinasTaylor
open Set

/-- La cota uniforme se conserva al integrar en [0,1]. Cada derivada
transversal admite su propia primitiva por la hipótesis de Lipschitz
en t, cuya constante puede depender del punto x. -/
theorem integralCon (hd : LeyDerivaIntegral) (hc : LeyIntCota) (hr : LeyIntResta) :
    LeyIntegral := by
  classical
  intro a b M p
  have base {k : ℕ} {g : Peso} (h : Banda a b k M g) :
      (∀ t ∈ Icc (0:ℝ) 1, Cero a b M (fun x => g x t)) ∧
      ∀ x ∈ Icc a b, ∃ L : ℝ, 0 ≤ L ∧ Lip 0 1 L (g x) := by
    cases k with
    | zero => exact h
    | succ k => exact h.1
  have cota {g : Peso} {r : ℝ → ℝ}
      (h : ∀ t ∈ Icc (0:ℝ) 1, Cero a b M (fun x => g x t))
      (hi : Integra a b g r) : Cero a b M r := by
    refine ⟨(h 0 ⟨le_rfl, zero_le_one⟩).1, ?_, ?_⟩
    · intro x hx
      exact hc (hi x hx) (fun t ht => (h t ht).2.1 x hx)
    · intro x hx y hy
      exact hc (hr (hi y hy) (hi x hx)) (fun t ht => (h t ht).2.2 x hx y hy)
  induction p with
  | zero =>
    intro f s hf hs
    exact cota (base hf).1 hs
  | succ p ih =>
    intro f s hf hs
    obtain ⟨⟨hz, _⟩, g, df, hg⟩ := hf
    obtain ⟨hg0, hl⟩ := base hg
    have hex (x : ℝ) (hx : x ∈ Icc a b) : ∃ z : ℝ, Integral (g x) z := by
      obtain ⟨L, hL, hLip⟩ := hl x hx
      obtain ⟨G, _, dG⟩ := primitiva zero_le_one hL hLip
      exact ⟨G 1 - G 0, G, dG, rfl⟩
    let r : ℝ → ℝ := fun x =>
      if hx : x ∈ Icc a b then Classical.choose (hex x hx) else 0
    have hi : Integra a b g r := by
      intro x hx
      unfold r
      rw [dif_pos hx]
      exact Classical.choose_spec (hex x hx)
    have hbase := cota hz hs
    exact ⟨hbase.2.1, r, hd hbase.1 hs hi df (fun t ht => (hg0 t ht).2.2), ih hg hi⟩

end ReinasTaylor
