import ReinasTaylor.EnunciadosIntegral
import ReinasTaylor.Trazas

namespace ReinasTaylor

/-- El orden de los integrandos da la monotonía de la diferencia de
primitivas, y por tanto el orden de sus incrementos en [0,1]. -/
theorem intOrden : LeyIntOrden := by
  intro f g s r hs hr hfg
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨G, hG, rfl⟩ := hr
  have h := comparar zero_le_one (hG.resta hF) (fun t ht => sub_nonneg.mpr (hfg t ht))
  linarith only [h]

theorem intConstante : LeyIntConstante := by
  intro z
  have h : Deriva 0 1 (fun t => t - 0) (fun _ => 1) := fun t _ => recta 0 1 t 0
  refine ⟨fun t => z * (t - 0), ?_, by simp⟩
  simpa only [mul_one] using h.por producto z

theorem intSuma : LeyIntSuma := by
  intro f g s r hs hr
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨G, hG, rfl⟩ := hr
  exact ⟨_, hF.suma hG, by ring⟩

theorem intResta : LeyIntResta := by
  intro f g s r hs hr
  obtain ⟨F, hF, rfl⟩ := hs
  obtain ⟨G, hG, rfl⟩ := hr
  exact ⟨_, hF.resta hG, by ring⟩

theorem intPor : LeyIntPor := by
  intro f s hs q
  obtain ⟨F, hF, rfl⟩ := hs
  exact ⟨_, hF.por producto q, by ring⟩

theorem intCota : LeyIntCota := by
  intro f s B hs hB
  exact abs_le.mpr
    ⟨intOrden (intConstante (-B)) hs (fun t ht => (abs_le.mp (hB t ht)).1),
     intOrden hs (intConstante B) (fun t ht => (abs_le.mp (hB t ht)).2)⟩

end ReinasTaylor
