import ReinasDiscrepancia.OrigenMeta

namespace ReinasDiscrepancia
open Filter Finset ReinasEnergia
noncomputable section

/-- Cada media de línea aporta un factor de la escala. -/
theorem origenFisicoTC : LeyOrigenFisicoTC := by
  intro n X s b₀ u h hx
  exact h s u.p hx

theorem origenTorresTC : LeyOrigenTorresTC := by
  intro n Y t₀ h hy
  have hz := h 1 (fun _ _ => 0) (fun i j => by rw [hy i j,mul_zero])
  simpa using hz

theorem origenTC : LeyOrigenTC := by
  intro det M₂ B T J L h
  filter_upwards [h] with n hn
  obtain ⟨u,X,Y,hd,hm,hx,hy,hb,ht,hj,h₀,h₁,h₂⟩ := hn
  refine ⟨u,hd,hm,?_,origenTorresTC ht hy,hj,h₀,h₁,h₂⟩
  rw [hm]
  exact origenFisicoTC u hb hx

end
end ReinasDiscrepancia
