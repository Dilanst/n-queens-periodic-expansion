import ReinasTaylor.EnunciadosAplicacion
import ReinasTaylor.Exterior
import ReinasTaylor.DerivaInv
import ReinasTaylor.Reciproca
import ReinasTaylor.Margenes

namespace ReinasTaylor
open ReinasExistencia

theorem inverso : LeyInv := invCon inv0Cota derivaInv
theorem margenes : LeyMargenes := margenesCon inverso

/-- De las trazas y la separación de los denominadores a TaylorLocal,
con los mismos campos para todos los tamaños y todas las celdas. -/
theorem ecuaciones : LeyEq := by
  intro p a b B S U P I L h
  exact fisica (margenes h)

theorem cotaFisica : LeyCotaFisica := by
  intro g p B S U P I L hm hp activo e
  obtain ⟨F,_,h1,ha,_⟩ := (ecuaciones hm).2 activo e
  obtain ⟨w,hw⟩ := pesosEuler p
  obtain ⟨per,h⟩ := mallaFija g ha hw hp
  rw [h1] at h
  exact ⟨g.coef F w,per,w,hw,h⟩

theorem integrales : LeyIntegrales := by
  intro g P L h
  apply perfil
  intro p
  obtain ⟨B,S,U,I,hm⟩ := h p
  exact ⟨_,S,margenes hm⟩

end ReinasTaylor
