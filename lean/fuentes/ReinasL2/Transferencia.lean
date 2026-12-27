import ReinasL2.EnunciadosTransferenciaV2
import ReinasL2.Secciones
import ReinasOperador.EnlaceEnergia
import ReinasOperador.Tablero

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section
set_option maxHeartbeats 640000

theorem equivalencia : LeyEquivalencia := by
  intro P hp δ
  constructor
  · intro h u
    obtain ⟨hs,he⟩ := formaIntegral hp (canonica u)
    rw [hs,he]
    exact h _ (Lp.memLp u)
  · intro h f hf
    obtain ⟨hs,he⟩ := formaIntegral hp (representaClase hf)
    rw [← hs,← he]
    exact h (clase f)

theorem datos : LeyDatos := by
  intro P hp δ
  have d := seccionesL2 hp
  constructor
  · intro h
    exact ⟨h.pos,(equivalencia hp δ).mpr h.energia⟩
  · rintro ⟨hd,he⟩
    exact ⟨hd,(equivalencia hp δ).mp he,d.adj,d.resta,d.fila,d.accion,d.integrable,d.par⟩

theorem porIntegral : LeyIntegral := by
  intro Ω Λ _ _ P hp μ ν p h α β hα hβ hP hH formaP
  apply datosEnergia μ ν (seccionesL2 hp) hα hβ hP hH
  intro u
  obtain ⟨hs,he⟩ := formaIntegral hp (canonica u)
  rw [hs,he]
  exact formaP _ (Lp.memLp u)

theorem porTableros : LeyFinitaTableros := by
  intro P hp α β hα hβ formaP
  apply datosTableros (seccionesL2 hp) hα hβ
  intro u ε hε
  obtain ⟨hs,he⟩ := formaIntegral hp (canonica u)
  rw [hs,he]
  exact formaP _ (Lp.memLp u) ε hε

theorem pasoReal : LeyPasoReal := by
  intro P hp δ hd piso
  exact reglaFisica hp ((datos hp δ).mpr ⟨hd,piso⟩)

end
end ReinasL2
