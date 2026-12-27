import FilasCerrada
import ReinasLlegadaSeis.EnsamblaLlegada
import ReinasLlegadaSeis.PotencialComun
import ReinasLlegadaSeis.ExtremosCara
import ReinasLlegadaSeis.HojaDisco
import ReinasLlegadaSeis.CaraChica
import ReinasLlegadaSeis.RamaPesos

/-!
# Existencia de 𝔠 y c₂, sin hipótesis

Sea Q(n) el número de colocaciones de n reinas y ℓ(n) el predictor físico. Existen dos números reales 𝔠 y c₂ con

  log Q(n) = ℓ(n) + 𝔠/n + c₂/n² + o(1/n²).

Se unen la ley general de pesos (`filas`), las seis leyes de la llegada y la reducción anterior. El enunciado es
`ReinasFila.Fisico.ObjetivoFinal`, sin cambios.
-/

namespace ReinasExistenciaC2
open ReinasRefina ReinasC2Absorcion ReinasLlegadaSeis

/-- La ley de pesos de la llegada, desde la ley general. -/
theorem pesos : LeyPesosRama := by
  intro n s J p b B K r D L R C w Y _ _ m a ha g _ _
  refine FilasR6.leyPesosCerrada (datosFila Y) (FilasR6.leyRama Y) m a ?_ g
  cases m
  · simpa using ha.2
  · simpa using ha.2

/-- Las seis leyes de la llegada. -/
theorem leyes : LeyesLlegada := ⟨pcLey,ecExtremo,ecCarta,hdLey,ccLey,rpLey⟩

/-- La llegada, en la forma que usa el cierre. -/
theorem llegada : ReinasC2Cierre.Llegada := cierreLlegada pesos leyes

/-- Existencia de 𝔠 y c₂ para el predictor físico. -/
theorem existencia : ReinasFila.Fisico.ObjetivoFinal := ReinasLlegadaSeis.existencia pesos leyes

/-- Lo mismo con todo a la vista: Q(n) es positivo desde un tamaño y el resto normalizado converge. -/
theorem explicita : ∃ c₁ c₂ : ℝ, (∃ N : ℕ, ∀ n ≥ N, 0 < ReinasExistencia.Q n) ∧
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (Real.log (ReinasExistencia.Q n) - ReinasFila.Fisico.predictorFis n - c₁/n)) Filter.atTop (nhds c₂) :=
  existencia

/-- Con los valores: 𝔠 = d₀ + τ̄₂ y c₂ = d₁ + τ̄₃, donde τ̄₂ y τ̄₃ son los límites de los costes 1 y 2
de los lazos. -/
theorem conValores : ∃ u v : ℝ, ReinasC2Articulo.Segundo.B u v ∧
    ReinasPaso.ConcluyeDos ReinasFila.Fisico.predictorCanonico (ReinasC2Cierre.Primera.valorUno+u)
      (ReinasC2Cierre.Trazas.valorDos+v) :=
  ReinasLlegadaSeis.segundo (filasDePesos pesos) (llegadaR6 pesos leyes)

/-- Los dos coeficientes son únicos. -/
theorem unicos {ℓ : ℕ → ℝ} {x y x' y' : ℝ} (h : ReinasPaso.ConcluyeDos ℓ x y)
    (h' : ReinasPaso.ConcluyeDos ℓ x' y') : x = x' ∧ y = y' := by
  have hd : Filter.Tendsto (fun n : ℕ => (n:ℝ)*(x'-x)) Filter.atTop (nhds (y-y')) := by
    refine (h.2.sub h'.2).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hx : x'-x = 0 := by
    have h0 : Filter.Tendsto (fun n : ℕ => ((n:ℝ))⁻¹*((n:ℝ)*(x'-x))) Filter.atTop (nhds (0*(y-y'))) :=
      tendsto_inverse_atTop_nhds_zero_nat.mul hd
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (by simpa using h0)
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have he : x = x' := by linarith
  subst he
  exact ⟨rfl,tendsto_nhds_unique h.2 h'.2⟩

/-- Existen y son únicos. -/
theorem unicaPareja : ∃! c : ℝ × ℝ, ReinasPaso.ConcluyeDos ReinasFila.Fisico.predictorFis c.1 c.2 := by
  obtain ⟨x,y,h⟩ := existencia
  exact ⟨(x,y),h,fun c hc => Prod.ext (unicos hc h).1 (unicos hc h).2⟩

end ReinasExistenciaC2

#print axioms ReinasExistenciaC2.existencia
#print axioms ReinasExistenciaC2.conValores
#print axioms ReinasExistenciaC2.unicaPareja
