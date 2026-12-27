import ReinasEnergia.StirlingPulso

/-! Artículo 6, enlace, lema del fondo. Coeficientes de Stirling
de los dos costes que se conservan al evaluar la raíz. -/

namespace ReinasC2Articulo.Stirling

open ReinasEnergia ReinasTaylor

/-- Primer coste. La primitiva de U₀ se anula en cero y vale 1/12 en uno. -/
theorem uno : coefStirling 1 = 1/12 := by
  have hi : Integral pulsoCero.U (1/12) := by
    refine ⟨fun t => (1/4)*(t*t) - (1/6)*(t*t*t), ?_, by norm_num⟩
    intro t _
    have e : Pend 0 1 (fun y => y) t 1 := by simpa using recta 0 1 t 0
    have q := producto e e
    have h := (q.por producto (1/4)).resta ((producto q e).por producto (1/6))
    convert h using 1
    change (t - t*t)/2 = _
    ring
  change mediaPulso pulsoCero = 1/12
  exact le_antisymm (intOrden (valorPulso pulsoCero) hi (fun _ _ => le_rfl))
    (intOrden hi (valorPulso pulsoCero) (fun _ _ => le_rfl))

/-- Segundo coste. Integramos U₁ por partes usando que su derivada
es U₀ − 1/12 y que U₁ se anula en ambos extremos. -/
theorem dos : coefStirling 2 = 0 := by
  have hp (t : ℝ) : (pulsos 1).P t = (t - t*t)/2 - 1/12 := by
    change (((0:ℕ):ℝ) + 1) * ((t - t*t)/2 - mediaPulso pulsoCero) = _
    have hm : mediaPulso pulsoCero = 1/12 := uno
    rw [hm]
    norm_num
  have hi : Integral (pulsos 1).U 0 := by
    refine ⟨fun t => t*(pulsos 1).U t -
      ((1/6)*(t*t*t) - (1/8)*(t*t*t*t) - (1/24)*(t*t)), ?_, ?_⟩
    · intro t ht
      have e : Pend 0 1 (fun y => y) t 1 := by simpa using recta 0 1 t 0
      have q := producto e e
      have c := producto q e
      have d := (c.por producto (1/6)).resta ((producto c e).por producto (1/8))
      have h := (producto e ((pulsos 1).der t ht)).resta (d.resta (q.por producto (1/24)))
      convert h using 1
      rw [hp t]
      ring
    · norm_num [(pulsos 1).de]
  change mediaPulso (pulsos 1) = 0
  exact le_antisymm (intOrden (valorPulso (pulsos 1)) hi (fun _ _ => le_rfl))
    (intOrden hi (valorPulso (pulsos 1)) (fun _ _ => le_rfl))

end ReinasC2Articulo.Stirling
