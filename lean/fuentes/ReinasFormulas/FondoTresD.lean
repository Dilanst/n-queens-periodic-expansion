import ReinasFormulas.Meta
import ReinasC2Articulo.Stirling

/-! # El tercer coeficiente de Stirling: −1/360

Un paso más que `ReinasC2Articulo.Stirling.dos`. Con P₂ = 2 U₁, U₂ se integra por partes dos veces y queda un
polinomio. -/
namespace ReinasTercero.FondoTres
open ReinasEnergia ReinasTaylor
noncomputable section

theorem ft_stirling : coefStirling 3 = -1/360 := by
  have hp (t : ℝ) : (pulsos 1).P t = (t - t*t)/2 - 1/12 := by
    change (((0:ℕ):ℝ) + 1) * ((t - t*t)/2 - mediaPulso pulsoCero) = _
    have hm : mediaPulso pulsoCero = 1/12 := ReinasC2Articulo.Stirling.uno
    rw [hm]
    norm_num
  have hq (t : ℝ) : (pulsos 2).P t = 2*(pulsos 1).U t := by
    change (((1:ℕ):ℝ) + 1) * ((pulsos 1).U t - mediaPulso (pulsos 1)) = _
    have hm : mediaPulso (pulsos 1) = 0 := ReinasC2Articulo.Stirling.dos
    rw [hm]
    norm_num
  have hi : Integral (pulsos 2).U (-1/360) := by
    refine ⟨fun t => t*(pulsos 2).U t - (t*t*(pulsos 1).U t -
      ((1/8)*(t*t*t*t) - (1/10)*(t*t*t*t*t) - (1/36)*(t*t*t))), ?_, ?_⟩
    · intro t ht
      have e : Pend 0 1 (fun y => y) t 1 := by simpa using recta 0 1 t 0
      have q := producto e e
      have c := producto q e
      have d := producto c e
      have f := producto d e
      have w := ((d.por producto (1/8)).resta ((f.por producto (1/10)))).resta (c.por producto (1/36))
      have h := (producto e ((pulsos 2).der t ht)).resta ((producto q ((pulsos 1).der t ht)).resta w)
      convert h using 1
      rw [hp t,hq t]
      ring
    · norm_num [(pulsos 1).de,(pulsos 2).de]
  change mediaPulso (pulsos 2) = -1/360
  exact le_antisymm (intOrden (valorPulso (pulsos 2)) hi (fun _ _ => le_rfl))
    (intOrden hi (valorPulso (pulsos 2)) (fun _ _ => le_rfl))

end
end ReinasTercero.FondoTres
#print axioms ReinasTercero.FondoTres.ft_stirling
