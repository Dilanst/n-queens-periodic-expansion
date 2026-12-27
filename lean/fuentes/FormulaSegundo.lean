import EnunciadoSegundo
import Puente
import ReinasC2Mixtas

/-! La demostración reúne `conValores`, `comparacionC1` y la traducción de `Puente`. -/
namespace ReinasSegundo
open ReinasPaso ReinasFila.Fisico Puente

theorem formulaSegundo : FormulaSegundo := by
  obtain ⟨u,v,hb,h⟩ := ReinasExistenciaC2.conValores
  refine ⟨_,_,u,v,ReinasC2Articulo.coeficientes ReinasC2Mixtas.comparacionC1,hb,?_⟩
  intro p hp ε hε
  obtain ⟨N₀,hN₀⟩ := hayPunto
  obtain ⟨N₂,hN₂⟩ := hp
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h.2 ε hε
  refine ⟨max N (max N₀ N₂),fun n hn => ?_⟩
  have a0 := hN₀ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have a2 := (maximoPi a0.2).2 _ (hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have b := hN n ((le_max_left _ _).trans hn)
  have hn0 : (0:ℝ) < n := by exact_mod_cast a0.1
  have c0 : (0:ℝ) < (n:ℝ)^2 := by positivity
  rw [Real.dist_eq,ReinasAnaliticas.residuoLog,predictorPi a0.2 a0.1,mismaCuenta] at b
  rw [a2,le_div_iff₀ c0]
  rw [show (|Real.log (Elemental.cuenta n) - (Elemental.ell n (pi n) + (ReinasC2Cierre.Primera.valorUno+u)/n +
      (ReinasC2Cierre.Trazas.valorDos+v)/n^2)| * (n:ℝ)^2) = |(Real.log (Elemental.cuenta n) -
      (Elemental.ell n (pi n) + (ReinasC2Cierre.Primera.valorUno+u)/n +
      (ReinasC2Cierre.Trazas.valorDos+v)/n^2)) * (n:ℝ)^2| by rw [abs_mul,abs_of_pos c0]]
  refine le_of_eq_of_le (congrArg abs ?_) b.le
  field_simp
  ring

end ReinasSegundo
#print axioms ReinasSegundo.formulaSegundo
#print axioms Puente.final
#print axioms ReinasExistenciaC2.unicaPareja
