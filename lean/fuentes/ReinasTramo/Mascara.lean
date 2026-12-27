import ReinasTramo.Salida
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

/-- Para las máscaras de salida, el punto de Poisson es interior y la
masa por casilla se controla con el mismo C de difusión del perfil. -/
theorem poissonMascara {C c γ b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hb : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t < n → b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) →
        ∀ z, ParcialLegal π t z → ∀ q, ReinasTrayecto.Perfil π t z q C c γ →
          let L := vivas π t z
          let p := puntoEscala n L 0
          EsPunto n L 0 p ∧ (∀ a, (inc n L a).card = 4 → p a ≤ 2*C/((n-t:ℕ):ℝ)) := by
  obtain ⟨ε,N,_,hN⟩ := ReinasMascara.epsilonUniforme hC hb hc hγ hγ1
  refine ⟨N,?_⟩
  intro n hn hn0 π t htn hsmall z hz q hq
  have hpre := padreReal htn.le hz hsmall hq
  have hreg := ReinasMascara.puente hn0 hC hb hγ hγ1 hpre
  have hδ : 0 ≤ (C/b)/(n:ℝ) := by positivity
  have hband := ReinasMascara.bandaPadre hδ hc hγ hreg
  obtain ⟨_,hε,hctrl⟩ := hN n hn hn0
  have hcontrol := (hctrl (seis π t z) hpre).1
  obtain ⟨hp,hp2,_⟩ := comparaPoisson hδ hε hreg.pos hband hcontrol
  refine ⟨hp,fun a ha => (hp2 a).trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hpre.dif a ha) (by norm_num)

end
end ReinasTramo
