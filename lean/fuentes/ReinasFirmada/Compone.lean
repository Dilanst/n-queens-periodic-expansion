import ReinasFirmada.Potencial

namespace ReinasFirmada
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla ReinasRefina ReinasRefina.Centros
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

/-- La parte con saltos se integra por tramos. Los cortes dependen de x
y el coste es independiente de la posición de x y del tamaño de la malla. -/
theorem regularProductoCarga (hN : nucleoFisicoJ P N) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ ∀ x : Linea,
      PorDominio (bordesH x)
        (fun j t => N.H x (j,t) * (areaHoja P (j,t) + potencial P N (j,t))) L ∧
      ∀ y, |N.H x y * (areaHoja P y + potencial P N y)| ≤ B := by
  obtain ⟨A,ha,_,hA,hL⟩ := controlesCarga hN
  obtain ⟨M,hM⟩ := controlH hN.choose
  have hH : N.H = Hfis P := hN.choose_spec.1
  have hm := hM.1
  refine ⟨2*M*A,M*A,by positivity,by positivity,?_⟩
  intro x
  rw [hH]
  constructor
  · intro j a b hab dom libre
    have hh := hM.2.2 x j a b hab ((bordes x j).2 a b hab libre)
    have hc : Cero a b A (fun t => areaHoja P (j,t) + potencial P N (j,t)) :=
      ⟨ha,fun t _ => hA _,fun s hs t ht => hL _ _ _ (dom s hs) (dom t ht)⟩
    have e := productoSuave (p:=0) hh hc
    simp only [zero_add,pow_one] at e
    exact e.2.2
  · intro y
    rw [abs_mul]
    exact mul_le_mul (hM.2.1 x y) (hA y) (abs_nonneg _) hm

theorem errorContinuo (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0<n) (x : Linea),
      |(1/(n:ℝ)) * (∑ j : Etiqueta n hn,
        N.H x (lineaFis j)*(areaHoja P (lineaFis j)+potencial P N (lineaFis j))) +
          potencial P N x| ≤ C/n := by
  obtain ⟨L,B,hl,hb,h⟩ := regularProductoCarga hN
  refine ⟨12*L+100*B,by positivity,?_⟩
  intro n hn x
  have e := reglaHoja hn x hl hb (integrableCarga hN x) (h x).1 (h x).2
  rw [ecuacionPotencial hN x,← sub_eq_add_neg]
  exact e

end
end ReinasFirmada
