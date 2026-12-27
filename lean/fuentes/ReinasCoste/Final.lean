import ReinasCoste.Rango
import ReinasCoste.Cobro
import ReinasCoste.Finitud

/-!
# Pruebas: lem:cost sin hipótesis y controles
-/

namespace ReinasCoste

open Finset Diagrama

theorem finitud : LeyFinitud := finitudCond ReinasCoste.rango cobro

theorem sumasFinitas : LeySumasFinitas := sumasFinitasCond ReinasCoste.rango cobro

theorem costeCeroFinal : LeyCosteCeroFinal := costeCero ReinasCoste.rango cobro

theorem tamanoFinal : LeyTamanoFinal := tamano ReinasCoste.rango cobro

theorem b0Final : LeyB0Final := b0 ReinasCoste.rango cobro

theorem b0PredictorFinal : LeyB0PredictorFinal := b0Predictor ReinasCoste.rango cobro

theorem controlGrafos : ControlGrafos := by
  refine ⟨fun S hS => ?_, ?_⟩
  · have hp : (dobleCerrado S).p = 1 := by unfold p; rw [doble_grupos S hS]; rfl
    have hb : (dobleCerrado S).b univ = 0 := by
      classical
      unfold b
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro F - ⟨i, -, i', hi', -⟩
      exact hi' (mem_univ _)
    rw [doble_rango S hS, doble_grupos S hS, sum_singleton, hp, hb]
    have hq : (dobleCerrado S).q = 2 := rfl
    rw [hq]
    simp [ReinasPF.mu20]
  · have hm : ejemplo2.Mismo e0 e1 :=
      mismo_de_ecu _ _ _ (Or.inl ⟨ej_ecu_mem _ (Or.inl rfl), ej_ecu_mem _ (Or.inr rfl)⟩)
    have hg : ejemplo2.grupos = {univ} := grupos_dos _ e0 e1 ej_cub hm
    have hb : ejemplo2.b univ = 0 := by
      classical
      unfold b
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro F - ⟨i, -, i', hi', -⟩
      exact hi' (mem_univ _)
    have hf : ejemplo2.f = 0 := by unfold f; simp [ejemplo2]
    have hx := xb_xd_none (D := ejemplo2) rfl
    rw [hg, sum_singleton, hb, ej_k, hf, hx.1, hx.2, card_univ, Fintype.card_fin]
    have hq : ejemplo2.q = 2 := rfl
    rw [hq]
    simp [ReinasPF.salidas]

end ReinasCoste
