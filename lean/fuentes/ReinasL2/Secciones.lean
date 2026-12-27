import ReinasL2.EnunciadosSecciones

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section
set_option maxHeartbeats 600000

theorem coincide : LeyCoincide := fun hp => Classical.choose_spec (lineal hp)

theorem seccionesL2 : LeySecciones := by
  intro P hp
  refine ⟨?_,resta,filaL2 hp,?_,integrableL2 hp,parL2 hp⟩
  · intro u v
    rw [(coincide hp).1 u,(coincide hp).1 v]
    exact adjunto hp u v
  · intro v
    rw [(coincide hp).1 v]
    exact accionL2 hp v

theorem unicoVector : LeyUnicoVector := by
  intro f u v hu hv
  exact Lp.ext (hu.2.symm.trans hv.2)

theorem unico : LeyUnico := by
  intro P hp c K h
  have hc : c = columnas P := funext fun y => unicoVector (h.fila y) (filaL2 hp y)
  subst c
  refine ⟨rfl,?_⟩
  exact ContinuousLinearMap.ext fun u => unicoVector (h.accion u) ((seccionesL2 hp).accion u)

theorem construccion : LeyConstruccion := by
  intro P hp
  refine ⟨(columnas P,operador hp),seccionesL2 hp,?_⟩
  rintro ⟨c,K⟩ h
  exact Prod.ext (unico hp c K h).1 (unico hp c K h).2

theorem integralAccion : LeyIntegralAccion := by
  intro P hp v f hf
  have he : (fun x => ∫ y, Hfis P y x * f y ∂tab) = imagen P v :=
    funext (fun x => (parL2 hp x f v hf).2.symm)
  rw [he]
  exact (seccionesL2 hp).accion v

theorem bilineal : LeyBilineal := by
  intro P hp f g u v hf hg
  exact (integralClase (integralAccion hp hf) hg).2

theorem formaIntegral : LeyForma := by
  intro P hp f u hf
  have he := (integralClase hf hf).2
  constructor
  · rw [innerₗ_apply,real_inner_self_eq_norm_sq] at he
    exact he
  · rw [map_add,LinearMap.add_apply,he,bilineal hp hf hf]
    rfl

end
end ReinasL2
