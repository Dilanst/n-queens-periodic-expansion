import ReinasOperador.EnunciadosEnlaceEnergia
import ReinasOperador.Energia

namespace ReinasOperador

theorem datosEnergia : LeyDatosEnergia := by
  intro E Ω Λ _ _ _ _ P c K R μ ν p h α β hL hα hβ hp hh hx
  exact ⟨brechaPos hα hβ, coercivaEnergia K μ ν hα hβ hp hh hx,
    hL.adj, hL.resta, hL.fila, hL.accion, hL.integrable, hL.par⟩

/-- El paso al límite requiere solo una aproximación superior de la energía.
El término ortogonal entra con coeficiente uno, mayor o igual a la brecha. -/
theorem energiaPaso {α β S Q ε : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (x : AproximaEnergia α β S Q ε) : brechaEnergia α β * S ≤ Q + ε := by
  have hinD (i : Fin x.n) : Function.Injective (x.D i) := by
    intro j k hjk
    have he := congrArg Fin.val hjk
    rw [x.etiquetaD, x.etiquetaD] at he
    exact Fin.ext (by omega)
  have hinA (i : Fin x.n) : Function.Injective (x.A i) := by
    intro j k hjk
    have he := congrArg Fin.val hjk
    rw [x.etiquetaA, x.etiquetaA] at he
    exact Fin.ext (by omega)
  have hn : 0 < (x.n : ℝ) := by exact_mod_cast x.hn
  have he := energiaDeCorte (s := 1 / (x.n : ℝ)) (by positivity)
    (one_div_mul_cancel hn.ne') hinD hinA hα hβ x.hp x.hd x.ha x.corte
  have h1 : brechaEnergia α β ≤ 1 := min_le_left _ _
  linarith only [he, mul_le_mul_of_nonneg_right h1 x.positivo, x.error]

theorem datosTableros : LeyDatosTableros := by
  intro E _ _ P c K R α β hL hα hβ hx
  refine ⟨brechaPos hα hβ, ?_, hL.adj, hL.resta, hL.fila, hL.accion, hL.integrable, hL.par⟩
  intro u
  by_contra! h
  let ε := (brechaEnergia α β * ‖u‖^2 - innerₗ E (u + K u) u) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨x⟩ := hx u ε hε
  have he := energiaPaso hα hβ x
  unfold ε at he
  linarith only [he, h]

end ReinasOperador
