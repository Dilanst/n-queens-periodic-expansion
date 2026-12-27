import ReinasL2.EnunciadosClases

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia

/-- Variación cuadrática de las columnas dentro de una hoja. -/
def LeyVariacionColumnas : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M : ℝ}, ControlH P M →
    ∀ (i : Fin 6) (s t : ℝ), Dom i s → Dom i t →
    ‖columnas P (i,t) - columnas P (i,s)‖^2 ≤ 780 * M^2 * |t-s|

/-- El control de las columnas se transmite al representante puntual. -/
def LeyVariacionImagen : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M : ℝ}, ControlH P M →
    ∀ (v : Espacio) (i : Fin 6) (s t : ℝ), Dom i s → Dom i t →
    |imagen P v (i,t) - imagen P v (i,s)|^2 ≤ 780 * M^2 * |t-s| * ‖v‖^2

end ReinasL2
