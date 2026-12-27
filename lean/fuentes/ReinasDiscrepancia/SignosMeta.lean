import ReinasDiscrepancia.Cuarta
import ReinasDiscrepancia.BalanceIIMeta

namespace ReinasDiscrepancia
open ReinasEstabilidad Finset
noncomputable section

/-- El signo de un patrón depende de la paridad del número de esquinas. -/
def signo (T : Patron) : ℝ := (-1 : ℝ)^T.card

def LeySumaSignos : Prop := (∑ T : Patron, signo T) = 0

/-- La suma alternada sólo detecta las diferencias respecto a un centro común. -/
def LeyCotaSignos : Prop :=
  ∀ (valor : Patron → ℝ) (centro : ℝ),
    |∑ T, signo T * valor T| ≤ ∑ T, |valor T - centro|

/-- El presupuesto para la traza incluye una vez el error de aproximación
y una vez por patrón el error uniforme de comparación. -/
def LeyTrazaSignos : Prop :=
  ∀ {n t m : ℕ} {D : DatosTC n} {π : OrdenFila n} {z : Posicion n}
    {E : Fin m → Fin m → ℝ} {valor : Patron → ℝ} {centro w δ e r : ℝ},
    |cuatroTraza E - ∑ T, signo T * valor T| ≤ e →
    (∀ T, |valor T - centro| ≤ w * parcela D π t z T + δ) →
    0 ≤ w → e + w * comun D π t z + 16 * δ ≤ r^4 → cuatroTraza E ≤ r^4

end
end ReinasDiscrepancia
