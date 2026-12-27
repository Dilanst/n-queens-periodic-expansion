import ReinasConjunto.CierreC2Meta

namespace ReinasPuente
open Finset ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia
open ReinasConjunto ReinasCoste ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Primera mitad de C3. Una sola pareja de constantes para todos los
tamaños desde un umbral. No presupone el muestreo o(1/n). -/
def LeyTablasDesdeRaiz : Prop :=
  ∃ c K : ℝ, TablasDesde c K tablaRaiz

/-- Margen de una línea de la raíz, con su vacante oblicua si corresponde. -/
def LeyMargenRaiz : Prop :=
  ∀ {n : ℕ}, (∃ q, EsPunto n (raiz n) 0 q) → ∀ j ∈ raiz n,
    (∑ e : Fin n × Fin n, if j ∈ cuatro e.1 e.2 then
      masaPoisson n (raiz n) (cuatro e.1 e.2) else 0) +
      (if 2*n ≤ j then masaPoisson n (raiz n) {j} else 0) = 1

/-- Se comparan las masas con las del perfil de Bethe antes de pasar al límite. -/
def LeyCotasPoisson : Prop :=
  ∃ a M u : ℝ, 0 < a ∧ 0 < u ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    (∃ q, EsPunto n (raiz n) 0 q) ∧
    (∀ i j : Fin n, a ≤ tablaRaiz n i j ∧ tablaRaiz n i j ≤ M) ∧
    (∀ j ∈ raiz n, 2*n ≤ j → u ≤ masaPoisson n (raiz n) {j})

end
end ReinasPuente
