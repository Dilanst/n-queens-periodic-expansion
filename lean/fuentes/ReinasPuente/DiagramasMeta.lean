import ReinasConjunto.CierreC2Meta

namespace ReinasPuente
open ReinasConjunto ReinasExistencia ReinasFila.Fisico ReinasEnergia

/-- Hipótesis local de malla. Cada diagrama conexo y válido de coste positivo
tiene su propio corte a cada precisión, con sus propios periodos y umbrales.
No se presupone la expansión de los productos de las marcas ni de 𝓑. -/
def MallasDiagramas : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ D : ReinasCoste.Diagrama,
    D.Valido → D.Conexo → D.coste = j →
    ∀ p : ℕ, ∃ a, Corte (fun n => (n:ℝ)^j * ReinasCoste.valor (Tfis Λlazos n) D) a p

/-- Objetivo del puente de mallas para todo grado positivo. -/
def LeyMallasDesdeDiagramas : Prop :=
  Mallas (estacionarios Efis Lfis bfis) → MallasDiagramas → Mallas (juntaFis Λlazos)

end ReinasPuente
