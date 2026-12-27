import ReinasConjunto.CierreC2Meta

namespace ReinasPuente
open Filter ReinasConjunto ReinasFila.Fisico

/-- Los tres coeficientes físicos que aún requieren derivación. -/
def LeyCoefOrigen : Prop :=
  ∀ᶠ n in atTop, Efis.coef 1 n = -(9/2)*M₂fis n ∧
    Lfis.coef 1 n = 0 ∧ Lfis.coef 2 n = 3*M₂fis n

/-- C4 se reduce a estas tres igualdades. -/
def LeyReduccionOrigen : Prop := LeyCoefOrigen → LeyOrigenFilaFisica

end ReinasPuente
