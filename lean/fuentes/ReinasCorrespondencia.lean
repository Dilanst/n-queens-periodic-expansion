import ReinasCorrespondencia.Llegada
import ReinasCorrespondencia.Geometria
import ReinasCorrespondencia.Uniforme
import ReinasCorrespondencia.Traza
import ReinasCorrespondencia.Cruces
import ReinasCorrespondencia.Margenes
import ReinasCorrespondencia.Escala
import ReinasCorrespondencia.Comun

namespace ReinasCorrespondencia
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000

/-- Se escoge un mismo núcleo para los dos órdenes de respuesta. -/
def testigoComun := criterioComun
def nucleoComun := testigoComun.choose_spec.choose

def AfinComun : Prop :=
  ∃ a b : ℝ, Tendsto (fun n : ℕ => comunJ nucleoComun.J n - n*a) atTop (𝓝 b)

theorem identificacionComun : nucleoFisicoJ testigoComun.choose nucleoComun :=
  testigoComun.choose_spec.choose_spec.1

theorem errorComun :
    Tendsto (fun n => sumaPares n - comunJ nucleoComun.J n) atTop (𝓝 0) :=
  testigoComun.choose_spec.choose_spec.2.1

theorem afinComunIff : MallaPares ↔ AfinComun := testigoComun.choose_spec.choose_spec.2.2

/-- Las tres hipótesis son todavía obligaciones matemáticas.
    Las constantes del radio y de transferencia se eligen una vez por régimen. -/
theorem c2PorCorrespondencia (hf : ExteriorCampos) (hi : InteriorCampos)
    (hm : AfinComun) : ReinasFila.Fisico.ObjetivoFinal :=
  c2PorExtraccion (preparaExterior hf) (preparaInterior hi)
    (afinIff.mp (afinComunIff.mpr hm))

end
end ReinasCorrespondencia
