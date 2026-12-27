import ReinasFormulas.FilasMA

/-! # Los chorros de las masas de la raíz son tablas muestreadas

La inducción de `ReinasTercero/Filas3C`, con las clases muestreadas: T' = fuente − respuesta · lectura(w), y w
resuelve la ecuación lineal. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasTramo ReinasConjunto
open ReinasComponentes (atomoCeldaV sumaCeldasV tablaCeldaV)
open ReinasC2Cierre.Celdas (clave familia esLinea cuatroFamilias)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {r n : ℕ}

section Chorros
variable (h : fi_Ch fp_tablas r fi_T)
include h

theorem fp_ChU : fi_Ch fp_tablas r fun n e t => t*fi_T n e t := fi_Ch.t.por h

theorem fp_ChCuatro : fi_Ch fp_tablas r fun n e t => 1/(1-4*(t*fi_T n e t)) :=
  ((fp_ChU h).escala 4).inversa fi_ceroU

theorem fp_ChS : fi_Ch fp_tablas r fi_S := ((h.por h).por (fp_ChCuatro h)).escala 3

theorem fp_ChG : fi_Ch fp_tablas r fi_G :=
  (h.por ((fi_Ch.cte (fp_tablas.cte 1)).menos (fp_ChU h))).por (fp_ChCuatro h)

theorem fp_ChI : fi_Ch fp_tablas r fi_I := (fp_ChG h).menos h

theorem fp_ChD (hM : LeyMargenMuestra) : fi_Ch fp_lineas r fi_D := (fp_ChI h).fp_margen hM

theorem fp_ChF (hM : LeyMargenMuestra) : fi_Ch fp_lineas r fi_F := (fp_ChS h).fp_margen hM

end Chorros

/-- La respuesta de las líneas tiene tantos chorros muestreados como las masas. -/
theorem fp_ChW (hM : LeyMargenMuestra) (hI : LeyRespuestaMuestra)
    (h : fi_Ch fp_tablas r fi_T) : fi_Ch fp_lineas r fi_w := by
  refine fp_resuelve hM hI (Eventually.of_forall fun n e => fi_inicioG e)
    (Eventually.of_forall fun n l => fi_inicioD l) r (fp_ChG h) (fp_ChD h hM) (fp_ChF h hM)
    (fi_anW leyMargen) ?_
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd using fi_ecuacionW hn hd

/-- Los chorros de las masas normalizadas son tablas muestreadas, de todo orden. -/
theorem fp_todos (hM : LeyMargenMuestra) (hI : LeyRespuestaMuestra) (hR : LeyRaizMuestra) (r : ℕ) :
    fi_Ch fp_tablas r fi_T := by
  induction r with
  | zero => exact fi_Ch.nada fi_anT
  | succ r ih =>
    refine fi_Ch.sube fi_anT ?_ ?_ ((fp_ChS ih).menos ((fp_ChG ih).por
      (fi_Ch.suma univ fun F _ => (fp_ChW hM hI ih).fp_lee F)))
    · exact fp_tablas.desde (u := fun n e => tablaRaiz n e.1 e.2) hR
        (Eventually.of_forall fun n e => fi_inicioT e)
    · filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd e
      exact (fi_ecuacionT hn hd).mono fun t h => h e

end
end ReinasTercero
