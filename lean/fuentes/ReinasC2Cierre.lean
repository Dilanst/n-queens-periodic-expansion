import ReinasC2Cierre.Enlace
import ReinasC2Cierre.Celdas
import ReinasC2Cierre.Axial

/-! Artículo 6. Criterio para la parte de C1 aún pendiente y conexión con E.
Todos los límites se refieren a la misma sucesión de tableros. -/
namespace ReinasC2Cierre
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta ReinasTasas ReinasUnica
open ReinasC2Articulo ReinasC2Cierre.Jacobi ReinasC2Cierre.Primera ReinasC2Cierre.Trazas
open ReinasFibras.Malla (contacto)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3000

/-- Tres sumandos con tasa demostrada. -/
def simples (n : ℕ) : ℝ :=
  -3*(n:ℝ)*directa n - (∑ i, d n i i * baseV n i)/2 + ∑ i, E n i i * baseV n i

/-- El resto con los cuatro signos de la traza de Jacobi. -/
def mixtas (n : ℕ) : ℝ :=
  -(∑ i, E n i i * dA n i) + (∑ i, d n i i * dA n i) +
   tres n (baseV n)/2 - tres n (dA n)/2

theorem retira :
    ∃ x : ℝ, Plano simples x := by
  obtain ⟨a,b,ha,hb⟩ := Celdas.cubiertas
  obtain ⟨c,hc⟩ := Axial.plano
  have ht := ReinasCoste.fc_plano_add
    (ReinasCoste.fc_plano_sub (ReinasCoste.fc_plano_mul (ReinasCoste.fc_plano_const (-1)) ha)
      (ReinasCoste.fc_plano_mul (ReinasCoste.fc_plano_const (1/2)) hb)) hc
  refine ⟨_,cambiaPlano ?_ ht⟩
  filter_upwards with n
  unfold simples E
  ring

theorem juntaTres :
    Primera.trazaUno =ᶠ[atTop] fun n => simples n + mixtas n := by
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  rw [Primera.trazaUno,Jacobi.siete hn hd,simples,mixtas]
  ring

theorem cuatroIff :
    (∃ s : ℝ, Plano mixtas s) ↔ Tendsto contacto atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := retira
  rw [← Primera.comparacionIff,ReinasC2Filas.comparacionIff]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨b,hb⟩ := Trazas.limiteDos
    exact ⟨u+v,b,cambiaPlano juntaTres.symm (ReinasCoste.fc_plano_add hu hv),hb⟩
  · rintro ⟨x,y,hx,_⟩
    have ht : Plano (fun n => simples n + mixtas n) x := cambiaPlano juntaTres hx
    refine ⟨x-u,cambiaPlano ?_ (ReinasCoste.fc_plano_sub ht hu)⟩
    filter_upwards with n
    ring

/-- El resto firmado de la comparación pasa con coeficiente uno al límite
físico. No se presupone que ese resto tenga límite. -/
theorem valorIff (ht : Corte.T) {u v : ℝ} (hb : Segundo.B u v) (r : ℝ) :
    ConcluyeDos predictorCanonico (valorUno+u) (valorDos+v+r) ↔
      Tendsto contacto atTop (𝓝 r) := by
  have hm := (Primera.contactoUno.add (ReinasPuente.limitePlano hb.1)).add
    (limiteFilaDos.add hb.2)
  simp only [zero_add] at hm
  let F := fun n : ℕ => (n:ℝ)*(juntaFis Λlazos 1 n - (valorUno+u)) + juntaFis Λlazos 2 n
  have hs : Tendsto (fun n => F n - contacto n) atTop (𝓝 (valorDos+v)) := by
    apply hm.congr'
    filter_upwards [dosFilas,filasFijas] with n ha hc
    change _ = (n:ℝ)*(junta (estacionarios Efis Lfis bfis) sumaFis 1 n - (valorUno+u)) +
      junta (estacionarios Efis Lfis bfis) sumaFis 2 n - contacto n
    simp only [junta,ha.1,ha.2,hc.1,hc.2]
    ring
  rw [ReinasDiscrepancia.criterioUnido (ReinasC2Filas.enlace ht)]
  change Tendsto F atTop (𝓝 _) ↔ _
  constructor
  · intro h
    have hp := h.sub hs
    rw [add_sub_cancel_left] at hp
    simpa only [sub_sub_cancel] using hp
  · intro h
    simpa only [sub_add_cancel] using hs.add h

/-- Reducción de E en el orden de las filas del certificado. -/
theorem segundo (hi : Inserciones.condicion) (ha : Llegada)
    (hm : ∃ s : ℝ, Plano mixtas s) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos predictorCanonico (valorUno+u) (valorDos+v) :=
  existencia hi ha (cuatroIff.mp hm)

end
end ReinasC2Cierre
