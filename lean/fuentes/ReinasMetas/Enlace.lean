import ReinasDiscos

namespace ReinasMetas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasTasas ReinasInserta ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasDiscos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000

/-- La transferencia con las tasas conjuntas da un error absoluto de orden tres
    respecto de las dos filas que todavía dependen del tamaño. -/
theorem traslado (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    TransferidaDos predictorFis filaN := by
  obtain ⟨hp,he⟩ := transfiereDos (conLasMismasTasas hf hl) salidaFisica
  have h := precioDefecto (k:=2) (by decide) he
  have hm : ErrorO 3 (fun n => defecto 2 n - (0:ℝ)) := by
    simpa only [sub_zero,defecto] using c5K 2 (by decide)
  have h' := (trasladaError (p:=fun _ => 0) h).mpr hm
  exact ⟨hp,by simpa only [sub_zero] using h'⟩

theorem equivalenciaFisica (hf : FilaCuarta 3) (hl : LlegaTres 2) (x y : ℝ) :
    ConcluyeDos predictorFis (x + ReinasPuente.salto 1) (y + ReinasPuente.salto 2) ↔ DiferenciaSegunda x y := by
  rw [ReinasDiscrepancia.criterioUnido (traslado hf hl)]
  have he : (fun n : ℕ => (n:ℝ)*(filaN 1 n - (x + ReinasPuente.salto 1)) + filaN 2 n) =ᶠ[atTop]
      (fun n => ((n:ℝ)*(juntaFis Λlazos 1 n - x) + juntaFis Λlazos 2 n) + ReinasPuente.salto 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(ReinasPuente.normalizacion 1 n (by decide) hn).2,(ReinasPuente.normalizacion 2 n (by decide) hn).2]
    ring
  unfold DiferenciaSegunda
  rw [tendsto_congr' he]
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub_const (ReinasPuente.salto 2)
  · exact fun h => h.add_const (ReinasPuente.salto 2)

/-- Se mantiene la misma ordenada en todos los cambios de malla. -/
theorem afines (a b : ℝ) :
    Afin (costeLocal + a) b ↔ Tendsto (juntaReducida a) atTop (𝓝 b) := by
  unfold Afin
  rw [← reducidoIff a b,← conjuntoIff,← mismosCoeficientesV]
  have ht : Tendsto (fun n => sumaM n - comunJ nucleoComun.J n) atTop (𝓝 0) := by
    apply errorComun.congr'
    filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
    rw [sumaPorPares hn hd]
  constructor
  · intro h
    have u := h.sub ht
    rw [sub_zero] at u
    exact u.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have u := ht.add h
    rw [zero_add] at u
    exact u.congr' (Eventually.of_forall (by intro n; ring))

/-- Las dos constantes del desplazamiento proceden del mismo testigo de
    la suma de lazos en la raíz. -/
def primero (a : ℝ) : ℝ := costeLocal + a + desplaza.choose + ReinasPuente.salto 1
def segundo (b : ℝ) : ℝ := b + desplaza.choose_spec.choose + ReinasPuente.salto 2

theorem c2ConjuntoIff (hf : FilaCuarta 3) (hl : LlegaTres 2) (a b : ℝ) :
    ConcluyeDos predictorFis (primero a) (segundo b) ↔
      Tendsto (juntaReducida a) atTop (𝓝 b) := by
  unfold primero segundo
  rw [equivalenciaFisica hf hl,← desplaza.choose_spec.choose_spec,afines]

/-- El criterio conjunto es también necesario. -/
theorem metaIff (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ a b : ℝ, Tendsto (juntaReducida a) atTop (𝓝 b) := by
  constructor
  · rintro ⟨x,y,h⟩
    let a := x - ReinasPuente.salto 1 - desplaza.choose - costeLocal
    let b := y - ReinasPuente.salto 2 - desplaza.choose_spec.choose
    refine ⟨a,b,(c2ConjuntoIff hf hl a b).mp ?_⟩
    rwa [show primero a = x by unfold primero a;ring,
      show segundo b = y by unfold segundo b;ring]
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,(c2ConjuntoIff hf hl a b).mpr h⟩

end
end ReinasMetas
