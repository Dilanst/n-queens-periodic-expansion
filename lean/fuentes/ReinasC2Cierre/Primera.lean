import ReinasC2Cierre.Trazas

/-! Apéndice C. La traza de primer orden se separa de la segunda en la
misma malla. El límite de la traza y el defecto firmado son físicos. -/
namespace ReinasC2Cierre.Primera
open ReinasFirmada.Doble ReinasFibras.Malla ReinasC2Filas.Perfil
open ReinasC2Cierre.Trazas
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400

def valorUno : ℝ := costeLocal + ReinasRefina.Cierre.principal

def trazaUno (n : ℕ) : ℝ := (normalUno n).trace / 2

theorem retiraSegunda :
    Tendsto (fun n : ℕ => segundaBase n - estaticaDos n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := ReinasC2Conjunto.Malla.tasaBase
  have ht : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hC,eventually_ge_atTop 128,detFisPos] with n hc hn hd
  rw [Real.norm_eq_abs,filaFisica hn hd]
  simpa only [sub_zero] using hc

/-- Separación de las dos respuestas sin hipótesis de llegada o de inserción. -/
theorem contactoUno :
    Tendsto (fun n : ℕ => (n:ℝ)*(estaticaUno n - valorUno) - contacto n)
      atTop (𝓝 0) := by
  have ht := (((((ReinasMetas.restaMalla.add ReinasDoble.Reduccion.resto).add
    ReinasFirmada.Doble.pasos).add planoEstricto).add
    ReinasFibras.Malla.sustituye).add retiraSegunda)
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [sumaM,valorUno,reunida,interiorSolo,respuestaInterior,soporteReunido,dif_pos hn,
    usaPlano fisicoIntegradoC,seriePlana,ReinasFibras.Malla.conjunto]
  ring

/-- La traza normalizada tiene la misma corrección que la fila entera. -/
theorem trazaFirmada {a : ℝ} (ha : ReinasExistencia.Plano localUno a) :
    Tendsto (fun n : ℕ => (n:ℝ)*(trazaUno n - (valorUno-a)) - contacto n)
      atTop (𝓝 0) := by
  have h := contactoUno.sub ((ReinasCoste.fc_plano_iff _ _).mp ha)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [separaUno] with n hn
  rw [hn,trazaUno]
  ring

theorem acotada {u : ℕ → ℝ} {s : ℝ}
    (hu : Tendsto (fun n : ℕ => (n:ℝ)*(u n - s) - contacto n) atTop (𝓝 0)) :
    ReinasC2Conjunto.Malla.Tasa u s := by
  obtain ⟨B,_,hB⟩ := ReinasC2Paso.Exterior.acotaContacto
  refine ⟨1+B,?_⟩
  filter_upwards [hB,hu.eventually (Metric.ball_mem_nhds _ one_pos),
    eventually_gt_atTop 0] with n hb he hn
  rw [Real.dist_eq,sub_zero] at he
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hp,mul_comm]
  have hab : (n:ℝ)*|u n - s| = |(n:ℝ)*(u n - s)| := by rw [abs_mul,abs_of_pos hp]
  rw [hab]
  have h := abs_add_le ((n:ℝ)*(u n - s) - contacto n) (contacto n)
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add he.le hb)

/-- Se obtiene O(1/n) sin suponer la cancelación de la pared. -/
theorem tasaUno : ReinasC2Conjunto.Malla.Tasa estaticaUno valorUno :=
  acotada contactoUno

theorem limiteTasa {u : ℕ → ℝ} {s : ℝ} (h : ReinasC2Conjunto.Malla.Tasa u s) :
    Tendsto u atTop (𝓝 s) := by
  obtain ⟨C,hC⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hC) ht

theorem ambasTrazas :
    ∃ s t : ℝ, ReinasC2Conjunto.Malla.Tasa trazaUno s ∧
      Tendsto trazaUno atTop (𝓝 s) ∧ Tendsto trazaDos atTop (𝓝 t) := by
  obtain ⟨a,ha⟩ := accionPlana
  obtain ⟨b,hb⟩ := limiteDos
  have h := acotada (trazaFirmada ha)
  exact ⟨valorUno-a,b,h,limiteTasa h,hb⟩

theorem criterio :
    ReinasC2Articulo.Comparacion valorUno valorDos ↔ Tendsto contacto atTop (𝓝 0) := by
  constructor
  · intro h
    exact (mismaMeta contactoUno).mp ((ReinasCoste.fc_plano_iff _ _).mp h.1)
  · intro h
    exact ⟨(ReinasCoste.fc_plano_iff _ _).mpr ((mismaMeta contactoUno).mpr h),limiteFilaDos⟩

theorem necesaria {a b : ℝ} (h : ReinasC2Articulo.Comparacion a b) :
    a = valorUno ∧ b = valorDos ∧ Tendsto contacto atTop (𝓝 0) := by
  have hp := (ReinasCoste.fc_plano_iff _ _).mp h.1
  have ha : ReinasC2Conjunto.Malla.Tasa estaticaUno a := by
    refine ⟨1,?_⟩
    filter_upwards [hp.eventually (Metric.ball_mem_nhds _ one_pos),
      eventually_gt_atTop 0] with n he hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hn'] at he
    rw [le_div_iff₀ hn',mul_comm]
    exact he.le
  have h₁ := tendsto_nhds_unique (limiteTasa ha) (limiteTasa tasaUno)
  have h₂ := tendsto_nhds_unique h.2 limiteFilaDos
  refine ⟨h₁,h₂,criterio.mp ?_⟩
  rw [← h₁,← h₂]
  exact h

theorem comparacionIff :
    (∃ a b : ℝ, ReinasC2Articulo.Comparacion a b) ↔ Tendsto contacto atTop (𝓝 0) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact (necesaria h).2.2
  · exact fun h => ⟨_,_,criterio.mpr h⟩

end
end ReinasC2Cierre.Primera
