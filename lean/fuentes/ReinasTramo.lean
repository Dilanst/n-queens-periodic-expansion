import ReinasTramo.Empalme
import ReinasTramo.Cubiertas
import ReinasTramo.EntropiaJ
import ReinasTramo.Cociente
import ReinasTramo.Disco
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000


theorem serieJ : SumaAcotada (centra Efis) := by
  obtain ⟨B,hb,h⟩ := discoJ
  apply centroAcotado campoJ radioDiagPos hb
  filter_upwards [regularEventual,eventually_ge_atTop 128] with n hR hn
  exact ⟨hR.1,h n hn⟩

theorem restoSinConstante {u : CampoRaiz} (h : SumaAcotada (centra u)) (k : ℕ) :
    ErrorO (k+1) (RestoCampo u k) := by
  have he : RestoCampo (centra u) k = RestoCampo u k := funext (centro.1 u k)
  rw [← he]
  exact restoCampo h k

/-- C5 para los campos de la raíz física. -/
theorem c5 : LeyRestosFisicos :=
  ⟨restoSinConstante serieJ 3,restoCampo serieL 4,restoSinConstante serieB 2⟩

/-- Los mismos radios sirven para todos los órdenes fijos. -/
theorem c5K : RestoFirmadoK := restoPorCentro serieJ serieL serieB

theorem conjunto (k : ℕ) (hk : 1 ≤ k) :
    ErrorO (k+1) (RestoCampo (centra unidos) k) := by
  obtain ⟨C,N,hC,h⟩ := c5K k hk
  refine ⟨C,N,hC,?_⟩
  intro n hn hp
  rw [restoUnido k n hp]
  exact h n hn hp

theorem limiteCero : limiteDefecto 0 := by
  have he : ErrorO 3 (fun n => defecto 2 n - parcial (fun _ _ => 0) 2 n) := by
    simpa only [dosFilasParcial,zero_div,add_zero,sub_zero,defecto] using c5K 2 (by decide)
  have hp : Plano (fun _ => 0) 0 := by
    intro ε hε
    exact ⟨0,fun _ _ _ => by simpa using hε.le⟩
  simpa only [limiteDefecto,zero_div,sub_zero] using
    (limiteDos (R:=defecto 2) (u:=fun _ _ => 0) (y:=0) he hp tendsto_const_nhds)

theorem c2PorInventario (ht : LeyTasasFisicas) (hi : LibroFinito)
    (hd : LeyFilasEstacionarias) : ObjetivoFinal :=
  ReinasPuente.c2 ht (salidaPorLibro hi) c5 hd

theorem c2PorLimite (ht : LeyTasasFisicas) (hi : LibroFinito)
    {x y : ℝ} (hf : DiferenciaSegunda x y) :
    ConcluyeDos predictorFis (x + salto 1) (y + salto 2) := by
  simpa only [add_zero] using
    (limiteIff ht (salidaPorLibro hi) hf 0).mpr limiteCero


theorem libro : LibroFinito := by
  intro n hn π t ht z hz hq
  obtain ⟨M,F,hm,hs,hu,hL,hF,hX⟩ := listaFisica hn π t ht z hz hq
  let c : Cub n (vivas π t z) M (n-t) := {
    F := F
    pos := hm
    largo := fun X hx => (hX X hx).1
    celdas := fun X hx => (hX X hx).2.1
    uno := fun X hx => (hX X hx).2.2 }
  have hc : 0 < F.card := by
    rw [← Nat.cast_pos (α:=ℝ),hF]
    exact hq
  refine ⟨M,hm,hs,hu,?_⟩
  rw [← hF]
  exact c.inventario hL hc

/-- B7 incluye la contribución de salidas con cero terminaciones. -/
theorem salidaFisica : LeySalidaFis Λlazos := salidaPorLibro libro

theorem c2Fisico (ht : LeyTasasFisicas) (hd : LeyFilasEstacionarias) :
    ObjetivoFinal := ReinasPuente.c2 ht salidaFisica c5 hd

theorem identifica (ht : LeyTasasFisicas) {x y : ℝ} (hf : DiferenciaSegunda x y) :
    ConcluyeDos predictorFis (x + salto 1) (y + salto 2) := c2PorLimite ht libro hf

theorem transferenciaK (ht : Trayectorias) :
    Transferencia (residuoLog Q predictorFis) filaN :=
  (firmadoIff ht).mpr c5K

theorem expansionK (ht : Trayectorias)
    (hem : Mallas (estacionarios Efis Lfis bfis)) (hd : MallasDiagramas) :
    TodosK := periodica c5K ht hem hd

end
end ReinasTramo
