import ReinasPuente.Suave
import ReinasPuente.Centro
import ReinasPuente.Origen
import ReinasPuente.Malla
import ReinasPuente.TablasX
import ReinasPuente.Diagramas
import ReinasPuente.Transferencia

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Control físico del muestreo. No se impone una tabla imposible de lado uno. -/
theorem tablasRaiz : LeyTablasRaiz := muestreoDesdeExacta tablaDeExacta

/-- Camino detallado para identificar las constantes. -/
theorem c2 (ht : LeyTasasFisicas) (hs : LeySalidaFis Λlazos)
    (hr : LeyRestosFisicos) (hd : LeyFilasEstacionarias) :
    ObjetivoFinal :=
  existenciaFisica ht hs tablasRaiz origenDeReinas hr hd

/-- Camino directo al límite de la raíz. No presupone ninguna descomposición
de los coeficientes ni regularidad separada de las dos primeras filas. -/
theorem c2Directo (ht : LeyTasasFisicas) (hs : LeySalidaFis Λlazos) :
    ObjetivoFinal ↔ ∃ x y : ℝ, sinQ x y := by
  unfold ObjetivoFinal
  exact exists_congr (fun x => exists_congr (fun y => criterioSinQ ht hs x y))

theorem periodica (hr : RestoFirmadoK) (ht : Trayectorias)
    (hem : Mallas (estacionarios Efis Lfis bfis)) (hd : MallasDiagramas) : TodosK :=
  kPorResto origenDeReinas hr ht (mallasDesdeDiagramas hem hd)

/-- Nunca usa el número de soluciones. Cada corte está fijado antes del límite. -/
def SerieDeRaices (c : ℕ → ℤ → ℝ) : Prop :=
  c 0 = (fun _ => 0) ∧ (∀ j : ℕ, 1 ≤ j → ∃ p : ℕ, 0 < p ∧ PeriodoZ (c j) p) ∧
  ∀ k : ℕ, 1 ≤ k → ErrorO (k+1) (fun n =>
    raizFis k n - predictorFis n - parcial (fun j n => c j n) k n)

theorem trasladaError {k : ℕ} {u v p : ℕ → ℝ}
    (h : ErrorO k (fun n => u n - v n)) :
    ErrorO k (fun n => u n - p n) ↔ ErrorO k (fun n => v n - p n) := by
  have aux {a b : ℕ → ℝ} (he : ErrorO k (fun n => a n - b n))
      (hb : ErrorO k (fun n => b n - p n)) : ErrorO k (fun n => a n - p n) := by
    simpa only [sub_add_sub_cancel] using sumarError he hb
  have hs : ErrorO k (fun n => v n - u n) := by
    obtain ⟨C,N,hC,hN⟩ := h
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    change |v n - u n| ≤ _
    rw [abs_sub_comm]
    exact hN n hn hp
  exact ⟨aux hs,aux h⟩

/-- Equivalencia coeficiente por coeficiente. Ninguna malla ni Taylor en la
transferencia. La existencia de una serie para las raíces sigue siendo necesaria. -/
theorem serieIff (ht : Trayectorias) (c : ℕ → ℤ → ℝ) :
    SerieZ (residuoLog Q predictorFis) c ↔ SerieDeRaices c := by
  unfold SerieZ Desarrollo SerieDeRaices
  refine and_congr_right (fun _ => and_congr_right (fun hp => ?_))
  have hn : ∀ j : ℕ, 1 ≤ j → ∃ p : ℕ, 0 < p ∧ Periodo (fun n : ℕ => c j n) p := by
    intro j hj
    obtain ⟨p,hp',h⟩ := hp j hj
    refine ⟨p,hp',fun n => ?_⟩
    simpa only [Nat.cast_add] using h n
  rw [and_iff_right hn]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have h := (transfiereK ht).2 k hk
  have he : ErrorO (k+1) (fun n => residuoLog Q predictorFis n -
      (raizFis k n - predictorFis n)) := by
    simpa only [residuoLog,sub_sub_sub_cancel_right] using h
  exact trasladaError he (p:=fun n => parcial (fun j n => c j n) k n)

/-- Los tres restos se conservan con sus signos incluso si por separado son grandes. -/
def defecto (k n : ℕ) : ℝ :=
  -(n:ℝ)*RestoCampo Efis (k+1) n - (n:ℝ)^2*RestoCampo Lfis (k+2) n + RestoCampo bfis k n

theorem identidadDefecto : ∀ᶠ n in atTop, ∀ k : ℕ,
    raizFis k n - predictorFis n - parcial filaN k n =
      defecto k n + residuoStirling principalExacto coefStirling k n := by
  have h : IdentidadesOrigen detFis M₂fis fisN fondoN Efis Lfis :=
    arranque (arranqueFila (T:=Tfis Λlazos) (T₀:=torresLazos) costeN origenDeReinas)
  filter_upwards [h,eventually_ge_atTop 1] with n hn hp
  intro k
  obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩ := hn
  have ha := cancelacionRaiz Pfis detFis principalExacto coefStirling
    (estacionarios Efis Lfis bfis) fisN fondoN k n hp
    (fun i _ => (normalizacion (i+1) n (Nat.succ_pos _) hp).1)
  have he : principal Pfis detFis principalExacto fisN fondoN n - predictorFis n -
      parcial (estacionarios Efis Lfis bfis) k n = defecto k n :=
    exactaOrigen bfis k n (by exact_mod_cast hp) hd h0 h1 h2 h3 h4 h5
  unfold raizFis filaN
  rw [← invariante k n]
  linear_combination ha + he

theorem precioDefecto {k : ℕ} (hk : 1 ≤ k)
    (ht : ErrorO (k+1) (fun n => Real.log (Q n) - raizFis k n)) :
    ErrorO (k+1) (fun n => (residuoLog Q predictorFis n - parcial filaN k n) - defecto k n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 identidadDefecto
  obtain ⟨C,N,hC,hN⟩ := sumarError ht (stirlingPi k hk)
  refine ⟨C,M+N,hC,?_⟩
  intro n hn hp
  have e : residuoLog Q predictorFis n - parcial filaN k n - defecto k n =
      (Real.log (Q n) - raizFis k n) + residuoStirling principalExacto coefStirling k n := by
    unfold residuoLog
    linear_combination hM n (by omega) k
  dsimp only
  rw [e]
  exact hN n (by omega) hp

theorem firmadoIff (ht : Trayectorias) :
    Transferencia (residuoLog Q predictorFis) filaN ↔ RestoFirmadoK := by
  unfold Transferencia RestoFirmadoK
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have h := precioDefecto hk ((transfiereK ht).2 k hk)
  simpa only [sub_zero,defecto] using (trasladaError (p:=fun _ => 0) h)

def limiteDefecto (z : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)^2 * defecto 2 n) atTop (𝓝 z)

/-- El segundo coeficiente puede desplazarse en z. El criterio no fuerza z = 0. -/
theorem limiteIff (ht : LeyTasasFisicas) (hs : LeySalidaFis Λlazos)
    {x y : ℝ} (hf : DiferenciaSegunda x y) (z : ℝ) :
    ConcluyeDos predictorFis (x + salto 1) (y + salto 2 + z) ↔ limiteDefecto z := by
  let a := fun j n : ℕ => if j = 2 then filaN 2 n + (n:ℝ)^2 * defecto 2 n else filaN j n
  obtain ⟨hq,hr⟩ := transfiereDos ht hs
  obtain ⟨C,N,hC,hN⟩ := precioDefecto (k:=2) (by decide) hr
  have ht' : TransferidaDos predictorFis a := by
    refine ⟨hq,C,N,hC,?_⟩
    intro n hn hp
    have hp' : 0 < (n:ℝ)^2 := by positivity
    have e : parcial a 2 n = parcial filaN 2 n + defecto 2 n := by
      rw [ReinasMomentos.dosFilasParcial,ReinasMomentos.dosFilasParcial]
      simp only [a,if_pos rfl,if_neg (show (1:ℕ) ≠ 2 by decide),add_div,
        mul_div_cancel_left₀ _ hp'.ne',add_assoc]
    dsimp only
    rw [e,← sub_sub]
    exact hN n hn hp
  rw [ReinasDiscrepancia.criterioUnido ht']
  let u := fun n : ℕ => (n:ℝ) * (juntaFis Λlazos 1 n - x) + juntaFis Λlazos 2 n + salto 2
  have hu : Tendsto u atTop (𝓝 (y + salto 2)) := by
    unfold DiferenciaSegunda at hf
    exact hf.add_const (salto 2)
  have he : (fun n : ℕ => (n:ℝ) * (a 1 n - (x + salto 1)) + a 2 n) =ᶠ[atTop]
      (fun n : ℕ => u n + (n:ℝ)^2 * defecto 2 n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [a,u,if_pos rfl,if_neg (show (1:ℕ) ≠ 2 by decide),
      (normalizacion 1 n (by decide) hn).2,(normalizacion 2 n (by decide) hn).2]
    ring
  rw [tendsto_congr' he]
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using h.sub hu
  · intro h
    exact hu.add h

theorem c2Firmado (ht : LeyTasasFisicas) (hs : LeySalidaFis Λlazos)
    (hd : LeyFilasEstacionarias) (hz : ∃ z, limiteDefecto z) : ObjetivoFinal := by
  obtain ⟨x,y,h⟩ := limiteConjunto tablasRaiz raizEnLazos hd
  obtain ⟨z,hz⟩ := hz
  exact ⟨x + salto 1,y + salto 2 + z,(limiteIff ht hs (x:=x) (y:=y) h z).mpr hz⟩

end
end ReinasPuente
