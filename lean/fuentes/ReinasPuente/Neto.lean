import ReinasPuente.Invariante
import ReinasPuente.Tablas
import ReinasDiscrepancia.Unido
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Potencial determinista de la raíz. No requiere las derivadas de los campos. -/
def raizFis (k n : ℕ) := inicial Pfis detFis sumaFis torresB k n
def neto (j n : ℕ) := (n:ℝ)^j * (sumaFis j n - torresB j n)
def sinQ (x y : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)^2 * (raizFis 2 n - predictorFis n - x/n))
    atTop (𝓝 y)

theorem netoAcotado (j : ℕ) :
    ErrorO j (fun n => sumaFis j n - torresB j n) := by
  obtain ⟨c,K,N,hN⟩ := tablasDesde
  obtain ⟨H,hH,h⟩ := acotaRaizDesde c K
  obtain ⟨C,hC⟩ := ReinasCoste.cotaB j H hH
  obtain ⟨M,hM⟩ := eventually_atTop.1 (coincideRaiz raizEnLazos)
  refine ⟨|C| + |torresB j 1|,N+M,by positivity,?_⟩
  intro n hn hp
  have hp' : 0 < (n:ℝ)^j := by positivity
  have ha := hC _ (h n hp (tablaRaiz n) (hN n (by omega) hp))
  change |bLazos tablaRaiz j n| ≤ C * (n:ℝ)^(-(j:ℤ)) at ha
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv] at ha
  change |sumaFis j n - torresB j n| ≤ _
  rw [hM n (by omega) j,add_div,← torresEscala j n hp,abs_mul,abs_of_pos hp',
    mul_div_cancel_left₀ _ hp'.ne']
  exact (abs_sub _ _).trans (add_le_add
    (ha.trans (div_le_div_of_nonneg_right (le_abs_self _) hp'.le)) le_rfl)

theorem colaFis {k J : ℕ} (h : k ≤ J) :
    ErrorO (k+1) (fun n => raizFis J n - raizFis k n) := by
  induction J,h using Nat.le_induction with
  | base =>
    exact ⟨0,0,le_rfl,by intros; simp⟩
  | succ j hj ih =>
    have hm : ErrorO (k+1) (fun n => sumaFis (j+1) n - torresB (j+1) n) := by
      obtain ⟨C,N,hC,hN⟩ := netoAcotado (j+1)
      refine ⟨C,N,hC,?_⟩
      intro n hn hp
      exact (hN n hn hp).trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ (by exact_mod_cast hp : (1:ℝ) ≤ n) (by omega)))
    have s := sumarError ih hm
    have hfg : (fun n => raizFis (j+1) n - raizFis k n) =
        (fun n => (raizFis j n - raizFis k n) + (sumaFis (j+1) n - torresB (j+1) n)) := by
      funext n
      unfold raizFis inicial
      rw [sum_range_succ _ (j+1)]
      ring
    rw [hfg]
    exact s

/-- Se toma el corte grande de la ruta. El coste y la cola se pagan una vez.
El origen que queda al final tiene sólo los grados 0, 1 y 2. -/
theorem transfiereDos (hT : LeyTasasFisicas) (hs : LeySalidaFis Λlazos) :
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
    ErrorO 3 (fun n => Real.log (Q n) - raizFis 2 n) := by
  obtain ⟨lam,cara,fuera,σ,hl,hc,hf,hp,hll⟩ := hT
  obtain ⟨l,c,f,s,hl',hc',hf',h⟩ :=
    objetivoBaseDesdeCampos Λlazos lam cara fuera σ hl hc hf cotaLazos hp hll hs
  obtain ⟨J,hJ⟩ := escogeJ 2 s hl' hc' hf'
  obtain ⟨a,ha,ha',u,hu,hu'⟩ := h J hJ
  obtain ⟨v,hv,hv'⟩ := mallasFirmadasFisicas a ha ha'
  have hw := lt_min hu hv
  obtain ⟨M,hM⟩ := hu' (min u v) hw (min_le_left _ _)
  obtain ⟨N,hN⟩ := hv' (min u v) hw (min_le_right _ _)
  let m := max M N
  have hfis := hM m (le_max_left _ _)
  have hloc := localesTol hfis (firmadas hfis (hN m (le_max_right _ _) Λlazos J))
  have he := ReinasLeyHC2.ingresoDirecto hfis (ReinasLeyHC2.colaTablero hfis hloc)
  have hp₀ := desdeProb (insumos (ReinasMascara.aInsumos (ReinasMascara.entrada he)))
  have hr : RaizDos (fun n => (procesoFisico Λlazos m J n).origen)
      (raizFis 2) (fun _ _ => 0) := by
    obtain ⟨C,L,hC,hL⟩ := colaFis hJ.1
    refine ⟨C,L,hC,?_⟩
    intro n hn hn'
    have e : (procesoFisico Λlazos m J n).origen = raizFis J n :=
      origenFisico Λlazos m J n hn' interfazLazos costeUniversalLazos
    simpa [parcial,e] using hL n hn hn'
  have ht := pasoFisico (ℓ:=raizFis 2) (u:=fun _ _ => 0) hJ hp₀ hr
  refine ⟨ht.1,?_⟩
  simpa [residuoLog,parcial] using ht.2

theorem criterioSinQ (hT : LeyTasasFisicas) (hs : LeySalidaFis Λlazos) (x y : ℝ) :
    ConcluyeDos predictorFis x y ↔ sinQ x y := by
  obtain ⟨hq,C,N,hC,hN⟩ := transfiereDos hT hs
  let u := fun j n : ℕ => if j = 1 then x else
    (n:ℝ)^2 * (raizFis 2 n - predictorFis n - x/n)
  have ht : TransferidaDos predictorFis u := by
    refine ⟨hq,C,N,hC,?_⟩
    intro n hn hp
    have hn' : 0 < (n:ℝ)^2 := by positivity
    change |residuoLog Q predictorFis n - parcial u 2 n| ≤ _
    rw [ReinasMomentos.dosFilasParcial]
    simp only [u,if_pos rfl,if_neg (show (2:ℕ) ≠ 1 by decide),mul_div_cancel_left₀ _ hn'.ne',
      residuoLog]
    have e : Real.log (Q n) - predictorFis n - (x / n + ((raizFis 2 n - predictorFis n) - x / n)) =
        Real.log (Q n) - raizFis 2 n := by ring
    rw [e]
    exact hN n hn hp
  rw [ReinasDiscrepancia.criterioUnido (x:=x) (y:=y) ht]
  simp [sinQ,u]

end
end ReinasPuente
