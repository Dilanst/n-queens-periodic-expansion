import ReinasPuente.CentroMeta
import ReinasPuente.Periodica
import ReinasDiscrepancia.Unido
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

theorem sumaCentro (u : CampoRaiz) (k n : ℕ) :
    sumaMalla (centra u).coef k n = sumaMalla u.coef k n - u.coef 0 n := by
  induction k with
  | zero => simp [sumaMalla,centra]
  | succ k ih =>
    unfold sumaMalla at *
    simp only [sum_range_succ _ (k+1)]
    rw [ih]
    simp [centra]
    ring

theorem centro : LeyCentro := by
  constructor
  · intro u k n
    rw [RestoCampo,sumaCentro,RestoCampo]
    change (u.valor n - u.coef 0 n) - _ = _
    ring
  · funext n
    simp [predictorFis,logPredictor,centra]
    ring

theorem desdeFirmado (ho : LeyOrigenFilaFisica) (k : ℕ)
    (hr : ErrorO (k+1) (fun n =>
      -(n:ℝ) * RestoCampo Efis (k+1) n - (n:ℝ)^2 * RestoCampo Lfis (k+2) n + RestoCampo bfis k n)) :
    ErrorO (k+1) (fun n => principal Pfis detFis principalExacto fisN fondoN n -
      predictorFis n - parcial (estacionarios Efis Lfis bfis) k n) := by
  have h : IdentidadesOrigen detFis M₂fis fisN fondoN Efis Lfis :=
    arranque (arranqueFila (T:=Tfis Λlazos) (T₀:=torresLazos) costeN ho)
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  obtain ⟨C,N,hC,hN⟩ := hr
  refine ⟨C,M+N,hC,?_⟩
  intro n hn hp
  obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩ := hM n (by omega)
  change |principal Pfis detFis principalExacto fisN fondoN n -
      logPredictor Pfis detFis Efis Lfis bfis n - _| ≤ _
  rw [exactaOrigen bfis k n (by exact_mod_cast hp) hd h0 h1 h2 h3 h4 h5]
  exact hN n (by omega) hp

theorem kPorResto : LeyKPorResto := by
  intro ho hr ht hm
  obtain ⟨a,ρ,m,h⟩ := ht
  have hM := mallasN hm
  have hi : NormalizacionRaiz (motorReal a ρ m) Pfis detFis fisN fondoN := by
    intro J _
    exact ⟨1,fun n _ hn => ⟨inicioN (m J) J n hn,
      fun i _ => (normalizacion (i+1) n (Nat.succ_pos _) hn).1⟩⟩
  have ha : OrdenRaiz (motorReal a ρ m) predictorFis filaN :=
    raizOperador (motorReal a ρ m) Pfis detFis principalExacto coefStirling
      predictorFis (estacionarios Efis Lfis bfis) fisN fondoN hi stirlingPi
      (fun k hk => desdeFirmado ho k (hr k hk))
  obtain ⟨_,hq,tr⟩ := OrdenTransferencia _ _ _ ha h hM
  exact ⟨hq,tr,trianguloZ _ _ tr hM⟩

theorem restoPorCentro (hE : SumaAcotada (centra Efis)) (hL : SumaAcotada Lfis)
    (hb : SumaAcotada (centra bfis)) : RestoFirmadoK := by
  intro k _
  obtain ⟨X,N,hx,hX⟩ := restoCampo hE (k+1)
  obtain ⟨Y,M,hy,hY⟩ := restoCampo hL (k+2)
  obtain ⟨Z,W,hz,hZ⟩ := restoCampo hb k
  refine ⟨X+Y+Z,N+M+W,by positivity,?_⟩
  intro n hn hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  have a := hX n (by omega) hp
  have b := hY n (by omega) hp
  have c := hZ n (by omega) hp
  rw [centro.1] at a c
  dsimp only
  rw [add_div,add_div]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) c)
  · rw [abs_mul,abs_neg,abs_of_pos hn']
    apply (mul_le_mul_of_nonneg_left a hn'.le).trans
    rw [pow_succ _ (k+1)]
    apply le_of_eq
    field_simp
    ring
  · rw [abs_mul,abs_of_pos (pow_pos hn' _)]
    apply (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans
    rw [show k+2+1 = k+1+2 by omega,pow_add]
    apply le_of_eq
    field_simp
    ring

theorem kPorCentro : LeyKPorCentro := fun ho hE hL hb =>
  kPorResto ho (restoPorCentro hE hL hb)

theorem coincide : LeyCoincide := by
  intro h x y
  have hT : TransferidaDos predictorFis filaN := ⟨h.1,h.2.1 2 (by decide)⟩
  rw [ReinasDiscrepancia.criterioUnido hT]
  have eq : (fun n : ℕ => (n:ℝ) * (filaN 1 n - (x + salto 1)) + filaN 2 n) =ᶠ[atTop]
      (fun n : ℕ => (n:ℝ) * (juntaFis Λlazos 1 n - x) + juntaFis Λlazos 2 n + salto 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(normalizacion 1 n (by decide) hn).2,(normalizacion 2 n (by decide) hn).2]
    ring
  rw [tendsto_congr' eq]
  constructor
  · intro h
    unfold DiferenciaSegunda at h
    exact h.add_const (salto 2)
  · intro ht
    unfold DiferenciaSegunda
    simpa only [add_sub_cancel_right] using ht.sub_const (salto 2)

end
end ReinasPuente
