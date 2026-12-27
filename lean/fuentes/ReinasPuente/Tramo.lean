import ReinasPuente
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
set_option maxHeartbeats 2400000

def tramo (F : ℝ → ℝ) (r : ℕ) (h t : ℝ) : ℝ :=
  ReinasTaylor.poli (fun i => iteratedDeriv i F) 0 r t h

def punta (F : ℝ → ℝ) (r : ℕ) (h t : ℝ) : ℝ :=
  iteratedDeriv (r+1) F t * (h-t)^r / (r.factorial:ℝ)

def Cadena (F : ℝ → ℝ) (r : ℕ) (t : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ r → HasDerivAt (iteratedDeriv i F) (iteratedDeriv (i+1) F t) t

theorem derivadaTramo {F : ℝ → ℝ} {r : ℕ} {t : ℝ} (h : ℝ) (hc : Cadena F r t) :
    HasDerivAt (tramo F r h) (punta F r h t) t := by
  induction r with
  | zero =>
    have eq : tramo F 0 h = F := by
      funext y
      simp [tramo,ReinasTaylor.poli]
    rw [eq]
    simpa [punta] using hc 0 le_rfl
  | succ r ih =>
    have a := ih (fun i hi => hc i (by omega))
    have b := ((hc (r+1) le_rfl).mul (monomial_has_deriv_aux t h r)).div_const
      ((r+1).factorial:ℝ)
    have eq : tramo F (r+1) h = fun y =>
        tramo F r h y + iteratedDeriv (r+1) F y * (h-y)^(r+1) / ((r+1).factorial:ℝ) := by
      funext y
      simp only [tramo,ReinasTaylor.poli,sum_range_succ _ (r+1),Nat.zero_add]
    rw [eq]
    apply (a.add b).congr_deriv
    simp only [punta,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    <;> ring

theorem restaTramo (F : ℕ → ℝ → ℝ) (r n : ℕ) :
    tramo (F n) r (1/n) (1/n) - tramo (F n) r (1/n) 0 = RestoCampo (campoDe F) r n := by
  unfold tramo RestoCampo
  rw [ReinasTaylor.poliInicio]
  simp only [ReinasTaylor.poli,campoDe,sumaMalla,Nat.zero_add,iteratedDeriv_zero,sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [div_pow,one_pow]
  ring

def hPaso (n : ℕ) : ℝ := 1/n

def CadenaFisica (k n : ℕ) : Prop :=
  ∀ t ∈ Set.Icc 0 (hPaso n), Cadena (campoJ n) (k+1) t ∧
    Cadena (campoL n) (k+2) t ∧ Cadena (campoB n) k t

def sumaTramo (k n : ℕ) (t : ℝ) : ℝ :=
  -(n:ℝ)*tramo (campoJ n) (k+1) (hPaso n) t -
   (n:ℝ)^2*tramo (campoL n) (k+2) (hPaso n) t +
   tramo (campoB n) k (hPaso n) t

def pendiente (k n : ℕ) (t : ℝ) : ℝ :=
  -(n:ℝ)*punta (campoJ n) (k+1) (hPaso n) t -
   (n:ℝ)^2*punta (campoL n) (k+2) (hPaso n) t +
   punta (campoB n) k (hPaso n) t

theorem puntoComun {k n : ℕ} (hn : 0 < n) (h : CadenaFisica k n) :
    ∃ t ∈ Set.Ioo 0 (hPaso n), pendiente k n t = (n:ℝ)*defecto k n := by
  have dh : ∀ t ∈ Set.Icc 0 (hPaso n), HasDerivAt (sumaTramo k n) (pendiente k n t) t := by
    intro t ht
    obtain ⟨e,l,b⟩ := h t ht
    exact (((derivadaTramo (hPaso n) e).const_mul (-(n:ℝ))).sub
      ((derivadaTramo (hPaso n) l).const_mul ((n:ℝ)^2))).add (derivadaTramo (hPaso n) b)
  have hp : 0 < hPaso n := by unfold hPaso; positivity
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (sumaTramo k n) (pendiente k n) hp
    (fun a ha => (dh a ha).continuousAt.continuousWithinAt)
    (fun a ha => dh a (Set.Ioo_subset_Icc_self ha))
  have eq : sumaTramo k n (hPaso n) - sumaTramo k n 0 = defecto k n := by
    unfold sumaTramo defecto Efis Lfis bfis hPaso
    rw [← restaTramo campoJ,← restaTramo campoL,← restaTramo campoB]
    ring
  refine ⟨t,ht,?_⟩
  rw [he,eq,sub_zero,hPaso,one_div,div_inv_eq_mul,mul_comm]

def Envolvente (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, CadenaFisica k n ∧
    ∀ t ∈ Set.Ioo 0 (hPaso n), |(n:ℝ)^k * pendiente k n t| ≤ C

theorem controlTramo (k : ℕ) (h : Envolvente k) : ErrorO (k+1) (defecto k) := by
  obtain ⟨C,hC,hu⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  refine ⟨C,N,hC,?_⟩
  intro n hn hp
  obtain ⟨hc,hb⟩ := hN n hn
  obtain ⟨t,ht,he⟩ := puntoComun hp hc
  have hh := hb t ht
  rw [he,← mul_assoc,← pow_succ,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)^(k+1)),mul_comm] at hh
  exact (le_div_iff₀ (by positivity)).mpr hh

def Pequena : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, CadenaFisica 2 n ∧
    ∀ t ∈ Set.Ioo 0 (hPaso n), |(n:ℝ) * pendiente 2 n t| < ε

theorem pequenaCero (h : Pequena) : limiteDefecto 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε,eventually_gt_atTop (0:ℕ)] with n hc hn
  obtain ⟨t,ht,he⟩ := puntoComun hn hc.1
  have e := hc.2 t ht
  rw [he,← mul_assoc,← sq] at e
  simpa only [Real.dist_eq,sub_zero] using e

theorem c2Tramo (ht : LeyTasasFisicas) (hs : LeySalidaFis Λlazos)
    (hd : LeyFilasEstacionarias) (hp : Pequena) : ObjetivoFinal :=
  c2Firmado ht hs hd ⟨0,pequenaCero hp⟩

theorem periodicaTramo (he : ∀ k : ℕ, 1 ≤ k → Envolvente k) (ht : Trayectorias)
    (hm : Mallas (estacionarios Efis Lfis bfis)) (hd : MallasDiagramas) : TodosK :=
  periodica (fun k hk => controlTramo k (he k hk)) ht hm hd

end
end ReinasPuente
