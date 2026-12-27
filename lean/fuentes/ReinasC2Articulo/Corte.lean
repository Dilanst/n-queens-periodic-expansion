import ReinasInserta.CarasActivas

namespace ReinasC2Articulo.Corte
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

/-- Índice de la pérdida de la interpolación del artículo 6. -/
def radio : ℝ := 2/Real.sqrt 3
def perdida (η : ℝ) := 5 * Real.log (4*Real.exp 1 / η) / Real.log radio

theorem radioArticulo : 1 < radio ∧ radio < 2 ∧ radio^2 = 4/3 := by
  have h : 0 < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold radio
  rw [lt_div_iff₀ h,div_lt_iff₀ h,div_pow,hs]
  exact ⟨by nlinarith,by nlinarith,by norm_num⟩

theorem baseGrande {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    1 ≤ 4*Real.exp 1 / η := by
  rw [le_div_iff₀ hη]
  linarith [Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]

theorem perdidaNN {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) : 0 ≤ perdida η :=
  div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (baseGrande hη hη')))
    (Real.log_pos radioArticulo.1).le

/-- Datos del tubo antes de alcanzar la máscara. El peso es el del hijo real. -/
def ExteriorJ (J p m : ℕ) (b ρ : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
      sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
      (procesoFisico Λlazos m J n).desvio π t z < ρ →
      ∃ (ι : Type) (s : Finset ι) (V : ι → ℝ), DatosFila n J p B s V ∧
        (∑ i ∈ s, V i) = ReinasTasas.fila J m b ρ π t h z

/-- Con el tercer presupuesto basta el tubo al mismo J que en la llegada. -/
theorem paso {J p m : ℕ} {b ρ lam cara σ : ℝ}
    (hj : Suficiente 2 J lam cara (tasa p) σ) (h : ExteriorJ J p m b ρ) :
    ∃ ε : ℕ → ℝ, ErrorO 4 ε ∧ PasoFisico Λlazos J m b ρ (tasa p) 0 ε := by
  obtain ⟨B,hB,N,hN⟩ := h
  have hC := caja_pos hB
  refine ⟨fun n => caja B/(n:ℝ)^4, ⟨caja B,0,hC,fun _ _ _ =>
    (abs_of_nonneg (by positivity)).le⟩, N, ?_⟩
  intro n hn hn0 π t ht htb z hz hs hd
  obtain ⟨ι,s,V,hV,he⟩ := hN n hn hn0 π t ht htb z hz hs hd
  apply sinPaquetes
  change |ReinasTasas.fila J m b ρ π t ht z - 1| ≤ _
  rw [← he]
  refine (continua hn0 hB hV).trans ?_
  unfold ReinasInserta.pesoOrden
  refine (mul_le_mul_of_nonneg_left (bajaPotencia n 4 hn0 ?_) hC).trans_eq (by ring)
  have e := hj.2.2.2.2
  push_cast at e ⊢
  linarith only [e]

/-- La fila T del certificado, incluido el requisito de positividad antes del logaritmo. -/
def T : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ErrorO 3 (fun n => Real.log (Q n) - raizFis 2 n)

/-- Una sola máscara de parada en el argumento de transferencia. -/
theorem deBase {J m : ℕ} {b ρ lam cara fuera σ : ℝ}
    (hJ : Suficiente 2 J lam cara fuera σ)
    (hf : ReinasLeyHC2.BaseTC (procesoFisico Λlazos m J) J b ρ lam cara fuera σ)
    (hm : MallasFirmadas (procesoFisico Λlazos m J) b ρ) : T := by
  have hloc := localesTol hf (firmadas hf hm)
  have he := ReinasLeyHC2.ingresoDirecto hf (ReinasLeyHC2.colaTablero hf hloc)
  have hp := desdeProb (insumos (ReinasMascara.aInsumos (ReinasMascara.entrada he)))
  have hr : RaizDos (fun n => (procesoFisico Λlazos m J n).origen)
      (raizFis 2) (fun _ _ => 0) := by
    obtain ⟨C,L,hC,hL⟩ := colaFis hJ.1
    refine ⟨C,L,hC,?_⟩
    intro n hn hn'
    have e : (procesoFisico Λlazos m J n).origen = raizFis J n :=
      origenFisico Λlazos m J n hn' interfazLazos costeUniversalLazos
    simpa [parcial,e] using hL n hn hn'
  have ht := pasoFisico (ℓ:=raizFis 2) (u:=fun _ _ => 0) hJ hp hr
  exact ⟨ht.1, by simpa [residuoLog,parcial] using ht.2⟩

/-- Sólo se exige coincidencia de datos locales para algún radio y alguna
partición admisibles. Las constantes de los tubos pueden depender de J. -/
def UnaVez (p q J : ℕ) (α lam η M : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
  ∀ m₀ : ℕ, ∃ m ≥ m₀, ExteriorJ J q m (α/8) ρ ∧
    ∃ C : ℝ, 0 ≤ C ∧ LlegadaFisica Λlazos J m (α/8) ρ α M
      (fun n => C * costeLlegada 2 J n lam (tasa p) (perdida η) (decae (α/8) η))

/-- El corte se fija tras la difusión M. El mismo J sirve arriba y en las caras.
Las tasas son previas a J, los radios y la partición se eligen después. -/
theorem deUnCorte
    (h : ∀ M : ℝ, 0 < M → ∃ (α lam η : ℝ) (p q : ℕ),
      0 < α ∧ α ≤ 1/2 ∧ 0 < lam ∧ 0 < η ∧
      ∀ J, Suficiente 2 J lam (tasa p) (tasa q) (perdida η) → UnaVez p q J α lam η M) : T := by
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ1,hI⟩ := interiorFisico Λlazos reconstruccionFisica cotaLazos
  obtain ⟨α,lam,η,p,q,hα,hα',hl,hη,h⟩ := h M hM
  have hb : 0 < α / 8 := by positivity
  have hb1 : α / 8 < 1 := by linarith
  obtain ⟨J,hJ⟩ := escogeJ 2 (perdida η) hl (tasa_pos p) (tasa_pos q)
  obtain ⟨U,u,hu,hI⟩ := hI J (α/8) hb hb1
  obtain ⟨v,hv,hS⟩ := ReinasTramo.salidaFisica J (α/8) hb hb1
  obtain ⟨w,hw,hW⟩ := mallasFirmadasFisicas (α/8) hb hb1
  obtain ⟨ρ,hρ,hρ',h⟩ := h J hJ (min (min u v) (min w (α/2*(α/8))))
    (lt_min (lt_min hu hv) (lt_min hw (by positivity)))
  simp only [le_min_iff] at hρ'
  have hc : α/8 + ρ/(α/8) < α := by
    have := (div_le_iff₀ hb).mpr hρ'.2.2
    linarith
  obtain ⟨mu,hu'⟩ := hI ρ hρ hρ'.1.1
  obtain ⟨mv,hv'⟩ := hS ρ hρ hρ'.1.2
  obtain ⟨mw,hw'⟩ := hW ρ hρ hρ'.2.1
  obtain ⟨m,hm,hex,C,hC,hL⟩ := h (mu+mv+mw)
  obtain ⟨ε,hε,hP⟩ := paso hJ hex
  obtain ⟨E,hE,hS⟩ := hv' m (by omega)
  exact deBase (m:=m) (b:=α/8) (ρ:=ρ) hJ (baseFisica hb hb1 hρ hε hC (decae_pos hb hη) hE le_rfl hM hι hγ
    hγ1 hc (hu' m (by omega)) hP hL hS) (hw' m (by omega) Λlazos J)

end
end ReinasC2Articulo.Corte
