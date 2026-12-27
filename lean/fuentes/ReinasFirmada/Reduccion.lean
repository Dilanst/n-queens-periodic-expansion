import ReinasFirmada.Centra
import ReinasFirmada.Regularidad
import ReinasFirmada.Transferencia
namespace ReinasFirmada.Doble
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 2700


variable {n : ℕ} {P : Perfil} {N : NucleoL}

open ReinasDoble.Reduccion ReinasRefina.Cierre
open scoped NNReal

def todos : Set (ℝ × ℝ) := {z | ∃ k : ℕ, ∃ p : PuntoV k, z = Plano.coordenada p}

theorem extiendeEscalar (f₀ : ℝ → ℝ → ℝ)
    (h : comun (fun n p => f₀ (medio p.1) (medio p.2))) :
    ∃ (K : ℝ≥0) (g : ℝ × ℝ → ℝ), LipschitzWith K g ∧
      ∀ m : ℕ, promedioPlano (fun p : PuntoV m => f₀ (medio p.1) (medio p.2)) = Plano.muestra g m := by
  obtain ⟨D, hd, h⟩ := h
  let f : ℝ × ℝ → ℝ := fun z => f₀ z.1 z.2
  let K : ℝ≥0 := ⟨2*D,by positivity⟩
  have hf : LipschitzOnWith K f todos := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨m,q,rfl⟩ _ ⟨l,p,rfl⟩
    rw [Real.dist_eq]
    apply (h p q).trans
    change D * distanciaCentro p q ≤ 2*D*dist (Plano.coordenada q) (Plano.coordenada p)
    rw [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    change D * (|medio q.1-medio p.1| + |medio q.2-medio p.2|) ≤
      2*D * max |medio q.1-medio p.1| |medio q.2-medio p.2|
    rw [mul_comm 2 D,mul_assoc,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hd
  obtain ⟨g,hg,he⟩ := hf.extend_real
  refine ⟨K,g,hg,?_⟩
  intro m
  exact congrArg (fun φ : PuntoV m → ℝ => promedioPlano φ) (funext fun p =>
    he (show Plano.coordenada p ∈ todos from ⟨m,p,rfl⟩))

theorem extiende (hN : nucleoFisicoJ P N) :
    ∃ (K : ℝ≥0) (g : ℝ × ℝ → ℝ), LipschitzWith K g ∧
      ∀ m : ℕ, mediaPlana P N m = Plano.muestra g m := by
  have h := comunLectura hN
  have e : (fun m (p : PuntoV m) => plano P N (medio p.1) (medio p.2)) =
      (fun m p => ReinasMetas.Malla.lectura (pesoV P m p)
        (∑ i, ∑ j, caraJ N i j m p) (∑ i, caraJ N i i m p) (areaV P m p)
        (∑ i, potencial P N (ReinasEnergia.caras p.1 p.2 i))) := by
    funext m p
    exact (valorPlano hN p).symm.trans (localiza P N (Nat.zero_lt_of_lt p.1.isLt) p)
  rw [← e] at h
  exact extiendeEscalar (plano P N) h

theorem cancelaPlano (hN : nucleoFisicoJ P N) :
    Tendsto (fun m : ℕ => (m:ℝ) * (mediaPlana P N (2*m) - mediaPlana P N m)) atTop (𝓝 0) := by
  obtain ⟨K,g,hg,he⟩ := extiende hN
  simp only [he]
  exact Plano.sinPrimerGrado hg.lipschitzOnWith

def respuestaInterior (m : ℕ) : ℝ :=
  if hm : 0<m then (m:ℝ) * discrepancia hm (prueba perfilIntegradoC nucleoIntegradoC hm)
  else 0

def residual (m : ℕ) :=
  2*(respuestaInterior m + segundaBase m) - (respuestaInterior (2*m) + segundaBase (2*m))

theorem sinExterior : Tendsto (fun m : ℕ => objetivoMalla m - residual m) atTop (𝓝 0) := by
  have h := (cancelaPlano fisicoIntegradoC).const_mul (-2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hd : 0<2*m := by omega
  rw [juntaDos hm hd]
  simp only [residual,respuestaInterior,dif_pos hm,dif_pos hd,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem quedaInterior : Tendsto (fun m : ℕ => doble m - residual m) atTop (𝓝 0) := by
  have t := despreciable.add sinExterior
  simpa only [zero_add,sub_add_sub_cancel] using t

theorem metaInterior (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b : ℝ, Tendsto residual atTop (𝓝 b) := by
  rw [unicoLimite hf hl]
  exact exists_congr fun _ => mismaMeta quedaInterior

theorem valorInterior (hf : FilaCuarta 3) (hl : LlegaTres 2) (b : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (b+corrDos) ↔
      Tendsto residual atTop (𝓝 b) :=
  (identifica hf hl b).trans (mismaMeta quedaInterior)

/-- La regla exterior conserva el mismo término ReinasRefina.Cierre.principal que la primera media. -/
theorem aproximaMedia (hN : nucleoFisicoJ P N) :
    Tendsto (fun n : ℕ => mediaBase P N.J n - mediaPlana P N n) atTop (𝓝 0) := by
  obtain ⟨D,hd,hD⟩ := precioMuestra hN
  obtain ⟨B,_,hB⟩ := pesoAcotado hN.choose
  obtain ⟨C,_,hC⟩ := sinCorregir hN
  let A := 3*costeFactor (9/2) D B*C
  have ht : Tendsto (fun n : ℕ => A/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hD,eventually_gt_atTop 0] with n hx hn
  rw [Real.norm_eq_abs,← usaPlano hN]
  apply cotaPromedioPlano hn (g:=ReinasMetas.Malla.pieza P (muestraJ N.J n)) (f:=centroPunto P N)
  intro p
  have r := hC hn p
  rw [abs_sub_comm] at r
  have h3 : |(3:ℝ)| ≤ 3 := by norm_num
  have t := productoAbsoluto (productoAbsoluto h3 (cotaFactor hn hd hx (hB n) (9/2) p)) r
  rw [show ReinasMetas.Malla.pieza P (muestraJ N.J n) p - centroPunto P N p =
      3*factorParV (ReinasEnergia.peso P) (muestraJ N.J n) p (9/2) *
      (centro P N p - ReinasMetas.Malla.accion (muestraJ N.J n) (areas P) p) by
    simp only [ReinasMetas.Malla.pieza,centroPunto,areaV,pesoV]; ring]
  exact t.trans_eq (by unfold A; ring)

def seriePlana (m : ℕ) := mediaPlana perfilIntegradoC nucleoIntegradoC m

theorem planoPrincipal : Tendsto seriePlana atTop (𝓝 ReinasRefina.Cierre.principal) :=
  (mismaMeta (f:=media) (g:=seriePlana) (aproximaMedia fisicoIntegradoC)).mp ReinasRefina.Cierre.converge

/-- No hace falta invocar una tasa de segundo orden para las funciones
de dos variables. El refinamiento y el límite débil dan el resto estricto. -/
theorem planoEstricto :
    Tendsto (fun m : ℕ => (m:ℝ)*(seriePlana m - ReinasRefina.Cierre.principal)) atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun m => m*seriePlana m
  have h : Tendsto (fun m : ℕ => F m / m) atTop (𝓝 ReinasRefina.Cierre.principal) := by
    apply planoPrincipal.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hp : (0:ℝ)<m := by exact_mod_cast hm
    unfold F
    field_simp
  have e : Tendsto (fun m : ℕ => 2*F m - F (2*m)) atTop (𝓝 0) := by
    have d := (cancelaPlano fisicoIntegradoC).const_mul (-2)
    rw [mul_zero] at d
    apply d.congr'
    filter_upwards with m
    simp only [F,seriePlana,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simpa only [F,mul_sub] using (ReinasMetas.Doble.duplicacionIff 0 h).mpr e

def interiorSolo (m : ℕ) := respuestaInterior m + segundaBase m

theorem sinDuplicar (b : ℝ) :
    Tendsto objetivoMalla atTop (𝓝 b) ↔ Tendsto interiorSolo atTop (𝓝 b) := by
  rw [← limiteIff]
  apply mismaMeta
  apply planoEstricto.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [reunida,interiorSolo,respuestaInterior,soporteReunido,dif_pos hm,
    usaPlano fisicoIntegradoC,seriePlana]
  ring

end
end ReinasFirmada.Doble
