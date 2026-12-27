import ReinasContraccion
import ReinasInserta.ActivaCorte
import ReinasCorrespondencia.Cauchy

/-! Aproximación por las caras pequeñas con el cambio de variable del artículo 6. -/
namespace ReinasSaldo.Rayo
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open Finset Filter Metric
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

variable {ι : Type} {R B : ℝ} {f : ℂ → ℂ} (S : Finset ι) (p : Finset ι → ℝ)

theorem suma (hR : 1 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    HasSum (jet f) (f 1) := by
  let r : NNReal := ⟨R,(zero_lt_one.trans hR).le⟩
  have hr : 0 < r := zero_lt_one.trans hR
  have h1 : (1:ℂ) ∈ EMetric.ball 0 (r : ENNReal) := by
    rw [Metric.emetric_ball_nnreal,mem_ball,dist_zero_right,norm_one]
    exact hR
  have hp := hf.hasFPowerSeriesOnBall (R:=r) hr
  have ht := hp.hasSum h1
  rw [zero_add] at ht
  have he : jet f = (fun k => cauchyPowerSeries f 0 (r : ℝ) k (fun _ => 1)) :=
    funext fun k => coefDeJet hp.hasFPowerSeriesAt k
  rw [he]
  exact ht

theorem resto (hR : 1 < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ B) (d : ℕ) :
    ‖f 1 - ∑ j ∈ range d, jet f j‖ ≤ B * R⁻¹^d/(1-R⁻¹) := by
  have hp := zero_lt_one.trans hR
  have ht := (hasSum_nat_add_iff' d).mpr (suma hR hf)
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le)
    (inv_lt_one_of_one_lt₀ hR)).mul_left (B*R⁻¹^d)
  rw [div_eq_mul_inv]
  refine ht.norm_le_of_bounded hg fun j => ?_
  rw [mul_assoc,← pow_add,add_comm d j,inv_pow,← div_eq_mul_inv]
  exact cauchyDeJet hp hf hb _

def mapa (v : ℂ) := v/(2-v)

def rayo (S : Finset ι) (p : Finset ι → ℝ) (v : ℂ) :=
  mediaActiva S p (mapa v)

theorem regular (hR : R < 2) : DifferentiableOn ℂ (rayo S p) (closedBall 0 R) := by
  intro z hz
  have h : 2-z ≠ 0 := by
    rw [mem_closedBall,dist_zero_right] at hz
    intro he
    rw [← sub_eq_zero.mp he,Complex.norm_two] at hz
    exact (not_le.mpr hR) hz
  have hi : DifferentiableAt ℂ (fun w : ℂ => w/(2-w)) z :=
    differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) h
  exact ((activaDif S p _).comp z hi).differentiableWithinAt

theorem terminal : rayo S p 1 = (p S:ℂ) := by
  rw [rayo, mapa,show (2:ℂ)-1 = 1 by norm_num,div_one, activaUno]

theorem inicial {d j : ℕ} (h : j < d) (hf : AnalyticAt ℂ f 0) :
    jet (fun z => z^d * f z) j = 0 := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => simp [jetCero]
    | succ j =>
      simp only [pow_succ',mul_assoc]
      rw [jetZ (f:=fun z => z^d * f z) ((analyticAt_id.pow d).mul hf)]
      exact ih (by omega)

def coef (m k : ℕ) (v : ℂ) := mapa v ^ k * (1-mapa v)^(m-k)

theorem analitica (m k : ℕ) : AnalyticAt ℂ (coef m k) 0 := by
  have h : AnalyticAt ℂ mapa 0 := analyticAt_id.div
    (analyticAt_const.sub analyticAt_id) (by norm_num : (2:ℂ)-0 ≠ 0)
  exact (h.pow _).mul ((analyticAt_const.sub h).pow _)

theorem alto (m k j : ℕ) (h : j < k) : jet (coef m k) j = 0 := by
  have hh : AnalyticAt ℂ (fun z : ℂ => 2-z) 0 :=
    analyticAt_const.sub analyticAt_id
  have hf : AnalyticAt ℂ mapa 0 :=
    analyticAt_id.div hh (by norm_num : (2:ℂ)-0 ≠ 0)
  let G := fun z : ℂ => (2-z)⁻¹ ^ k * (1 - mapa z) ^ (m-k)
  have hg : AnalyticAt ℂ G 0 :=
    ((hh.inv (by norm_num : (2:ℂ)-0 ≠ 0)).pow _).mul ((analyticAt_const.sub hf).pow _)
  have eq : coef m k = fun z => z^k * G z := by
    funext z
    simp [G,coef,mapa,div_eq_mul_inv,mul_pow,mul_assoc]
  rw [eq]
  exact inicial h hg

def peso (m d k : ℕ) := ∑ j ∈ range d, (jet (coef m k) j).re

def predice (S : Finset ι) (p : Finset ι → ℝ) (d : ℕ) :=
  ∑ Y ∈ S.powerset.filter (fun Y => Y.card < d), p Y * peso S.card d Y.card

theorem lectura (d : ℕ) :
    (∑ j ∈ range d, jet (rayo S p) j).re = predice S p d := by
  have hj (j : ℕ) :
      jet (rayo S p) j = ∑ Y ∈ S.powerset, (p Y:ℂ) * jet (coef S.card Y.card) j := by
    let F := fun (Y : Finset ι) z => (p Y:ℂ) * coef S.card Y.card z
    change jet (fun z => ∑ Y ∈ S.powerset, F Y z) j = _
    rw [ReinasExtraccion.jetFinito _ F
      (fun Y _ => analyticAt_const.mul (analitica _ _))]
    refine sum_congr rfl fun Y _ => ?_
    exact jetEscala _ (analitica _ _) j
  simp_rw [hj]
  rw [sum_comm,Complex.re_sum,predice,sum_filter]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : Y.card < d
  · rw [if_pos h, ← mul_sum,Complex.mul_re,Complex.re_sum,peso]
    simp
  rw [if_neg h, sum_eq_zero (fun j hj => by
    rw [alto _ _ _ ((mem_range.mp hj).trans_le (le_of_not_gt h)),mul_zero])]
  exact Complex.zero_re

theorem controla (hR : 1 < R) (h₂ : R < 2)
    (hb : ∀ v : ℂ, ‖v‖ = R → ‖rayo S p v‖ ≤ B) (d : ℕ) :
    |p S - predice S p d| ≤ B * R⁻¹^d/(1-R⁻¹) := by
  have ht := resto hR (regular S p h₂) hb d
  have h := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re, terminal, Complex.ofReal_re, lectura] at h
  exact h

end
end ReinasSaldo.Rayo

namespace ReinasSaldo.Escalar
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open Finset Filter Metric ReinasRamas.Llegada ReinasFibras.Hoja
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

variable {m n d J p : ℕ} {lam η R Z V : ℝ} {a : Escala lam}

theorem porFilasPos {κ ι : Type} (A : Finset κ) (r : κ → ι) (Zs : Finset κ → ℝ)
    (Y : Finset ι) (h : ∀ D ⊆ A, 0 < Zs D) : 0 < porFilas A r Zs Y := by
  unfold porFilas
  exact h _ (filter_subset (fun a => r a ∈ Y) A)

/-- El error verdadero, con su signo, sobre una activación parcial. -/
def error {κ : Type} (A : Finset κ) (r : κ → Fin m) (Zs : Finset κ → ℝ)
    (F : Finset (Fin m) → ℂ → ℂ) (Y : Finset (Fin m)) :=
  porFilas A r (fun D => Real.log (Zs D)) Y - (F Y 1).re

/-- Un mismo conjunto de errores sirve para todos los cortes de Taylor.
Cada valor usado por el corte procede de una rama efectiva. -/
theorem fisico (hR : 1 < R) (hr : R < 2)
    (h : Activacion a d n m J p η R Z V) :
    ∃ e : Finset (Fin m) → ℝ,
      (∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η*m →
        ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        0 < masaActiva U w L ∧ e Y = Real.log (masaActiva U w L) - T L ∧
        Ramas a d n J p U w T L Y.card) ∧
      ∀ k : ℕ, |Real.log Z - V - Rayo.predice univ e k| ≤
        (caja (comun a J)*(n:ℝ)^2) * R⁻¹^k/(1-R⁻¹) := by
  obtain ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hR2,hC,hu,hg,hd,hf,hgerm,hY⟩ := h
  obtain ⟨hpos,hb⟩ := cargaConjunta hg
  have eq (Y : Finset (Fin m)) :
      0 < Real.exp c * porFilas A r Zs Y ∧
      error A r Zs F Y = Real.log (Real.exp c * porFilas A r Zs Y) - (c + (F Y 1).re) := by
    have ht : 0 < porFilas A r Zs Y :=
      porFilasPos A r Zs Y (fun D hD => (hpos D hD).1)
    refine ⟨mul_pos (Real.exp_pos _) ht,?_⟩
    rw [Real.log_mul (Real.exp_pos _).ne' ht.ne',Real.log_exp,add_sub_add_left_eq_sub]
    rfl
  refine ⟨error A r Zs F,?_,?_⟩
  · intro Y hy
    obtain ⟨D,w,T,L,hM,hT,hW⟩ := hY Y hy
    exact ⟨D,w,T,L,by rw [hM]; exact (eq Y).1,by rw [hM,hT]; exact (eq Y).2,hW⟩
  · intro k
    have htot : Real.log Z - V = error A r Zs F univ := by
      rw [(eq univ).2,hz,hv]
      simp [porFilas]
    rw [htot]
    refine Rayo.controla univ (error A r Zs F) hR hr ?_ k
    intro v hvr
    have hdisk := (errorHolomorfo (F:=F) (A:=A) (r:=r) (S:=univ)
      (G:=fun D => Real.log (Zs D)) hR2 hC (fun _ _ => mem_univ _) hb
      (fun Y _ => hd Y) (fun Y _ => hf Y) (gradoDeGermen hd hgerm)).2 v hvr.le
    exact hdisk.trans hu

theorem usaCorte (e : Finset (Fin m) → ℝ) (k : ℕ) (hk : (k:ℝ) ≤ η*m) :
    Rayo.predice univ e k =
    Rayo.predice univ (fun Y => if (Y.card:ℝ) ≤ η*m then e Y else 0) k := by
  unfold Rayo.predice
  refine sum_congr rfl fun Y hY => ?_
  have h : (Y.card:ℝ) ≤ η*m :=
    le_trans (Nat.cast_le.mpr (Nat.le_of_lt (mem_filter.mp hY).2)) hk
  simp only [if_pos h]

end
end ReinasSaldo.Escalar

