import ReinasTramo.Unido
import ReinasTramo.PerfilDisco
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {n : ℕ}

/-- El valor de tresLineas en el origen es el cociente prolongado. -/
theorem regularTres (hn : 0 < n) {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) :
    AnalyticAt ℝ (fun t => tresLineas n t (q t)) 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let a := fun t : ℝ => 1 - (n : ℝ) * t * q t
  let f := fun t : ℝ => a t * Real.log (a t)
  have hi : AnalyticAt ℝ (fun t : ℝ => (n:ℝ)*t) 0 := analyticAt_const.fun_mul analyticAt_id
  have ha : AnalyticAt ℝ a 0 := analyticAt_const.fun_sub (hi.fun_mul hq)
  have hf : AnalyticAt ℝ f 0 := ha.fun_mul (ha.log (by simp [a]))
  have hs : AnalyticAt ℝ (dslope f 0) 0 := by
    obtain ⟨p, h⟩ := hf
    exact ⟨p.fslope, h.has_fpower_series_dslope_fslope⟩
  have hd : HasDerivAt f (-(n:ℝ)*q 0) 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)).mul
      hq.differentiableAt.hasDerivAt).const_sub 1)
    convert h.mul (h.log (by simp)) using 1
    simp [a]
  have eq : (fun t => tresLineas n t (q t)) = fun t => (3 / (n:ℝ)) * dslope f 0 t := by
    funext t
    by_cases ht : t = 0
    · subst t
      rw [dslope_same,hd.deriv]
      simp only [tresLineas,if_true]
      field_simp
      ring
    · rw [dslope_of_ne f ht]
      simp [tresLineas,ht,slope,smul_eq_mul,f,a]
      field_simp
      ring
  rw [eq]
  exact analyticAt_const.fun_mul hs

theorem regularDet {r : ℕ} {M : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) :
    AnalyticAt ℝ (fun t => (M t).det) 0 := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_sum (f := fun σ : Equiv.Perm (Fin r) => fun t : ℝ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M t (σ i) i) univ ?_
  intro σ _
  exact analyticAt_const.fun_mul (Finset.analyticAt_prod
    (f := fun i t => M t (σ i) i) univ (fun i _ => h _ _))

/-- Las hipótesis analíticas se piden solo para las masas. Basta el
equilibrio en cero para los logaritmos de las líneas. -/
theorem regularFis (hn : 0 < n) (hp : ∀ a, AnalyticAt ℝ (fun t => familiaRaiz n t a) 0)
    (hq : EsPunto n (raiz n) 0 (familiaRaiz n 0)) (hd : 0 < detFis n) :
    RegularCero n := by
  have hi : AnalyticAt ℝ (fun t : ℝ => (n:ℝ)*t) 0 := analyticAt_const.fun_mul analyticAt_id
  have h1 (a : Ind n (raiz n)) :
      AnalyticAt ℝ (fun t => 1 - (n:ℝ) * t * familiaRaiz n t a) 0 :=
    analyticAt_const.fun_sub (hi.fun_mul (hp a))
  have h4 (a : Ind n (raiz n)) :
      AnalyticAt ℝ (fun t => 1 - 4 * ((n:ℝ) * t) * familiaRaiz n t a) 0 :=
    analyticAt_const.fun_sub ((analyticAt_const.fun_mul hi).fun_mul (hp a))
  have hr (a : Ind n (raiz n)) :
      AnalyticAt ℝ (fun t => respuestaEscala n t a) 0 := by
    by_cases ha : (inc n (raiz n) a).card = 4
    · simp only [respuestaEscala,ha,if_true]
      exact ((hp a).fun_mul (h1 a)).fun_div (h4 a) (by simp)
    · simpa only [respuestaEscala,ha,if_false] using hp a
  have hc (i j : Fin (raiz n).card) :
      AnalyticAt ℝ (fun t => cruce (inc n (raiz n)) univ (respuestaEscala n t) i j) 0 :=
    Finset.analyticAt_sum (f := fun a t => respuestaEscala n t a)
      (univ.filter (fun a => i ∈ inc n (raiz n) a ∧ j ∈ inc n (raiz n) a)) (fun a _ => hr a)
  have hD : AnalyticAt ℝ (diagEscala n) 0 := by
    refine Finset.analyticAt_sum (f := fun i t =>
      Real.log (cruce (inc n (raiz n)) univ (respuestaEscala n t) i i)) univ ?_
    intro i _
    have h₀ : cruce (inc n (raiz n)) univ (respuestaEscala n 0) i i = 1 := by
      simpa only [fo_respuestaCero,cruce,and_self,familiaRaiz,mul_zero] using hq.eq i (mem_univ _)
    exact (hc i i).log (by rw [h₀]; norm_num)
  have hde : AnalyticAt ℝ (detEscala n) 0 :=
    regularDet (M := fun t => Matrix.of fun i j =>
      corregida (inc n (raiz n)) (respuestaEscala n t) (polar n (raiz n)) i j)
      (fun i j => (hc i j).fun_add analyticAt_const)
  have he : AnalyticAt ℝ (entropiaEscala n) 0 := by
    refine Finset.analyticAt_sum (f := fun a t => if (inc n (raiz n) a).card = 4 then
      -(familiaRaiz n t a) * Real.log (familiaRaiz n t a) + tresLineas n t (familiaRaiz n t a)
      else -(familiaRaiz n t a) * Real.log (familiaRaiz n t a)) univ ?_
    intro a _
    have hx := (hp a).fun_neg.fun_mul ((hp a).log (hq.pos a))
    by_cases ha : (inc n (raiz n) a).card = 4
    · simp only [ha,if_true]
      exact hx.fun_add (regularTres hn (hp a))
    · simpa only [ha,if_false] using hx
  refine ⟨(he.fun_div analyticAt_const (by positivity)).fun_sub
    (hD.fun_div analyticAt_const (by positivity)), ?_,
    ((hde.log (by rw [fo_detCero];exact hd)).fun_sub hD).fun_div analyticAt_const (by norm_num)⟩
  unfold campoL localEscala
  refine analyticAt_const.fun_mul (Finset.analyticAt_sum (f := fun a t =>
    if (inc n (raiz n) a).card = 4 then
      Real.log (1 - 4 * ((n:ℝ) * t) * familiaRaiz n t a) -
        4 * Real.log (1 - (n:ℝ) * t * familiaRaiz n t a)
    else 0) univ ?_)
  intro a _
  by_cases ha : (inc n (raiz n) a).card = 4
  · simp only [ha,if_true]
    exact ((h4 a).log (by simp)).fun_sub
      (analyticAt_const.fun_mul ((h1 a).log (by simp)))
  · simp only [ha,if_false]
    exact analyticAt_const

open ReinasEquilibrio ReinasNewton

theorem fisAnalitica (hn : 128 ≤ n) (a : Ind n (raiz n)) :
    AnalyticAt ℝ (fun t => familiaRaiz n t a) 0 := by
  obtain ⟨f,ha,_,hr⟩ := discoPerfil hn
  have hpos : 0 < escalaT a := by
    rw [escalaT]
    split <;> norm_cast <;> omega
  have hf : AnalyticAt ℂ (f a) ((0:ℝ):ℂ) :=
    ha a _ (by simpa [discoP] using analiticaP.1)
  have hg : AnalyticAt ℝ (fun t : ℝ => (f a t).re / escalaT a) 0 :=
    hf.re_ofReal.fun_div analyticAt_const hpos.ne'
  apply hg.congr
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) analiticaP.1] with t ht
  have he : |t| ≤ radioT bajo alto := (by simpa [Real.dist_eq] using
    (Metric.mem_ball.mp ht).le)
  rw [(hr t he).2 a,Complex.ofReal_re,mul_div_cancel_left₀ _ hpos.ne']

theorem perfilOrigen (hn : 128 ≤ n) :
    EsPunto n (raiz n) 0 (familiaRaiz n 0) := by
  have ht : |(0:ℝ)| ≤ radioT bajo alto := by simpa using analiticaP.1.le
  simpa only [mul_zero] using (existeEscalaDisco hn 0 ht).1

theorem regularDisco (hn : 128 ≤ n) (hd : 0 < detFis n) : RegularCero n :=
  regularFis (by omega) (fisAnalitica hn) (perfilOrigen hn) hd

theorem regularEventual : ∀ᶠ n in atTop, RegularCero n := by
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  exact regularDisco hn hd

end
end ReinasTramo

