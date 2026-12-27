import Mathlib.Analysis.Calculus.Deriv.Prod
import ReinasPuente.ImplicitaMeta
import ReinasContinuacion.FisicoPuntos
import ReinasPuente.Reduccion
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

section
variable {n : ℕ} {q : VectorR n} (P : VectorR n →L[ℝ] VectorR n)
variable (hq : EsPunto n (raiz n) 0 q)

include hq in
theorem fijaSuave : ContDiffAt ℝ 2 (fijaR n q P) 0 := by
  apply contDiffAt_pi.mpr
  intro a
  have hp : ContDiffAt ℝ 2 (fun z : ℝ × VectorR n => P z.2) 0 :=
    P.contDiff.contDiffAt.comp _ contDiffAt_snd
  have hv := contDiffAt_pi.mp hp a
  have hm : ContDiffAt ℝ 2 (fun z : ℝ × VectorR n => q a + P z.2 a) 0 :=
    contDiffAt_const.add hv
  have hl := (hm.log (by simpa using (hq.pos a).ne')).sub
    (contDiffAt_const (c:=Real.log (q a)))
  have hc : ContDiffAt ℝ 2 (fun z : ℝ × VectorR n =>
      1-(n:ℝ)*z.1*(q a+P z.2 a)) 0 :=
    contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).mul hm)
  have ht := (contDiffAt_const (c:=(3:ℝ))).mul (hc.log (by simp))
  by_cases ha : (inc n (raiz n) a).card = 4
  · simpa only [fijaR,ha,if_true] using
      hv.sub ((contDiffAt_const (c:=q a)).mul (hl.add ht))
  · simpa only [fijaR,ha,if_false,add_zero] using
      hv.sub ((contDiffAt_const (c:=q a)).mul hl)

include hq in
theorem fijaDerivada (x : VectorR n) : fderiv ℝ (fijaR n q P) 0 (0,x) = 0 := by
  let line := fun t : ℝ => ((0:ℝ), t • x)
  have hd : HasDerivAt line ((0:ℝ),x) 0 := by
    simpa only [one_smul,line] using
      (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const x)
  have hf : HasFDerivAt (fijaR n q P) (fderiv ℝ (fijaR n q P) 0) (line 0) := by
    rw [show line 0 = 0 by simp [line]]
    exact ((fijaSuave P hq).differentiableAt (by norm_num)).hasFDerivAt
  apply (hf.comp_hasDerivAt (0:ℝ) hd).unique
  refine (hasDerivAt_pi (φ := fun t : ℝ => fijaR n q P (line t)) (φ' := (0:VectorR n)) (x := 0)).2 ?_
  intro a
  have h := (hasDerivAt_id' (0:ℝ)).mul_const (P x a)
  have h' := (((h.const_add (q a)).log (by simpa using (hq.pos a).ne')).sub_const
    (Real.log (q a))).const_mul (q a)
  have hh := h.sub h'
  have e : 1 * P x a - q a * (1 * P x a / (q a + 0 * P x a)) = 0 := by
    simp [mul_div_cancel₀ _ (hq.pos a).ne']
  rw [e] at hh
  simpa [fijaR,Function.comp_def,line,smul_eq_mul] using hh

def LeyRecupera : Prop :=
  ∀ {n : ℕ} {q : VectorR n} {P : VectorR n →L[ℝ] VectorR n} {x : VectorR n} {t : ℝ},
    EsPunto n (raiz n) 0 q → EsProyector n q P → x = fijaR n q P (t,x) →
    (∀ a, 0 < q a + P x a) → (∀ a, 4*((n:ℝ)*t)*(q a + P x a) < 1) →
    EsPunto n (raiz n) ((n:ℝ)*t) (fun a => q a + P x a)
end

theorem rama (recup : LeyRecupera) : LeyRama := by
  intro pr inv
  filter_upwards [detFisPos,puntoEnRaiz,eventually_ge_atTop 1] with n hd hex hn
  let q := familiaRaiz n 0
  have hq : EsPunto n (raiz n) 0 q := by
    simpa [q,familiaRaiz] using puntoElegido hex
  obtain ⟨P,hP⟩ := pr hn hq hd rfl
  have f0 : fijaR n q P 0 = 0 := by
    ext a
    simp [fijaR]
  obtain ⟨x,hx,hc,hf⟩ := inv f0 (fijaSuave P hq) (fijaDerivada P hq)
  have hpc : ContDiffAt ℝ 2 (fun t => P (x t)) 0 :=
    P.contDiff.contDiffAt.comp _ hc
  have hs (a : Ind n (raiz n)) :
      ContDiffAt ℝ 2 (fun t => q a + P (x t) a) 0 :=
    contDiffAt_const.add (contDiffAt_pi.mp hpc a)
  have hra : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, 0 < q a + P (x t) a := by
    apply Filter.eventually_all.mpr
    intro a
    exact (hs a).continuousAt.eventually (Ioi_mem_nhds (by simpa [hx] using hq.pos a))
  have hrb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, 4*((n:ℝ)*t)*(q a + P (x t) a) < 1 := by
    apply Filter.eventually_all.mpr
    intro a
    have hm : ContinuousAt (fun t : ℝ => 4*((n:ℝ)*t)*(q a+P (x t) a)) 0 :=
      (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).mul (hs a).continuousAt
    exact hm.eventually (Iio_mem_nhds (by simp))
  have he : ∀ᶠ t in 𝓝 (0:ℝ), EsPunto n (raiz n) ((n:ℝ)*t)
      (fun a => q a + P (x t) a) := by
    filter_upwards [hf,hra,hrb] with t ht ha hb
    exact recup hq hP ht ha hb
  have hsel : ∀ᶠ t in 𝓝 (0:ℝ), EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) := by
    filter_upwards [he] with t ht
    exact puntoElegido ⟨_,ht⟩
  refine ⟨?_,hsel⟩
  intro a
  apply (hs a).congr_of_eventuallyEq
  filter_upwards [hsel,he] with t hu hv
  exact congrFun (puntoUnico hu hv) a

end
end ReinasPuente
