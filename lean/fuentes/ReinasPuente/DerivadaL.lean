import ReinasPuente.SuaveMeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

namespace Segunda

def g (r : ℝ) (u : ℝ → ℝ) (x : ℝ) := Real.log (1-r*u x)
def d (r : ℝ) (u : ℝ → ℝ) (x : ℝ) := -(r*deriv u x)/(1-r*u x)

theorem dg {u : ℝ → ℝ} (r : ℝ) (h : ContDiffAt ℝ 2 u 0) (hu : u 0 = 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt (g r u) (d r u x) x := by
  have hp : ∀ᶠ x in 𝓝 (0:ℝ), 1-r*u x ≠ 0 :=
    (continuousAt_const.sub (continuousAt_const.mul h.continuousAt)).eventually_ne
      (show 1-r*u 0 ≠ 0 by simp [hu])
  filter_upwards [hp,h.eventually (by simp)] with x hx hc
  exact (((hc.differentiableAt (by norm_num)).hasDerivAt.const_mul r).const_sub 1).log hx

theorem dd {u : ℝ → ℝ} (r : ℝ) (h : ContDiffAt ℝ 2 u 0) (hu : u 0 = 0) :
    HasDerivAt (d r u) (-(r*deriv (deriv u) 0) - (r*deriv u 0)^2) 0 := by
  have h' : ContDiffAt ℝ 1 (deriv u) 0 :=
    (h.fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  have he := (((h'.differentiableAt le_rfl).hasDerivAt.const_mul r).neg).div
    (((h.differentiableAt (by norm_num)).hasDerivAt.const_mul r).const_sub 1)
    (by simp [hu])
  unfold d
  convert he using 1
  simp [hu]
  ring

theorem celda (n : ℕ) {q : ℝ → ℝ} (h : ContDiffAt ℝ 2 q 0) :
    let u := fun t => (n:ℝ)*t*q t
    (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => g 4 u s - 4*g 1 u s)
       (d 4 u t - 4*d 1 u t) t) ∧
    (d 4 u 0 - 4*d 1 u 0 = 0) ∧
    HasDerivAt (fun s => d 4 u s - 4*d 1 u s) (-12*(n:ℝ)^2*(q 0)^2) 0 := by
  intro u
  have hu : ContDiffAt ℝ 2 u 0 := (contDiffAt_const.mul contDiffAt_id).mul h
  have hz : u 0 = 0 := by simp [u]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [dg 4 hu hz,dg 1 hu hz] with x h4 h1
    exact h4.sub (h1.const_mul 4)
  · simp [d,hz]
  · have e : deriv u 0 = n * q 0 := by
      have a := (((hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)).mul
        (h.differentiableAt (by norm_num)).hasDerivAt).deriv
      simpa only [mul_one,mul_zero,zero_mul,add_zero] using a
    convert (dd 4 hu hz).sub ((dd 1 hu hz).const_mul 4) using 1
    rw [e]
    ring

end Segunda

open Segunda in
theorem localDos : LeyLocal := by
  intro n hn h
  let u (a : Ind n (raiz n)) (t : ℝ) := (n:ℝ)*t*familiaRaiz n t a
  let f (a : Ind n (raiz n)) (t : ℝ) :=
    if (inc n (raiz n) a).card = 4 then g 4 (u a) t - 4*g 1 (u a) t else 0
  let df (a : Ind n (raiz n)) (t : ℝ) :=
    if (inc n (raiz n) a).card = 4 then d 4 (u a) t - 4*d 1 (u a) t else 0
  let p (a : Ind n (raiz n)) := if (inc n (raiz n) a).card = 4 then (familiaRaiz n 0 a)^2 else 0
  let c := -(1 / (2 * (n:ℝ)^2))
  have eq : campoL n = fun t => c * ∑ a : Ind n (raiz n), f a t := by
    funext t
    simp only [campoL,localEscala,c,f,g,u,mul_assoc,one_mul] <;> rfl
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a : Ind n (raiz n), HasDerivAt (f a) (df a t) t := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases ha : (inc n (raiz n) a).card = 4
    · simpa only [f,df,ha,if_true,u] using (celda n (h.suave a)).1
    · simp only [f,df,ha,if_false]
      exact Eventually.of_forall (fun t => hasDerivAt_const t (0:ℝ))
  have he : deriv (campoL n) =ᶠ[𝓝 (0:ℝ)] fun t => c * ∑ a : Ind n (raiz n), df a t := by
    filter_upwards [h0] with t ht
    rw [eq]
    exact ((HasDerivAt.sum (u:=univ) (A:=f) (A':=fun a => df a t)
      (fun a _ => ht a)).const_mul c).deriv
  have hz (a : Ind n (raiz n)) : df a 0 = 0 := by
    unfold df
    split
    · exact (celda n (h.suave a)).2.1
    · rfl
  have h₂ (a : Ind n (raiz n)) : HasDerivAt (df a) (-12*(n:ℝ)^2*p a) 0 := by
    by_cases ha : (inc n (raiz n) a).card = 4
    · simpa only [df,p,ha,if_true,u] using (celda n (h.suave a)).2.2
    · simp only [df,p,ha,if_false,mul_zero]
      exact hasDerivAt_const _ _
  have hd := (((HasDerivAt.sum (u:=univ) (A:=df) (A':=fun a => -12*(n:ℝ)^2*p a)
    (fun a _ => h₂ a)).const_mul c).congr_of_eventuallyEq he).deriv
  change iteratedDeriv 1 (campoL n) 0 / (Nat.factorial 1 : ℝ) = 0 ∧
    iteratedDeriv 2 (campoL n) 0 / (Nat.factorial 2 : ℝ) = _
  constructor
  · rw [iteratedDeriv_one,he.eq_of_nhds]
    simp [hz]
  · have hs : ∑ a : Ind n (raiz n), p a = M₂fis n := by
      simp only [M₂fis,casillasDos,p,familiaRaiz,mul_zero] <;> rfl
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hd,← Finset.mul_sum,hs]
    have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold c
    norm_num [Nat.factorial]
    field_simp
    <;> ring

end
end ReinasPuente
