import ReinasTasas.Malla
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}

variable {f g : ℝ → ℝ}

def dM (k : ℕ) (f : ℝ → ℝ) := iteratedDeriv k f 0

theorem dMc (k : ℕ) (h : f =ᶠ[𝓝 (0:ℝ)] g) : dM k f = dM k g :=
  h.iteratedDeriv_eq k

theorem dM0 (f : ℝ → ℝ) : dM 0 f = f 0 := by simp [dM]

theorem dMs (k : ℕ) (f : ℝ → ℝ) : dM (k+1) f = dM k (deriv f) := by
  rw [dM,dM,iteratedDeriv_succ']

theorem dMadd (k : ℕ) (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    dM k (fun t => f t + g t) = dM k f + dM k g :=
  iteratedDeriv_add (hf.contDiffAt) (hg.contDiffAt)

theorem dMsub (k : ℕ) (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    dM k (fun t => f t - g t) = dM k f - dM k g :=
  iteratedDeriv_sub (hf.contDiffAt) (hg.contDiffAt)

theorem dMmul (k : ℕ) (r : ℝ) (hf : AnalyticAt ℝ f 0) :
    dM k (fun t => r*f t) = r*dM k f := iteratedDeriv_const_mul hf.contDiffAt r

theorem dMsum {α : Type} (s : Finset α) (u : α → ℝ → ℝ) (k : ℕ)
    (h : ∀ a, AnalyticAt ℝ (u a) 0) :
    dM k (fun t => ∑ a ∈ s, u a t) = ∑ a ∈ s, dM k (u a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have he := dMmul k 0 (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0)
    simpa using he
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [dMadd k (h a) (Finset.analyticAt_sum (f:=u) s (fun i _ => h i)),ih]

/-- Regla para elevar en un grado la incógnita sin diferenciación simbólica. -/
theorem dMt (k : ℕ) (hf : AnalyticAt ℝ f 0) :
    dM (k+1) (fun t => t*f t) = ((k:ℝ)+1)*dM k f := by
  induction k generalizing f with
  | zero => simpa [dM] using ((hasDerivAt_id' (0:ℝ)).mul hf.differentiableAt.hasDerivAt).deriv
  | succ k ih =>
    have he : deriv (fun t => t*f t) =ᶠ[𝓝 (0:ℝ)] fun t => f t + t*deriv f t := by
      filter_upwards [hf.eventually_analyticAt] with t ht
      simpa using ((hasDerivAt_id' t).mul ht.differentiableAt.hasDerivAt).deriv
    have ha : AnalyticAt ℝ (fun t => t*deriv f t) 0 := analyticAt_id.fun_mul hf.deriv
    rw [dMs (k+1),dMc _ he,dMadd _ hf ha,ih hf.deriv,dMs k f]
    push_cast
    ring

theorem dMprod (k : ℕ) (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    dM (k+1) (fun t => f t * g t) =
      dM k (fun t => deriv f t*g t) + dM k (fun t => f t*deriv g t) := by
  have he : deriv (fun t => f t*g t) =ᶠ[𝓝 (0:ℝ)] fun t => deriv f t*g t + f t*deriv g t := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht hu
    exact (ht.differentiableAt.hasDerivAt.mul hu.differentiableAt.hasDerivAt).deriv
  rw [dMs,dMc _ he,dMadd k (hf.deriv.fun_mul hg) (hf.fun_mul hg.deriv)]

theorem dMp1 (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    dM 1 (fun t => f t*g t) = dM 1 f*g 0 + f 0*dM 1 g := by
  rw [dMprod 0 hf hg,dMs 0 f,dMs 0 g,dM0,dM0,dM0,dM0]

theorem dMp2 (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    dM 2 (fun t => f t*g t) = dM 2 f*g 0 + 2*dM 1 f*dM 1 g + f 0*dM 2 g := by
  rw [dMprod 1 hf hg,dMp1 hf.deriv hg,dMp1 hf hg.deriv]
  simp only [dMs 1,dMs 0,dM0]
  ring

theorem dMp3 (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    dM 3 (fun t => f t*g t) = dM 3 f*g 0 + 3*dM 2 f*dM 1 g +
      3*dM 1 f*dM 2 g + f 0*dM 3 g := by
  rw [dMprod 2 hf hg,dMp2 hf.deriv hg,dMp2 hf hg.deriv]
  simp only [dMs 2,dMs 1,dMs 0,dM0]
  ring

end
end ReinasTasas

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}

variable {u : ℝ → ℝ}

theorem analiticaR (h : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    AnalyticAt ℝ (restoLog u) 0 :=
  ((analyticAt_const.fun_sub h).log (by simp [hz])).fun_add h

/-- La identidad R' = u R' − u u' permite derivar sin denominadores. -/
theorem ordenR (h : AnalyticAt ℝ u 0) (hz : u 0 = 0) (k : ℕ) :
    dM (k+1) (restoLog u) = dM k (fun t => u t * deriv (restoLog u) t) -
      dM k (fun t => u t * deriv u t) := by
  have he : deriv (restoLog u) =ᶠ[𝓝 (0:ℝ)]
      fun t => u t*deriv (restoLog u) t - u t*deriv u t := by
    have hv : ∀ᶠ t : ℝ in 𝓝 0, 1-u t ≠ 0 :=
      (continuousAt_const.sub h.continuousAt).eventually_ne (by simp [hz])
    filter_upwards [hv,h.eventually_analyticAt] with t ht ha
    have hu := ha.differentiableAt.hasDerivAt
    have hl : deriv (restoLog u) t = -deriv u t / (1-u t) + deriv u t :=
      (((hu.const_sub 1).log ht).add hu).deriv
    rw [hl]
    field_simp
    ring
  rw [dMs,dMc _ he,dMsub _ (h.fun_mul (analiticaR h hz).deriv) (h.fun_mul h.deriv)]

theorem ordenesR (h : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    dM 3 (restoLog u) = -3*dM 1 u*dM 2 u - 2*(dM 1 u)^3 ∧
    dM 4 (restoLog u) = -4*dM 1 u*dM 3 u - 3*(dM 2 u)^2 -
      12*(dM 1 u)^2*dM 2 u - 6*(dM 1 u)^4 := by
  have ha := (analiticaR h hz).deriv
  have h₁ : deriv (restoLog u) 0 = 0 := by
    simpa only [dM0,dMs 0,hz,zero_mul,sub_zero] using (ordenR h hz 0)
  have h₂ : dM 1 (deriv (restoLog u)) = -(dM 1 u)^2 := by
    rw [← dMs 1,ordenR h hz 1,dMp1 h ha,dMp1 h h.deriv,h₁,hz]
    simp only [dMs 0,dM0]
    ring
  have h₃ : dM 3 (restoLog u) = -3*dM 1 u*dM 2 u - 2*(dM 1 u)^3 := by
    rw [ordenR h hz 2,dMp2 h ha,dMp2 h h.deriv,hz,h₁,h₂]
    simp only [dMs 1,dMs 0,dM0]
    ring
  refine ⟨h₃,?_⟩
  rw [ordenR h hz 3,dMp3 h ha,dMp3 h h.deriv,hz,h₁,h₂,← dMs 2 (restoLog u),h₃]
  simp only [dMs 2,dMs 1,dMs 0,dM0]
  ring

theorem analiticaT (hn : 128 ≤ n) (a : Ind n (raiz n)) :
    AnalyticAt ℝ (escalarT n a) 0 :=
  (analyticAt_const.fun_mul analyticAt_id).fun_mul (fisAnalitica hn a)

theorem analiticaH (hn : 128 ≤ n) : AnalyticAt ℝ (entropiaEscala n) 0 := by
  refine Finset.analyticAt_sum (f := fun a t => if (inc n (raiz n) a).card = 4 then
    -(familiaRaiz n t a) * Real.log (familiaRaiz n t a) + tresLineas n t (familiaRaiz n t a)
    else -(familiaRaiz n t a) * Real.log (familiaRaiz n t a)) univ ?_
  intro a _
  have h := fisAnalitica hn a
  have hx := h.fun_neg.fun_mul (h.log ((perfilOrigen hn).pos a))
  by_cases ha : (inc n (raiz n) a).card = 4
  · simp only [ha,if_true]
    exact hx.fun_add (regularTres (by omega) h)
  · simpa only [ha,if_false] using hx

/-- Fórmula de la parte entrópica a cualquier orden. -/
theorem ordenH (hn : 128 ≤ n) (k : ℕ) :
    dM (k+1) (entropiaEscala n) =
      (-3/(n:ℝ)) * (∑ a ∈ interiorT n, dM (k+2) (restoLog (escalarT n a))) /
      (((k:ℝ)+2)*((k:ℝ)+1)) := by
  have hr (a : Ind n (raiz n)) := analiticaR (analiticaT hn a) (by simp [escalarT])
  have hh := (analiticaH hn).deriv
  have he := dMc (k+2) (envolvente hn)
  have ha : AnalyticAt ℝ (fun t => t * deriv (entropiaEscala n) t) 0 := analyticAt_id.fun_mul hh
  rw [dMt (k+1) ha,dMt k hh,← dMs k,
    dMmul _ _ (Finset.analyticAt_sum (f:=fun a => restoLog (escalarT n a))
      (interiorT n) (fun a _ => hr a)),dMsum _ _ _ hr] at he
  rw [← he]
  push_cast
  field_simp
  ring

def cuatroT (u : ℝ → ℝ) (t : ℝ) := 4*u t

theorem ordenL (hn : 128 ≤ n) (k : ℕ) :
    dM k (campoL n) = -(1/(2*(n:ℝ)^2)) * ∑ a ∈ interiorT n,
      (dM k (restoLog (cuatroT (escalarT n a))) - 4*dM k (restoLog (escalarT n a))) := by
  let u := escalarT n
  let v := fun a => cuatroT (u a)
  let z := fun a t => restoLog (v a) t - 4*restoLog (u a) t
  have ha (a : Ind n (raiz n)) : AnalyticAt ℝ (restoLog (u a)) 0 :=
    analiticaR (analiticaT hn a) (by simp [u,escalarT])
  have hb (a : Ind n (raiz n)) : AnalyticAt ℝ (restoLog (v a)) 0 := by
    have hv : AnalyticAt ℝ (v a) 0 := analyticAt_const.fun_mul (analiticaT hn a)
    exact analiticaR hv (by simp [v,u,cuatroT,escalarT])
  have hc (a : Ind n (raiz n)) : AnalyticAt ℝ (fun t => 4*restoLog (u a) t) 0 :=
    analyticAt_const.fun_mul (ha a)
  have hz (a : Ind n (raiz n)) : AnalyticAt ℝ (z a) 0 := (hb a).fun_sub (hc a)
  have he : campoL n = fun t => -(1/(2*(n:ℝ)^2)) * ∑ a ∈ interiorT n, z a t := by
    funext t
    rw [campoL,localEscala,interiorT,sum_filter]
    congr 1
    apply sum_congr rfl
    intro a _
    split_ifs
    · simp only [z,v,u,restoLog,cuatroT,escalarT,← mul_assoc]
      ring
    · rfl
  rw [he,dMmul _ _ (Finset.analyticAt_sum (f:=z) (interiorT n) (fun a _ => hz a)),
    dMsum _ _ _ hz]
  congr 1
  refine sum_congr rfl (fun a _ => ?_)
  unfold z
  rw [dMsub k (hb a) (hc a),dMmul k 4 (ha a)]

theorem dMdiv {f : ℝ → ℝ} (k : ℕ) (c : ℝ) (hf : AnalyticAt ℝ f 0) :
    dM k (fun t => f t/c) = dM k f / c := by
  simpa only [div_eq_inv_mul] using dMmul k c⁻¹ hf

theorem ordenJ (hn : 128 ≤ n) (hj : AnalyticAt ℝ (campoJ n) 0) (k : ℕ) :
    dM k (campoJ n) = dM k (entropiaEscala n) / (n:ℝ) -
      dM k (diagEscala n)/(2*(n:ℝ)) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hH := analiticaH hn
  have hA : AnalyticAt ℝ (fun t => entropiaEscala n t / n) 0 :=
    hH.fun_div analyticAt_const hn'
  have hB : AnalyticAt ℝ (fun t => diagEscala n t/(2*(n:ℝ))) 0 := by
    apply (hA.fun_sub hj).congr
    exact Eventually.of_forall (fun t => by simp [campoJ])
  have hD : AnalyticAt ℝ (diagEscala n) 0 := by
    have ha : AnalyticAt ℝ (fun t => 2*(n:ℝ)*(diagEscala n t/(2*(n:ℝ)))) 0 :=
      analyticAt_const.fun_mul hB
    apply ha.congr
    exact Eventually.of_forall (fun t => by field_simp)
  change dM k (fun t => entropiaEscala n t / n - diagEscala n t/(2*(n:ℝ))) = _
  rw [dMsub _ hA hB,dMdiv _ _ hH,dMdiv _ _ hD]

def pieza (k : ℕ) (u : ℝ → ℝ) : ℝ :=
  (dM (k+2) (restoLog (cuatroT u))/2 + (3/((k:ℝ)+1)-2)*dM (k+2) (restoLog u)) /
    ((k+2).factorial:ℝ)

def matrizT (k n : ℕ) : ℝ :=
  dM (k+1) (diagEscala n) / (2*(n:ℝ)*((k+1).factorial:ℝ)) + bfis.coef k n

/-- Separación exacta a cualquier orden en la suma por casillas y la
respuesta matricial. La corrección local absorbe la parte entrópica. -/
theorem ordenFila (hn : 128 ≤ n) (hj : AnalyticAt ℝ (campoJ n) 0) (k : ℕ) :
    estacionarios Efis Lfis bfis k n =
      (∑ a ∈ interiorT n, pieza k (escalarT n a)) / (n:ℝ)^2 + matrizT k n := by
  change -(dM (k+1) (campoJ n) / ((k+1).factorial:ℝ)) -
    (dM (k+2) (campoL n) / ((k+2).factorial:ℝ)) + bfis.coef k n = _
  rw [ordenJ hn hj,ordenH hn,ordenL hn]
  unfold matrizT pieza
  rw [← sum_div,sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib,← mul_sum]
  rw [Nat.factorial_succ (k+1)]
  push_cast
  have hn' : 0 < (n:ℝ) := by positivity
  have hf : 0 < ((k+1).factorial:ℝ) := by positivity
  field_simp
  ring

def polUno (x v _w : ℝ) : ℝ := -(15*x*v + 21*x^3)/2
def polDos (x v w : ℝ) : ℝ := -(7/2)*(x*w + v^2) - 31*x^2*v - 127/4*x^4

theorem dosPiezas {p : ℝ → ℝ} (h : AnalyticAt ℝ p 0) :
    pieza 1 (fun t => t*p t) = polUno (p 0) (dM 1 p) (dM 2 p) ∧
    pieza 2 (fun t => t*p t) = polDos (p 0) (dM 1 p) (dM 2 p) := by
  have ht : AnalyticAt ℝ (fun t => t*p t) 0 := analyticAt_id.fun_mul h
  have h4 : AnalyticAt ℝ (cuatroT (fun t => t*p t)) 0 := analyticAt_const.fun_mul ht
  obtain ⟨h₁,h₂⟩ := ordenesR ht (by simp)
  obtain ⟨h₃,h₄⟩ := ordenesR h4 (by simp [cuatroT])
  constructor
  · unfold pieza polUno
    rw [h₃,h₁]
    unfold cuatroT
    rw [dMmul 1 _ ht,dMmul 2 _ ht,dMt 1 h,dMt 0 h,dM0]
    norm_num [Nat.factorial]
    ring
  · unfold pieza polDos
    rw [h₄,h₂]
    unfold cuatroT
    rw [dMmul 1 _ ht,dMmul 2 _ ht,dMmul 3 _ ht,dMt 2 h,dMt 1 h,dMt 0 h,dM0]
    norm_num [Nat.factorial]
    ring

def perfM (n : ℕ) (a : Ind n (raiz n)) (t : ℝ) := (n:ℝ)*familiaRaiz n t a

def mediaM (P : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ a ∈ interiorT n, P (perfM n a 0) (dM 1 (perfM n a)) (dM 2 (perfM n a))) / (n:ℝ)^2

def filaUno (n : ℕ) := mediaM polUno n + matrizT 1 n
def filaDos (n : ℕ) := mediaM polDos n + matrizT 2 n

theorem dosFilas :
    ∀ᶠ n : ℕ in atTop, estacionarios Efis Lfis bfis 1 n = filaUno n ∧
      estacionarios Efis Lfis bfis 2 n = filaDos n := by
  filter_upwards [eventually_ge_atTop 128,regularEventual] with n hn hr
  have h (a : Ind n (raiz n)) : AnalyticAt ℝ (perfM n a) 0 :=
    analyticAt_const.fun_mul (fisAnalitica hn a)
  have e (a : Ind n (raiz n)) : escalarT n a = fun t => t*perfM n a t := by
    funext t
    unfold escalarT perfM
    ring
  rw [ordenFila hn hr.1,ordenFila hn hr.1]
  unfold filaUno filaDos mediaM
  constructor
  · congr 2
    exact sum_congr rfl fun a _ => by rw [e a,(dosPiezas (h a)).1]
  · congr 2
    exact sum_congr rfl fun a _ => by rw [e a,(dosPiezas (h a)).2]

def MallaReducida : Prop :=
  ∃ d₀ d₁ : ℝ, Plano filaUno d₀ ∧ Tendsto filaDos atTop (𝓝 d₁)

theorem cambiaPlano {x y : ℕ → ℝ} {c : ℝ} (h : x =ᶠ[atTop] y) (hx : Plano x c) :
    Plano y c := by
  intro ε hε
  obtain ⟨N,hN⟩ := hx ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨max N M,fun n hn hp => ?_⟩
  rw [← hM n (le_of_max_le_right hn)]
  exact hN n (le_of_max_le_left hn) hp

theorem mallaIff : LeyFilasEstacionarias ↔ MallaReducida := by
  have e : estacionarios Efis Lfis bfis 1 =ᶠ[atTop] filaUno := dosFilas.mono fun _ h => h.1
  have f : estacionarios Efis Lfis bfis 2 =ᶠ[atTop] filaDos := dosFilas.mono fun _ h => h.2
  constructor
  · rintro ⟨a,b,h,g⟩
    exact ⟨a,b,cambiaPlano e h,g.congr' f⟩
  · rintro ⟨a,b,h,g⟩
    exact ⟨a,b,cambiaPlano e.symm h,g.congr' f.symm⟩

end
end ReinasTasas

