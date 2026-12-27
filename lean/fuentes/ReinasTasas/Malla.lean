import ReinasTramo
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}

/-- El potencial de línea se congela en t. El emparejamiento con
la masa sigue siendo constante al variar el parámetro. -/
theorem potencialEnT {t : ℝ} (ht : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t)) :
    ∃ w : Fin (raiz n).card → ℝ, ∀ a : Ind n (raiz n),
      Real.log (familiaRaiz n t a) + ((inc n (raiz n) a).card : ℝ) +
       (if (inc n (raiz n) a).card = 4 then 3 * Real.log (1-n*t*familiaRaiz n t a) else 0) =
        ReinasMascara.lectura (inc n (raiz n)) w a := by
  obtain ⟨w,hw⟩ := ht.estacion
  refine ⟨fun i => w i + 1, fun a => ?_⟩
  have he := congrArg Real.log (hw a)
  rw [Real.log_exp] at he
  have hl : ReinasMascara.lectura (inc n (raiz n)) (fun i => w i + 1) a =
      ReinasMascara.lectura (inc n (raiz n)) w a + ((inc n (raiz n) a).card : ℝ) := by
    simp [ReinasMascara.lectura,sum_add_distrib]
  rw [hl,← he]
  split_ifs with h
  · have hv : 0 < 1-(n:ℝ)*t*familiaRaiz n t a := by linarith only [ht.rango a h]
    rw [Real.log_mul (ht.pos a).ne' (pow_ne_zero 3 hv.ne'),Real.log_pow]
    push_cast
    ring
  · ring

/-- Cancelación de la derivada implícita en un átomo de cualquier tipo. -/
theorem atomEnT (hn : 0 < n) {q : ℝ → ℝ} {t v : ℝ} (ht : t ≠ 0)
    (hq : HasDerivAt q v t) (hp : 0 < q t) {m : ℕ} (hm : m = 1 ∨ m = 4)
    (hr : m = 4 → 4*((n:ℝ)*t)*q t < 1) :
    HasDerivAt (fun s => (if m = 4 then -q s*Real.log (q s) + tresLineas n s (q s)
      else -q s*Real.log (q s)) + q s * (Real.log (q t) + (m:ℝ) +
       (if m = 4 then 3 * Real.log (1-n*t*q t) else 0)))
      ((-3/(n:ℝ))/(t*t) * (if m = 4 then Real.log (1-n*t*q t) + n*t*q t else 0)) t := by
  have hq' := hq.neg.mul (hq.log hp.ne')
  rcases hm with rfl|rfl
  · simp only [show ¬(1:ℕ) = 4 by decide,if_false]
    convert hq'.add (hq.mul_const (Real.log (q t) + ((1:ℕ):ℝ) + 0)) using 1
    norm_num
    field_simp
    ring
  · have hN : (n:ℝ) ≠ 0 := by positivity
    have h₁ : 1-(n:ℝ)*t*q t ≠ 0 := ne_of_gt (by linarith only [hr rfl])
    have hd := (hasDerivAt_id' t).const_mul (n:ℝ)
    have ha := (hd.mul hq).const_sub 1
    have hb := (((hasDerivAt_const t (3:ℝ)).div hd (mul_ne_zero hN ht)).mul ha).mul (ha.log h₁)
    simp only [if_true]
    refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun s => -q s*Real.log (q s) +
      (3/((n:ℝ)*s)*(1-n*s*q s)*Real.log (1-n*s*q s)) +
      q s * (Real.log (q t) + ((4:ℕ):ℝ) + 3*Real.log (1-n*t*q t))) ?_
    · convert (hq'.add hb).add (hq.mul_const (Real.log (q t) + ((4:ℕ):ℝ) +
        3*Real.log (1-n*t*q t))) using 1
      push_cast
      field_simp
      ring
    · filter_upwards [eventually_ne_nhds ht] with s hs
      simp only [tresLineas,if_neg hs]

def escalarT (n : ℕ) (a : Ind n (raiz n)) (t : ℝ) := (n:ℝ)*t*familiaRaiz n t a
def interiorT (n : ℕ) := univ.filter (fun a : Ind n (raiz n) => (inc n (raiz n) a).card = 4)
def restoLog (u : ℝ → ℝ) (t : ℝ) := Real.log (1-u t) + u t

/-- Envolvente de la entropía física en el germen completo.
La multiplicación por t² elimina la singularidad sin elegir una
extensión de las derivadas del potencial de líneas. -/
theorem envolvente (hn : 128 ≤ n) :
    (fun t => t*(t*deriv (entropiaEscala n) t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => (-3/(n:ℝ)) * ∑ a ∈ interiorT n, restoLog (escalarT n a) t := by
  have hP : ∀ᶠ t : ℝ in 𝓝 0, EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) ReinasMomentos.analiticaP.1] with t ht
    exact (existeEscalaDisco hn t (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le)).1
  have hD : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, AnalyticAt ℝ (fun s => familiaRaiz n s a) t :=
    Filter.eventually_all.mpr (fun a => (fisAnalitica hn a).eventually_analyticAt)
  filter_upwards [eventually_eventually_nhds.mpr hP,hD] with t ht hd
  by_cases ht0 : t = 0
  · simp [ht0,escalarT,restoLog]
  have hp := ht.self_of_nhds
  obtain ⟨w,hw⟩ := potencialEnT hp
  let A (a : Ind n (raiz n)) (s : ℝ) :=
    (if (inc n (raiz n) a).card = 4 then
      -familiaRaiz n s a * Real.log (familiaRaiz n s a) + tresLineas n s (familiaRaiz n s a)
     else -familiaRaiz n s a * Real.log (familiaRaiz n s a)) +
      familiaRaiz n s a * ReinasMascara.lectura (inc n (raiz n)) w a
  let B (a : Ind n (raiz n)) := (-3/(n:ℝ))/(t*t) *
    (if (inc n (raiz n) a).card = 4 then restoLog (escalarT n a) t else 0)
  have hA (a : Ind n (raiz n)) : HasDerivAt (A a) (B a) t := by
    unfold A B
    rw [← hw a]
    exact atomEnT (by omega) ht0 (hd a).differentiableAt.hasDerivAt (hp.pos a)
      (soporte n (raiz n) a).2.1 (hp.rango a)
  have hs : HasDerivAt (fun s => ∑ a, A a s) (∑ a, B a) t :=
    HasDerivAt.sum (A := A) (A' := B) fun a _ => hA a
  have he : HasDerivAt (entropiaEscala n) (∑ a, B a) t := by
    refine (hs.sub_const (∑ j, w j)).congr_of_eventuallyEq ?_
    filter_upwards [ht] with s h
    have hc : ∑ a, familiaRaiz n s a * ReinasMascara.lectura (inc n (raiz n)) w a =
        ∑ j, w j := by
      rw [ReinasMascara.parMargen (J := univ) (fun _ _ => subset_univ _)]
      refine sum_congr rfl (fun j hj => ?_)
      rw [ReinasMascara.margen,h.eq j hj,one_mul]
    simp only [A,sum_add_distrib,hc,add_sub_cancel_right,entropiaEscala]
  rw [he.deriv,interiorT,sum_filter]
  unfold B
  rw [← mul_sum]
  field_simp
  ring

end
end ReinasTasas

