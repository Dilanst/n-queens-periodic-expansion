import ReinasPuente.ImplicitaMeta

namespace ReinasPuente
open Finset ReinasFila.Fisico ReinasTrayecto ReinasMascara
noncomputable section
set_option maxHeartbeats 2200000

/-- Un punto fijo produce una solución de las ecuaciones estacionarias.
La parte proyectada tiene todos los márgenes nulos y la parte sustraída
al proyectar da exactamente la corrección de los potenciales de línea.
El argumento vale también para parámetros negativos en el rango indicado. -/
theorem recupera {n : ℕ} {q : VectorR n} {P : VectorR n →L[ℝ] VectorR n}
    {x : VectorR n} {t : ℝ} (hq : EsPunto n (raiz n) 0 q) (hp : EsProyector n q P)
    (hx : x = fijaR n q P (t,x)) (ha : ∀ a, 0 < q a + P x a)
    (hb : ∀ a, 4*((n:ℝ)*t)*(q a + P x a) < 1) :
    EsPunto n (raiz n) ((n:ℝ)*t) (fun a => q a + P x a) := by
  obtain ⟨hz,w,hw⟩ := hp x
  obtain ⟨v,hv⟩ := hq.estacion
  refine ⟨ha,?_,fun a _ => hb a,v-w,?_⟩
  · intro i hi
    change (∑ a ∈ univ.filter (fun a => i ∈ inc n (raiz n) a), (q a + P x a)) = 1
    rw [sum_add_distrib,hz,add_zero]
    exact hq.eq i hi
  intro a
  have h₀ : q a = Real.exp (ReinasMascara.lectura (inc n (raiz n)) v a) := by
    simpa using hv a
  have hl₀ : Real.log (q a) = ReinasMascara.lectura (inc n (raiz n)) v a :=
    (congrArg Real.log h₀).trans (Real.log_exp _)
  let e := if (inc n (raiz n) a).card = 4 then
      3 * Real.log (1 - (n:ℝ)*t*(q a + P x a)) else 0
  have h₁ : x a = P x a - q a * (Real.log (q a + P x a) - Real.log (q a) + e) :=
    congrFun hx a
  have h₂ : Real.log (q a + P x a) - Real.log (q a) + e =
      -ReinasMascara.lectura (inc n (raiz n)) w a := by
    apply mul_left_cancel₀ (hq.pos a).ne'
    rw [mul_neg,← hw a]
    linarith only [h₁]
  have h₃ : ReinasMascara.lectura (inc n (raiz n)) (v-w) a =
      Real.log (q a + P x a) + e := by
    have es : ReinasMascara.lectura (inc n (raiz n)) (v-w) a =
        ReinasMascara.lectura (inc n (raiz n)) v a -
          ReinasMascara.lectura (inc n (raiz n)) w a := by
      simp only [ReinasMascara.lectura,Pi.sub_apply,sum_sub_distrib]
    rw [es,← hl₀]
    linarith only [h₂]
  rw [h₃]
  by_cases h : (inc n (raiz n) a).card = 4
  · have hpos : 0 < 1 - (n:ℝ)*t*(q a + P x a) := by linarith only [hb a]
    have hl : Real.log ((q a + P x a)*(1 - (n:ℝ)*t*(q a + P x a))^3) =
        Real.log (q a + P x a) + e := by
      rw [Real.log_mul (ha a).ne' (pow_ne_zero 3 hpos.ne'),Real.log_pow]
      norm_num [e,h]
    rw [if_pos h,← hl, Real.exp_log (mul_pos (ha a) (pow_pos hpos 3))]
  · simp [e,h,Real.exp_log (ha a)]

end
end ReinasPuente

