import ReinasC2Comparacion

/-! Sustitución por un polinomio en la masa no vacía de una cara.
La suma de Möbius se corta por soportes, antes de estimar el error. -/
namespace ReinasC2Conjunto.Log
open Finset ReinasC2Soportes ReinasC2Paso ReinasC2Avance ReinasEmpareja ReinasCierreDos
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {s d : ℕ} {A Y : Finset (Sitio s)} {C σ a γ : ℝ}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
  {D : Sitio s → Sitio s → Prop} {f : ReinasC2Paso.Campo.Escalar s}

def logPol (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range k, (-1 : ℝ)^i * x^(i+1) / ((i:ℝ)+1)

def x (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (f : ReinasC2Paso.Campo.Escalar s) (Y : Finset (Sitio s)) : ℝ :=
  ∑ U ∈ Y.powerset.erase ∅, Coef.pieza M D f U

def pol (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (f : ReinasC2Paso.Campo.Escalar s) (d : ℕ) (Y : Finset (Sitio s)) : ℝ :=
  logPol (3*d) (x M D f Y)

theorem masa (hv : f ∅ = 0) :
    Bloque.masa M D f Y = 1 + x M D f Y := by
  have h : (∅ : Finset (Sitio s)) ∈ Y.powerset := by simp
  rw [Bloque.masa,x,sum_erase_eq_sub h,Coef.vacia M D hv]
  ring

theorem resto {z r : ℝ} (hz : |z| ≤ r) (hr : r ≤ 1/2) (k : ℕ) :
    |Real.log (1+z) - logPol k z| ≤ 2*r^k := by
  have hr₀ := (abs_nonneg z).trans hz
  have hu : |z| < 1 := by linarith only [hz,hr]
  have eq : (∑ i ∈ range k, (-z)^(i+1) / ((i:ℝ)+1)) = -logPol k z := by
    rw [logPol,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show -z = (-1:ℝ)*z by ring,mul_pow,pow_succ (-1:ℝ)]
    ring
  have h := Real.abs_log_sub_add_sum_range_le (x:=-z) (by rwa [abs_neg]) k
  rw [eq,sub_neg_eq_add,abs_neg,add_comm (-logPol k z),← sub_eq_add_neg] at h
  refine h.trans ((div_le_iff₀ (sub_pos.mpr hu)).mpr ?_)
  rw [pow_succ]
  have hp := pow_le_pow_left₀ (abs_nonneg z) hz k
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul hp (by linarith only [hz,hr]) (abs_nonneg _) (by positivity)

theorem pequena {q : ℝ} (hq : 0 ≤ q) (hY : Y.card ≤ d) (hl : (d:ℝ)*q ≤ 1/8)
    (hp : ∀ U ⊆ Y, |Coef.pieza M D f U| ≤ q^U.card) :
    |x M D f Y| ≤ 2*((d:ℝ)*q) := by
  have hc : (Y.card:ℝ)*q ≤ (d:ℝ)*q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY) hq
  unfold x
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (sum_le_sum fun U hU => hp U (mem_powerset.mp (mem_erase.mp hU).2)) ?_)
  have h0 : (∅ : Finset (Sitio s)) ∈ Y.powerset := by simp
  have total : (∑ U ∈ Y.powerset, q^U.card) = (1+q)^Y.card := by
    simpa only [Finset.prod_const] using (Finset.prod_one_add (f:=fun _ => q) Y).symm
  rw [sum_erase_eq_sub h0,total,card_empty,pow_zero]
  have hg := ReinasC2Soportes.Log.geometrica hq Y.card
  have hm : 0 < 1-(Y.card:ℝ)*q := by linarith only [hc,hl]
  apply le_of_mul_le_mul_left _ hm
  linarith only [hg,hc,show 0 ≤ (d:ℝ)*q by positivity,mul_le_mul_of_nonneg_right (hc.trans hl)
    (show 0 ≤ (d:ℝ)*q by positivity)]

theorem cara (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hg : Cortos.Gamma A M a γ f) (hv : f ∅ = 0)
    (hk : (d:ℝ) ≤ a*s) (hl : (d:ℝ)*(2*Real.exp 1*C/s) ≤ 1/8)
    (hy : Y ⊆ A) (hd : Y.card ≤ d) :
    |Bloque.aprox M D f Y - pol M D f d Y| ≤
      2*(2*((d:ℝ)*(2*Real.exp 1*C/s)))^(3*d) := by
  have hC := zero_le_one.trans he.1.uno
  rw [Bloque.aprox,masa hv,pol]
  apply resto _ (by linarith only [hl])
  refine pequena (by positivity) hd hl fun U hu => ?_
  exact Coef.cotaPieza he hσ hg hv U (hu.trans hy)
    ((Nat.cast_le.mpr ((card_le_card hu).trans hd)).trans hk)

theorem total (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hg : Cortos.Gamma A M a γ f) (hv : f ∅ = 0)
    (hk : (d:ℝ) ≤ a*s) (hl : (d:ℝ)*(2*Real.exp 1*C/s) ≤ 1/8) :
    |Conteo.corte A D (Bloque.aprox M D f) d - Conteo.corte A D (pol M D f d) d| ≤
      2*(2*(1+(s:ℝ)^2)*(2*((d:ℝ)*(2*Real.exp 1*C/s)))^3)^d := by
  let r := 2*((d:ℝ)*(2*Real.exp 1*C/s))
  have hC := zero_le_one.trans he.1.uno
  have hr : 0 ≤ r := by unfold r; positivity
  have h := Conteo.transfiere (A:=A) (D:=D) (d:=d) (f:=Bloque.aprox M D f)
    (g:=pol M D f d) (ε:=r^(3*d)/2) (by positivity) (fun Y hy hd => by
      refine (cara he hσ hg hv hk hl hy hd).trans ?_
      unfold r
      exact le_of_eq (by ring))
  refine h.trans (le_of_eq ?_)
  change 4*(2:ℝ)^d * (1+(s:ℝ)^2)^d * (r^(3*d)/2) = 2*(2*(1+(s:ℝ)^2)*r^3)^d
  rw [pow_mul r,mul_pow (2*(1+(s:ℝ)^2)) (r^3) d,mul_pow (2:ℝ) (1+(s:ℝ)^2) d]
  ring

end
end ReinasC2Conjunto.Log
