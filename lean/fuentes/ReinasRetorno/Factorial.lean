import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import ReinasRetorno.Caras

/-! El salto del factor factorial se estima directamente en el disco de
radio s/2. La normalización B = 1/s recupera la potencia que se gasta al
retirar un elemento de la diferencia activa. -/
namespace ReinasRetorno.Factorial
open Finset Metric ReinasTerna ReinasInserta
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {κ : Type} {s : ℝ} {T : Finset κ}

def campo (s : ℝ) (z : ℂ) := -Complex.log (1 + -(z / (s:ℂ)))

theorem mitad (hs : 0 < s) {z : ℂ} (hz : z ∈ ball (0:ℂ) (1/2*s)) :
    ‖-(z/(s:ℂ))‖ < 1/2 := by
  rw [norm_neg,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le, div_lt_iff₀ hs]
  rwa [mem_ball,dist_zero_right] at hz

theorem analitica (hs : 0 < s) : AnalyticOnNhd ℂ (campo s) (ball 0 (1/2*s)) := by
  intro z hz
  have ht : AnalyticAt ℂ (fun x : ℂ => 1 + -(x / (s:ℂ))) z := by
    simp only [div_eq_mul_inv]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const).neg
  refine (ht.clog ?_).neg
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.add_re,Complex.one_re]
  linarith only [(abs_le.mp (Complex.abs_re_le_norm (-(z/(s:ℂ))))).1,mitad hs hz]

theorem valor {h : ℝ} (hs : 0 < s) (hh : h < s) :
    Real.exp (campo s (h:ℂ)).re = s/(s-h) := by
  have hp : 0 < 1 + -(h/s) := by linarith only [(div_lt_one hs).mpr hh]
  have he : (1 + -((h:ℂ)/(s:ℂ))) = ((1 + -(h/s):ℝ):ℂ) := by simp
  rw [campo,he,← Complex.ofReal_log hp.le,Complex.neg_re,Complex.ofReal_re,Real.exp_neg,Real.exp_log hp]
  rw [show 1 + -(h/s) = (s-h)/s by field_simp <;> ring,inv_div]

theorem paso (hs : 2 ≤ s) (hc : 8*(T.card:ℝ) ≤ s) (ht : 1 < T.card) :
    |diferenciaActiva (fun U => Real.log (s/(s-(U.card:ℝ)))) T| ≤
      4 * (T.card.factorial:ℝ) * (Borrado.radio 4/s)^T.card := by
  have hpos : 0 < s := by linarith
  let P := fun U : Finset κ => s/(s-(U.card:ℝ))
  have ha : Borrado.Aproxima T (fun U => Real.log (P U)) (2*(1/s)) 4 s := by
    refine Caras.aproxima (fun _ => 1) (by intros; norm_num)
      (fun _ => (1:ℂ)) (campo s) (by positivity) (by linarith)
      (k:=1) (by norm_num) (c:=1/2) (by norm_num) (by norm_num) (by norm_num) ht
      (by linarith only [hc]) (by intros; simp) (analitica hpos) ?_ ?_ ?_
    · intro z hz
      rw [campo,norm_neg,one_div,inv_mul_cancel₀ hpos.ne']
      exact (Complex.norm_log_one_add_half_le_self (mitad hpos hz).le).trans
        (by linarith only [mitad hpos hz])
    · exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith))).trans
        (one_div_le_one_div_of_le (by norm_num) hs)
    · intro U hu
      have hcard : (U.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card hu)
      have hu' : (U.card:ℝ) < s := by linarith
      refine ⟨0,by rw [abs_zero]; positivity,?_⟩
      simp only [prod_const_one,sum_const,nsmul_eq_mul,mul_one,one_mul,add_zero,
        P,← Complex.ofReal_natCast,valor hpos hu']
  have he := Borrado.menor ha (card_pos.mp (by omega)) hpos (by norm_num) (by positivity)
  refine he.trans_eq ?_
  have hr : T.card - 1 + 1 = T.card := by omega
  rw [show (Borrado.radio 4/s)^T.card =
    (Borrado.radio 4/s)^(T.card-1)*(Borrado.radio 4/s) by rw [← pow_succ,hr]]
  ring

end
end ReinasRetorno.Factorial
