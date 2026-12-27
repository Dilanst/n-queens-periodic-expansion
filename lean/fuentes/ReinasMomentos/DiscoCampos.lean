import ReinasMomentos.DiscoCamposMeta
import ReinasMomentos.DiscoFisico
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}


theorem masasComplejas {x : Tabla n} (hn : 0 < n) (hx : Exacta x)
    (v : Indice n → ℂ) (a : Indice n → ℝ) (ha : a ∈ espacioNewton n) :
    ∑ i, (masas n i : ℂ) * masaC (levanta x) v i * (a i : ℂ) =
      ∑ i, (blancoNewton n i : ℂ) * (a i : ℂ) := by
  apply Complex.ext
  · have h := (cambioLineas hn hx (fun i => (v i).re)).2.1 a ha
    rw [Complex.re_sum,Complex.re_sum]
    simp only [masaC,proyC,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.add_re,Complex.sub_re,Complex.one_re,mul_zero,
      zero_mul,sub_zero]
    exact h
  · have h := (gramResolvente hn (levanta x) (fun i => (v i).im)).2 a ha
    rw [Complex.im_sum, Complex.im_sum]
    simp only [masaC,proyC,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
      Complex.add_im,Complex.sub_im,Complex.one_im,zero_add,add_zero,mul_zero,
      zero_mul,mul_sub,sub_mul,←mul_assoc,sum_sub_distrib,sum_const_zero]
    exact sub_eq_zero.mpr (by simpa only [←mul_assoc] using h.symm)

theorem campoFijoC {x : Tabla n} (hn : 0 < n) (hx : Exacta x) (t : ℂ) (v : Indice n → ℂ) :
    CampoC (levanta x) t v ↔ pasoC (levanta x) t v = v := by
  let y := levanta x
  have he (i : Indice n) :
      masaC y v i * (1 - t * (factorCelda i : ℂ) * masaC y v i)^3 =
        Complex.exp (potencialC y v i) ↔ pasoC y t v i = v i := by
    have hnz : (Real.exp (y i) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (y i)).ne'
    conv_rhs => rw [← mul_right_inj' hnz,← sub_eq_zero]
    conv_lhs => rw [← sub_eq_zero]
    suffices masaC y v i * (1-t*(factorCelda i:ℂ)*masaC y v i)^3 -
        Complex.exp (potencialC y v i) =
      -((Real.exp (y i) : ℂ) * pasoC y t v i - (Real.exp (y i) : ℂ) * v i) by
      rw [this,neg_eq_zero]
    unfold masaC potencialC pasoC cuboC colaC
    rw [sub_eq_add_neg (y i : ℂ),Complex.exp_add,Complex.ofReal_exp]
    ring
  constructor
  · exact fun h => funext fun i => (he i).mp (h.2.2.2 i)
  · intro hf
    refine ⟨?_,?_,masasComplejas hn hx v,fun i => (he i).mpr (congrFun hf i)⟩
    · simp only [potencialC,proyC,Complex.sub_re,Complex.ofReal_re]
      exact (espacioNewton n).sub_mem (raizTabla hx).1
        (gramResolvente hn y (fun i => (v i).re)).1
    · simp only [potencialC,proyC,Complex.sub_im,Complex.ofReal_im,zero_sub]
      exact (espacioNewton n).neg_mem (gramResolvente hn y (fun i => (v i).im)).1

theorem bandaCampos {x : Tabla n} (hn : 0 < n) (hx : Exacta x) (v : Indice n → ℂ)
    (hv : bolaC (radioC bajo alto) v) :
    let y := levanta x
    ∀ i, ‖potencialC y v i - (y i : ℂ)‖ ≤ 1/2 ∧
        bajo/2 ≤ ‖masaC y v i‖ ∧ ‖masaC y v i‖ ≤ 2 * alto := by
  intro y i
  have hR := (bolaCerrada bajoPos altoPos).1
  obtain ⟨hp,hr⟩ := bolaProyC hn bajoPos altoPos (bandaLevanta hx) hR.le hv i
  have hr' : ‖v i - proyC y v i‖ ≤ 1/2 := hr.trans radioMedio
  constructor
  · rw [potencialC,sub_right_comm,sub_self,zero_sub]
    exact hp.trans radioMedio
  let r := v i - proyC y v i
  have b : 1/2 ≤ ‖1+r‖ := by
    have e := norm_sub_le (1+r) r
    rw [show (1:ℂ)+r-r=1 by ring,norm_one] at e
    change ‖r‖ ≤ 1/2 at hr'
    linarith only [e,hr']
  have c : ‖1+r‖ ≤ 2 := by
    change ‖r‖ ≤ 1/2 at hr'
    exact (norm_add_le _ _).trans (by rw [norm_one];linarith only [hr'])
  have h := bandaLevanta hx i
  rw [masaC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul h.1 b (by norm_num) (Real.exp_pos _).le
  · rw [mul_comm (2:ℝ) alto]
    exact mul_le_mul h.2 c (norm_nonneg _) altoPos.le

theorem camposDisco : LeyCamposC := by
  intro n x t hn hx ht y
  obtain ⟨⟨v,⟨hv,hf⟩,hu⟩,_⟩ := picardC hn hx ht
  refine ⟨v,⟨hv,(campoFijoC hn hx t v).mpr hf,?_⟩,?_⟩
  · exact bandaCampos hn hx v hv
  · rintro w ⟨hw,hc,_⟩
    exact hu w ⟨hw,(campoFijoC hn hx _ w).mp hc⟩

end
end ReinasMomentos
