import ReinasMomentos.DiscoLineal
import ReinasMomentos.DiscoFisicoMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

open scoped ComplexConjugate

theorem conjugadaPaso (hn : 0 < n) (y : Indice n → ℝ) (t : ℝ) (z : Indice n → ℂ) :
    pasoC y t (fun i => conj (z i)) = fun i => conj (pasoC y t z i) := by
  funext i
  simp only [pasoC,conjProyC hn,colaC,cuboC,map_add,map_mul,map_one,map_sub,map_neg,map_pow,
    Complex.conj_ofReal,← Complex.exp_conj]

theorem realProyC (hn : 0 < n) (y v : Indice n → ℝ) (i : Indice n) :
    proyC y (fun j => v j) i = (resolvente y v i : ℂ) := by
  have h := restaResolvente hn y 0 0
  rw [sub_self,sub_self] at h
  apply Complex.ext
  · rfl
  · exact congrFun h.symm i

theorem realPasoC (hn : 0 < n) (y v : Indice n → ℝ) (t : ℝ) (i : Indice n) :
    pasoC y t (fun j => v j) i = (pasoDisco y t v i : ℂ) := by
  simp only [pasoC,pasoDisco,realProyC hn,colaC,cuboC,pasoLocal,colaExp,giroRaiz,giroMasa,
    Pi.neg_apply,Pi.sub_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_exp]

theorem realFijo (hn : 0 < n) (y v : Indice n → ℝ) (t R : ℝ) :
    (bolaC R (fun j => (v j : ℂ)) ∧ pasoC y t (fun j => v j) = fun j => (v j : ℂ)) ↔
      ((∀ i, |v i| ≤ R) ∧ pasoDisco y t v = v) := by
  simp only [bolaC,Complex.norm_real,Real.norm_eq_abs,funext_iff,
    realPasoC hn y v t,Complex.ofReal_inj]

theorem radioMedio : amplificaC bajo alto * radioC bajo alto ≤ 1/2 := by
  let A := amplificaC bajo alto
  have h1 : 1 ≤ A := by
    have hl := bajoPos
    have hh := altoPos
    unfold A amplificaC
    exact le_add_of_nonneg_right (by unfold tasa; positivity)
  have ha : 0 < A := by linarith
  change A * (1 / (100 * A) / A) ≤ 1/2
  rw [show A * (1 / (100 * A) / A) = 1 / (100 * A) by field_simp; ring]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem discoFisico : LeyDiscoFisico := by
  intro n x t hn hx ht y
  have ht' : ‖(t:ℂ)‖ ≤ radioT bajo alto := by simpa only [Complex.norm_real,Real.norm_eq_abs] using ht
  obtain ⟨hfix, _⟩ := picardC hn hx ht'
  obtain ⟨z,⟨hz,hf⟩,hu⟩ := hfix
  have hc : (fun i => conj (z i)) = z := by
    apply hu
    constructor
    · intro i
      simpa only [Complex.norm_conj] using hz i
    · rw [conjugadaPaso hn, hf]
  let v := fun i => (z i).re
  have hv : (fun i => (v i : ℂ)) = z := funext (fun i => Complex.conj_eq_iff_re.mp (congrFun hc i))
  have hr := (realFijo hn y v t (radioC bajo alto)).mp (by rw [hv];exact ⟨hz,hf⟩)
  have hlin := cambioLineas hn hx v
  refine ⟨v,⟨hr.1,⟨hlin.1,hlin.2.1,(pasoEquiv _ _ _).mp hr.2⟩,?_⟩,?_⟩
  · intro i
    have hR := (bolaCerrada bajoPos altoPos).1
    have bound := radioMedio
    have hz' := hz
    rw [← hv] at hz'
    have h := bolaProyC hn bajoPos altoPos (bandaLevanta hx) hR.le hz' i
    have h₁ : |giroRaiz y v i| ≤ 1/2 := by
      simpa only [realProyC hn, norm_neg,Complex.norm_real,Real.norm_eq_abs,giroRaiz,
        Pi.neg_apply,abs_neg,y] using h.1.trans bound
    have h₂ : |giroMasa y v i| ≤ 1/2 := by
      simpa only [realProyC hn,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,giroMasa,
        Pi.sub_apply,y] using h.2.trans bound
    exact ⟨h₁,h₂,mul_pos (Real.exp_pos _) (by linarith only [(abs_le.mp h₂).1])⟩
  · rintro w ⟨hw,hp,_⟩
    have h := (realFijo hn y w t (radioC bajo alto)).mpr
      ⟨hw,(pasoEquiv _ _ _).mpr hp.2.2⟩
    have he := (hu _ h).trans hv.symm
    exact funext fun i => Complex.ofReal_inj.mp (congrFun he i)

end
end ReinasMomentos
