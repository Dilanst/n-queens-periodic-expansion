import ReinasTramo.PerfilDisco
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
variable {n : ℕ}

/-- Disco común de las respuestas. La mitad del radio de Picard evita tocar
el borde de analiticidad. La segunda restricción usa sólo las bandas físicas. -/
def radioDiag : ℝ := min (radioT bajo alto/2) (bajo/(100*alto^2))

theorem radioDiagPos : 0 < radioDiag := by
  have hp := analiticaP.1
  have hb := bajoPos
  have ha := altoPos
  unfold radioDiag
  positivity

theorem radioDiagLt : radioDiag < radioT bajo alto :=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self analiticaP.1)

theorem denominadorD {w : ℂ} (h : ‖w‖ ≤ 1/100) : 1/2 ≤ ‖1 - 4*w‖ := by
  have hd := norm_sub_norm_le (1:ℂ) (4*w)
  rw [norm_one,norm_mul] at hd
  norm_num at hd
  linarith only [hd,h]

/-- Error de respuesta multiplicado por n, en una casilla. -/
def excesoD (z u : ℂ) : ℂ := 3*z*u^2 / (1-4*(z*u))

theorem cotaExcesoD {z u : ℂ} (hz : ‖z‖ ≤ radioDiag) (hu : ‖u‖ ≤ 2*alto) :
    ‖excesoD z u‖ ≤ bajo/4 := by
  have ha := altoPos
  have hb := bajoPos
  have hd := denominadorD (pequenoC (hz.trans radioDiagLt.le) hu)
  have hx : ‖z‖ * (100*alto^2) ≤ bajo :=
    (le_div_iff₀ (by positivity)).mp (hz.trans (min_le_right _ _))
  rw [excesoD,norm_div,norm_mul,norm_pow,norm_mul]
  norm_num
  rw [div_le_iff₀ (show 0 < ‖1-4*(z*u)‖ by linarith only [hd])]
  calc
    _ ≤ 3*‖z‖*(2*alto)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity)
    _ ≤ bajo/4*(1/2) := by linarith only [hx,hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

def ajusteD (a : Ind n (raiz n)) (z u : ℂ) : ℂ :=
  if (inc n (raiz n) a).card = 4 then excesoD z u / (n:ℂ) else 0

/-- La suma de los módulos del exceso de respuesta cuesta a lo sumo 1/2 en
cada línea. Se cobra a la masa de origen del mismo átomo. -/
theorem cargaAjuste (hn : 128 ≤ n) (a : Ind n (raiz n)) {z u : ℂ}
    (hz : ‖z‖ ≤ radioDiag) (hu : ‖u‖ ≤ 2*alto) :
    ‖ajusteD a z u‖ ≤ familiaRaiz n 0 a / 2 := by
  have h0 := existeEscalaDisco hn 0 (by rw [abs_zero]; exact analiticaP.1.le)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold ajusteD
  split
  next ha =>
    have h := (h0.2 a).1
    rw [escalaT,if_pos ha] at h
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn']
    linarith only [h,cotaExcesoD hz hu]
  next => rw [norm_zero]; exact (half_pos (h0.1.pos a)).le

theorem ajusteReal (hn : 128 ≤ n) (a : Ind n (raiz n)) {t : ℝ}
    (ht : |t| ≤ radioDiag) :
    ajusteD a t (↑(escalaT a * familiaRaiz n t a)) =
      ((respuestaEscala n t a - familiaRaiz n t a:ℝ) : ℂ) := by
  have h := (existeEscalaDisco hn t (ht.trans radioDiagLt.le)).1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases ha : (inc n (raiz n) a).card = 4
  · have hr := h.rango a ha
    have hd : 1 - 4*((n:ℝ)*t)*familiaRaiz n t a ≠ 0 := (sub_pos.mpr hr).ne'
    have hr' : 1 - 4*(t*((n:ℝ)*familiaRaiz n t a)) ≠ 0 := by
      rw [show 4*(t*((n:ℝ)*familiaRaiz n t a)) = 4*((n:ℝ)*t)*familiaRaiz n t a by ring]
      exact hd
    simp only [ajusteD,escalaT,respuestaEscala,ha,if_true,excesoD]
    have he : 3*t*((n:ℝ)*familiaRaiz n t a)^2 /
        (1-4*(t*((n:ℝ)*familiaRaiz n t a))) / n =
        familiaRaiz n t a*(1-n*t*familiaRaiz n t a) /
        (1-4*((n:ℝ)*t)*familiaRaiz n t a) - familiaRaiz n t a := by
      field_simp
      ring
    exact_mod_cast he
  · simp [ajusteD,respuestaEscala,ha]

theorem cardRaizDiag (n : ℕ) : (raiz n).card ≤ 6*n := by
  have hs : raiz n ⊆ range (6*n) := fun i hi => mem_range.mpr (memRaiz.mp hi).1
  simpa using card_le_card hs

/-- La parte diagonal admite una prolongación acotada. La cota es lineal
antes de aplicar la normalización del predictor. -/
theorem discoDiag (hn : 128 ≤ n) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 radioDiag) ∧
      (∀ z, ‖z‖ ≤ radioDiag → ‖f z‖ ≤ 6*n) ∧
      ∀ t : ℝ, |t| ≤ radioDiag → (f t).re = diagEscala n t := by
  obtain ⟨f,ha,hb,hr⟩ := discoPerfil hn
  let D := Metric.closedBall (0:ℂ) radioDiag
  let S := fun i => univ.filter (fun a => i ∈ inc n (raiz n) a)
  let d := fun (i : Fin (raiz n).card) (z : ℂ) => ∑ a ∈ S i, ajusteD a z (f a z)
  have hd (i : Fin (raiz n).card) (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : ‖d i z‖ ≤ 1/2 := by
    have h0 := (hr 0 (by rw [abs_zero]; exact analiticaP.1.le)).1
    have he : ∑ a ∈ S i, familiaRaiz n 0 a = 1 := h0.eq i (mem_univ _)
    calc
      _ ≤ ∑ a ∈ S i, ‖ajusteD a z (f a z)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S i, familiaRaiz n 0 a/2 :=
        sum_le_sum (fun a _ => cargaAjuste hn a hz (hb z (hz.trans radioDiagLt.le) a).2.1)
      _ = _ := by rw [← sum_div,he]
  refine ⟨fun z => ∑ i, Complex.log (1+d i z),?_,?_,?_⟩
  · apply DifferentiableOn.sum
    intro i _
    have hg : DifferentiableOn ℂ (d i) D := by
      unfold d
      apply DifferentiableOn.sum
      intro a _
      by_cases h : (inc n (raiz n) a).card = 4
      · have hfa : DifferentiableOn ℂ (f a) D := by
          intro z hz
          have hm : ‖z‖ ≤ radioDiag := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
          exact (ha a z (by rw [discoP,Metric.mem_ball,dist_zero_right]; exact hm.trans_lt radioDiagLt)).differentiableAt.differentiableWithinAt
        have hi : DifferentiableOn ℂ (fun z => z) D := differentiableOn_id
        simp only [ajusteD,h,if_true,excesoD]
        apply DifferentiableOn.div_const
        apply DifferentiableOn.div
        · exact ((hi.const_mul 3).mul (hfa.pow 2))
        · exact (differentiableOn_const _).sub ((hi.mul hfa).const_mul 4)
        · intro z hz
          have hm : ‖z‖ ≤ radioDiag := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
          exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
            (denominadorD (hb z (hm.trans radioDiagLt.le) a).2.2))
      · simp only [ajusteD,h,if_false]
        exact differentiableOn_const _
    refine ((differentiableOn_const _).add hg).clog ?_
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact Complex.mem_slitPlane_of_norm_lt_one ((hd i z hz).trans_lt (by norm_num))
  · intro z hz
    calc
      _ ≤ ∑ i, ‖Complex.log (1+d i z)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (raiz n).card, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        exact (Complex.norm_log_one_add_half_le_self (hd i z hz)).trans
          (by linarith only [hd i z hz])
      _ ≤ _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]; exact_mod_cast cardRaizDiag n
  · intro t ht
    obtain ⟨hpt,hf⟩ := hr t (ht.trans radioDiagLt.le)
    rw [Complex.re_sum,diagEscala]
    apply sum_congr rfl
    intro i _
    have eq : ∑ a ∈ S i, familiaRaiz n t a = 1 := hpt.eq i (mem_univ _)
    have he : 1 + d i t = (↑(cruce (inc n (raiz n)) univ (respuestaEscala n t) i i) : ℂ) := by
      simp only [d,hf,ajusteReal hn _ ht,← Complex.ofReal_sum,sum_sub_distrib,eq,
        Complex.ofReal_sub,Complex.ofReal_one]
      simp only [S,cruce,and_self,add_sub_cancel]
    rw [he,Complex.log_ofReal_re]

end
end ReinasTramo
