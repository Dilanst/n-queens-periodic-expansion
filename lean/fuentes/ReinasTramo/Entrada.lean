import ReinasTramo.Normal
import ReinasTramo.PerfilLocal

namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 4500000
variable {n : ℕ}

def cEntrada := 2 * (2*alto + bajo/4 + 1)
theorem cEntradaPos : 0 < cEntrada := by
  have hh := altoPos
  have hl := bajoPos
  unfold cEntrada
  positivity

def ambosE (n : ℕ) (i j : Fin (raiz n).card) :=
  univ.filter (fun a => i ∈ inc n (raiz n) a ∧ j ∈ inc n (raiz n) a)

/-- Fuera de la diagonal, hay a lo sumo un átomo y es una casilla. -/
theorem ambosCelda {i j : Fin (raiz n).card} (h : i ≠ j) :
    (ambosE n i j).card ≤ 1 ∧
    ∀ a ∈ ambosE n i j, (inc n (raiz n) a).card = 4 := by
  constructor
  · apply card_le_one.mpr
    intro a ha b hb
    by_contra hn
    have hm := card_le_one.mp (fq_unica n (raiz n) a b hn)
    obtain ⟨hi,hj⟩ := (mem_filter.mp ha).2
    obtain ⟨ki,kj⟩ := (mem_filter.mp hb).2
    exact h (hm i (mem_inter.mpr ⟨hi,ki⟩) j (mem_inter.mpr ⟨hj,kj⟩))
  · intro a ha
    rcases fq_tipo n (raiz n) a with ⟨ha4,_⟩|⟨ha1,_⟩
    · exact ha4
    obtain ⟨hi,hj⟩ := (mem_filter.mp ha).2
    exact (h ((card_le_one.mp ha1.le) i hi j hj)).elim

theorem pequenoPi (hn : 0 < n) (i j : Fin (raiz n).card) :
    ‖((polar n (raiz n) i * polar n (raiz n) j / (2*(n:ℝ)):ℝ):ℂ)‖ ≤ 1/(n:ℝ) := by
  have h (k : Fin (raiz n).card) : |polar n (raiz n) k| ≤ 1 := by
    unfold polar
    split_ifs <;> norm_num
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*(n:ℝ))]
  refine (div_le_div_of_nonneg_right (mul_le_mul (h i) (h j) (abs_nonneg _) zero_le_one)
    (by positivity)).trans ?_
  rw [one_mul]
  exact one_div_le_one_div_of_le hp (by linarith only [hp])

theorem difAjusteE (a : Ind n (raiz n)) {f : ℂ → ℂ} (ha : AnalyticOnNhd ℂ f discoP)
    (hb : ∀ z, ‖z‖ ≤ radioDiag → ‖z*f z‖ ≤ 1/100) :
    DifferentiableOn ℂ (fun z => ajusteD a z (f z)) (Metric.closedBall 0 radioDiag) := by
  let D := Metric.closedBall (0:ℂ) radioDiag
  by_cases h : (inc n (raiz n) a).card = 4
  · have hfa : DifferentiableOn ℂ f D := by
      intro z hz
      have hm : ‖z‖ ≤ radioDiag := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
      exact (ha z (by rw [discoP,Metric.mem_ball,dist_zero_right]; exact hm.trans_lt radioDiagLt)).differentiableAt.differentiableWithinAt
    have hi : DifferentiableOn ℂ (fun z => z) D := differentiableOn_id
    simp only [ajusteD,h,if_true,excesoD]
    apply DifferentiableOn.div_const
    apply DifferentiableOn.div
    · exact ((hi.const_mul 3).mul (hfa.pow 2))
    · exact (differentiableOn_const _).sub ((hi.mul hfa).const_mul 4)
    · intro z hz
      rw [Metric.mem_closedBall,dist_zero_right] at hz
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denominadorD (hb z hz)))
  · simp only [ajusteD,h,if_false]
    exact differentiableOn_const _

/-- Un disco de radio común para la matriz corregida normalizada. La
corrección polar queda en el numerador. En la diagonal se resta primero
la identidad y sólo se acota la corrección polar. -/
theorem discoEntrada (hn : 128 ≤ n) :
    ∃ A : ℂ → Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℂ,
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) (Metric.closedBall 0 radioDiag)) ∧
      (∀ z, ‖z‖ ≤ radioDiag → ∀ i j, ‖(A z - 1) i j‖ ≤ cEntrada / n) ∧
      ∀ t : ℝ, |t| ≤ radioDiag → A t = normal n t ∧
        ∀ i, cruce (inc n (raiz n)) univ (respuestaEscala n t) i i ≠ 0 := by
  obtain ⟨f,ha,hb,hr⟩ := discoPerfil hn
  have hp : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hh := altoPos
  have hl := bajoPos
  let D := Metric.closedBall (0:ℂ) radioDiag
  let S := fun i => univ.filter (fun a => i ∈ inc n (raiz n) a)
  let u := fun a z => ajusteD a z (f a z)
  let d := fun (i : Fin (raiz n).card) (z : ℂ) => 1 + ∑ a ∈ S i, u a z
  let w := fun a z => f a z / (n:ℂ) + u a z
  let g := fun (i j : Fin (raiz n).card) (z : ℂ) =>
    if i = j then d i z else ∑ a ∈ ambosE n i j, w a z
  let p := fun i j => ((polar n (raiz n) i * polar n (raiz n) j / (2*(n:ℝ)):ℝ):ℂ)
  let M := fun z => Matrix.of fun i j => (g i j z + p i j) / d i z
  have hd (i : Fin (raiz n).card) (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : 1/2 ≤ ‖d i z‖ := by
    have h0 := (hr 0 (by rw [abs_zero]; exact analiticaP.1.le)).1
    have he : ∑ a ∈ S i, familiaRaiz n 0 a = 1 := h0.eq i (mem_univ _)
    have hsum : ‖∑ a ∈ S i, u a z‖ ≤ 1/2 := by
      calc
        _ ≤ ∑ a ∈ S i, ‖u a z‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ S i, familiaRaiz n 0 a/2 :=
          sum_le_sum (fun a _ => cargaAjuste hn a hz (hb z (hz.trans radioDiagLt.le) a).2.1)
        _ = _ := by rw [← sum_div,he]
    have h := norm_sub_norm_le (1:ℂ) (-(∑ a ∈ S i, u a z))
    rw [norm_one,norm_neg,sub_neg_eq_add] at h
    unfold d
    linarith only [hsum,h]
  have hd0 (i : Fin (raiz n).card) (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : d i z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hd i z hz))
  refine ⟨M,?_,?_,?_⟩
  · have hu (a) : DifferentiableOn ℂ (u a) D :=
      difAjusteE a (ha a) (fun z hz => (hb z (hz.trans radioDiagLt.le) a).2.2)
    have hdif (i) : DifferentiableOn ℂ (d i) D :=
      (differentiableOn_const _).add (DifferentiableOn.sum (u:=S i) (A:=u) (fun a _ => hu a))
    have hw (a) : DifferentiableOn ℂ (w a) D := by
      have hfa : DifferentiableOn ℂ (f a) D := by
        intro z hz
        have hm : ‖z‖ ≤ radioDiag := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
        exact (ha a z (by rw [discoP,Metric.mem_ball,dist_zero_right]; exact hm.trans_lt radioDiagLt)).differentiableAt.differentiableWithinAt
      exact (hfa.div_const _).add (hu a)
    intro i j
    have hg : DifferentiableOn ℂ (g i j) D := by
      by_cases hij : i = j
      · simpa only [g,hij,if_true] using hdif j
      · simp only [g,hij,if_false]
        exact DifferentiableOn.sum (u:=ambosE n i j) (A:=w) (fun a _ => hw a)
    exact (hg.add (differentiableOn_const _)).div (hdif i)
      (fun z hz => hd0 i z (by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz))
  · intro z hz i j
    have hpi : ‖p i j‖ ≤ 1/(n:ℝ) := pequenoPi hp _ _
    have hdiv (v : ℂ) (hv : ‖v‖ ≤ (2*alto+bajo/4+1)/(n:ℝ)) :
        ‖v/d i z‖ ≤ cEntrada / n := by
      rw [norm_div]
      refine (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (hd i z hz)).trans ?_
      refine (div_le_div_of_nonneg_right hv (by norm_num)).trans ?_
      exact le_of_eq (by unfold cEntrada; ring)
    simp only [M,Matrix.sub_apply,Matrix.of_apply,Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos h,show g i j z = d i z by simp [g,h],add_div,div_self (hd0 i z hz),add_sub_cancel_left]
      apply hdiv
      exact hpi.trans (div_le_div_of_nonneg_right (by linarith only [hh,hl]) hn'.le)
    rw [if_neg h,sub_zero,show g i j z = ∑ a ∈ ambosE n i j, w a z by simp [g,h]]
    have hw (a) (ha' : a ∈ ambosE n i j) : ‖w a z‖ ≤ (2*alto+bajo/4)/(n:ℝ) := by
      have hu := (hb z (hz.trans radioDiagLt.le) a).2.1
      unfold w u ajusteD
      rw [if_pos ((ambosCelda h).2 a ha'),← add_div,norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hu (cotaExcesoD hz hu))) hn'.le
    apply hdiv
    have hsum : ‖∑ a ∈ ambosE n i j, w a z‖ ≤ (2*alto+bajo/4)/(n:ℝ) := by
      have hc : ((ambosE n i j).card:ℝ) ≤ 1 := by exact_mod_cast (ambosCelda h).1
      refine (norm_sum_le _ _).trans ((sum_le_sum hw).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hc
    exact (norm_add_le _ _).trans ((add_le_add hsum hpi).trans (le_of_eq (add_div _ _ _).symm))
  · intro t ht
    obtain ⟨hpt,hf⟩ := hr t (ht.trans radioDiagLt.le)
    have ht' : ‖(t:ℂ)‖ ≤ radioDiag := by simpa only [Complex.norm_real,Real.norm_eq_abs] using ht
    have he (i) : d i t = (↑(cruce (inc n (raiz n)) univ (respuestaEscala n t) i i) : ℂ) := by
      have eq : ∑ a ∈ S i, familiaRaiz n t a = 1 := hpt.eq i (mem_univ _)
      simp only [d,u,hf,ajusteReal hn _ ht,← Complex.ofReal_sum,sum_sub_distrib,eq,
        Complex.ofReal_sub,Complex.ofReal_one]
      simp only [S,cruce,and_self,add_sub_cancel]
    have hg (i j) : g i j t = (↑(cruce (inc n (raiz n)) univ (respuestaEscala n t) i j) : ℂ) := by
      by_cases hij : i = j
      · subst j
        simp only [g,if_true,he]
      rw [show g i j t = ∑ a ∈ ambosE n i j, w a t by simp [g,hij],cruce,Complex.ofReal_sum]
      apply sum_congr rfl
      intro a ha'
      unfold w u
      rw [hf,ajusteReal hn a ht,escalaT,if_pos ((ambosCelda hij).2 a ha')]
      push_cast
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne' : (n:ℂ) ≠ 0)]
      ring
    refine ⟨?_,?_⟩
    · ext i j
      simp only [M,normal,Matrix.of_apply,hg,he,p,corregida,polarRaiz,Complex.ofReal_div,Complex.ofReal_add]
    · intro i hi
      apply hd0 i _ ht'
      rw [he,hi,Complex.ofReal_zero]

end
end ReinasTramo
