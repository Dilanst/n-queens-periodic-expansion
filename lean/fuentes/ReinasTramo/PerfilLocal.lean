import ReinasTramo.PerfilDiag
namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {n : ℕ}

def celdasT (n : ℕ) := univ.filter (fun a => (inc n (raiz n) a).card = 4)
def vacantesT (n : ℕ) := univ.filter (fun a => ¬(inc n (raiz n) a).card = 4)

theorem cardCeldasT (n : ℕ) : (celdasT n).card ≤ n^2 := by
  let f := enumera (atomos n (raiz n))
  have h : (celdasT n).image f ⊆ univ.image (fun ij : Fin n × Fin n => cuatro ij.1 ij.2) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have h4 := (mem_filter.mp ha).2
    obtain ⟨i,j,he⟩ := (soporte n (raiz n) a).2.2.mp h4
    exact mem_image.mpr ⟨(i,j),mem_univ _,he.symm⟩
  have hh := (card_le_card h).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ e => enum_iny _ e)] at hh
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,sq] using hh

theorem cardVacantesT (n : ℕ) : (vacantesT n).card ≤ 4*n := by
  let f := enumera (atomos n (raiz n))
  have h : (vacantesT n).image f ⊆ (range (4*n)).image
      (fun l => ({2*n+l} : Finset ℕ)) := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    rcases fq_tipo n (raiz n) a with ⟨h4,_⟩|⟨_,l,he,_,hl,hu⟩
    · exact ((mem_filter.mp ha).2 h4).elim
    · refine mem_image.mpr ⟨l-2*n,mem_range.mpr (by omega),?_⟩
      exact (congrArg (fun k : ℕ => ({k} : Finset ℕ)) (show 2*n+(l-2*n) = l by omega)).trans he.symm
  have hh := (card_le_card h).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ e => enum_iny _ e),card_range] at hh
  exact hh

theorem sumaEscalaT (hn : 0 < n) :
    (∑ a : Ind n (raiz n), (escalaT a)⁻¹) ≤ 5*(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← sum_filter_add_sum_filter_not univ (fun a => (inc n (raiz n) a).card = 4)]
  change (∑ a ∈ celdasT n, (escalaT a)⁻¹) +
    (∑ a ∈ vacantesT n, (escalaT a)⁻¹) ≤ _
  have hc : (∑ a ∈ celdasT n, (escalaT a)⁻¹) ≤ n := by
    rw [sum_congr (g := fun _ => (n:ℝ)⁻¹) rfl (by
      intro a ha
      rw [escalaT,if_pos (mem_filter.mp ha).2]),sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hp]
    rw [← sq]
    exact_mod_cast cardCeldasT n
  have hv : (∑ a ∈ vacantesT n, (escalaT a)⁻¹) ≤ 4*(n:ℝ) := by
    rw [sum_congr (g := fun _ => (1:ℝ)) rfl (by
      intro a ha
      rw [escalaT,if_neg (mem_filter.mp ha).2,inv_one]),sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast cardVacantesT n
  linarith only [hc,hv]

def parteL (w : ℂ) : ℂ := Complex.log (1 + -(4*w)) - 4 * Complex.log (1 + -w)

theorem cuatroCorto {w : ℂ} (hw : ‖w‖ ≤ 1/100) : ‖-(4*w)‖ ≤ 4/100 := by
  rw [norm_neg,norm_mul]
  norm_num
  linarith only [hw]

theorem normaParteL {w : ℂ} (hw : ‖w‖ ≤ 1/100) : ‖parteL w‖ ≤ 1 := by
  have h4 := cuatroCorto hw
  have h1 : ‖-w‖ ≤ 1/100 := by rwa [norm_neg]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h := Complex.norm_log_one_add_half_le_self (h4.trans (by norm_num : (4:ℝ)/100 ≤ 1/2))
  have h' := Complex.norm_log_one_add_half_le_self (h1.trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
  norm_num
  linarith only [h,h',h1,h4]

theorem discoLocal (hn : 128 ≤ n) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 radioDiag) ∧
      (∀ z, ‖z‖ ≤ radioDiag → ‖f z‖ ≤ 1) ∧
      ∀ t : ℝ, |t| ≤ radioDiag → (f t).re = campoL n t := by
  obtain ⟨f,ha,hb,hr⟩ := discoPerfil hn
  let D := Metric.closedBall (0:ℂ) radioDiag
  let c : ℝ := -(1 / (2*(n:ℝ)^2))
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨fun z => (c:ℂ) * ∑ a ∈ celdasT n, parteL (z*f a z),?_,?_,?_⟩
  · apply DifferentiableOn.const_mul
    apply DifferentiableOn.sum
    intro a _
    have hg : DifferentiableOn ℂ (fun z => z*f a z) D := by
      refine differentiableOn_id.mul ?_
      intro z hz
      have hm : ‖z‖ ≤ radioDiag := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
      exact (ha a z (by rw [discoP,Metric.mem_ball,dist_zero_right]; exact hm.trans_lt radioDiagLt)).differentiableAt.differentiableWithinAt
    have h1 (z) (hz : z ∈ D) : ‖z * f a z‖ ≤ 1/100 := by
      have hm : ‖z‖ ≤ radioDiag := by simpa only [D,Metric.mem_closedBall,dist_zero_right] using hz
      exact (hb z (hm.trans radioDiagLt.le) a).2.2
    refine (((differentiableOn_const _).add (hg.const_mul 4).neg).clog ?_).sub
      ((((differentiableOn_const _).add hg.neg).clog ?_).const_mul 4)
    · intro z hz
      exact Complex.mem_slitPlane_of_norm_lt_one ((cuatroCorto (h1 z hz)).trans_lt (by norm_num))
    · intro z hz
      apply Complex.mem_slitPlane_of_norm_lt_one
      rw [norm_neg]
      exact (h1 z hz).trans_lt (by norm_num)
  · intro z hz
    have h : ‖∑ a ∈ celdasT n, parteL (z*f a z)‖ ≤ (n:ℝ)^2 := by
      calc
        _ ≤ ∑ a ∈ celdasT n, ‖parteL (z*f a z)‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ celdasT n, (1:ℝ) :=
          sum_le_sum (fun a _ => normaParteL (hb z (hz.trans radioDiagLt.le) a).2.2)
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast cardCeldasT n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    unfold c
    rw [abs_neg,abs_of_pos (by positivity),div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith only [h,sq_nonneg (n:ℝ)]
  · intro t ht
    have hf := (hr t (ht.trans radioDiagLt.le)).2
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,
      campoL,localEscala,← sum_filter]
    apply congrArg (fun x : ℝ => c*x)
    apply sum_congr rfl
    intro a h
    have hc := (mem_filter.mp h).2
    have e : (t:ℂ)*f a t = (↑((n:ℝ)*t*familiaRaiz n t a) : ℂ) := by
      rw [hf,escalaT,if_pos hc,← Complex.ofReal_mul]
      congr 1
      ring
    rw [e,parteL,show (4:ℂ) * (↑((n:ℝ)*t*familiaRaiz n t a) : ℂ) =
      (↑(4*((n:ℝ)*t)*familiaRaiz n t a) : ℂ) by push_cast; ring]
    rw [← sub_eq_add_neg,← sub_eq_add_neg,← Complex.ofReal_one,
      ← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.sub_re,Complex.log_ofReal_re,
      Complex.mul_re,Complex.log_ofReal_re]
    norm_num

end
end ReinasTramo
