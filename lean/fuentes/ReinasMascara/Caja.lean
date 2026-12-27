import ReinasMascara.CajaMeta
import ReinasMascara.Par
import ReinasMascara.Linea
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
  {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ}

theorem tangenteInf {t : ℝ} (h : |t| ≤ 1) :
    t + t^2/4 ≤ Real.exp t - 1 := by
  have hz : 0 ≤ t/2+1 := by linarith [(abs_le.mp h).1]
  have hh := pow_le_pow_left₀ hz (Real.add_one_le_exp (t/2)) 2
  rw [sq (Real.exp _),← Real.exp_add,show t/2+t/2=t by ring] at hh
  linarith

theorem gasto (hd : 0 ≤ δ) (h : Banda a I J x g δ γ) (hg : calibre J g v)
    (hv : ∀ j, |v j| ≤ 1/4) (hm : valor a I J x v ≤ 0) :
    γ * (∑ j, (v j)^2) ≤ 4 * δ * ∑ j, |v j| := by
  have ht : ((∑ i ∈ I, x i * lectura a v i) + energia a I x v / 4) ≤
      ∑ i ∈ I, x i * (Real.exp (lectura a v i) - 1) := by
    unfold energia
    rw [Finset.sum_div,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hl := lecturaCuatro (by norm_num : (0:ℝ) ≤ 1/4) (h.corta i hi) (fun j _ => hv j)
    have he := tangenteInf (show |lectura a v i| ≤ 1 by linarith only [hl])
    rw [mul_div_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left he (h.pos i hi)
  have hdif : (∑ j ∈ J, v j) - (∑ i ∈ I, x i * lectura a v i) ≤ δ * ∑ j, |v j| := by
    rw [parMargen h.vive,←sum_sub_distrib,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (f := fun j => δ * |v j|) (fun _ _ _ => mul_nonneg hd (abs_nonneg _)))
    apply sum_le_sum
    intro j hj
    obtain ⟨hl,hu⟩ := h.falta j hj
    rw [show v j - margen a I x j * v j = (1 - margen a I x j) * v j by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith : 0 ≤ 1 - margen a I x j)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  unfold valor at hm
  linarith only [h.gap v hg,hm,ht,hdif]

theorem sumaAcotada (hd : 0 < δ) (hγ : 0 < γ)
    (h : γ * (∑ j, (v j)^2) ≤ 4 * δ * ∑ j, |v j|) :
    (∑ j, |v j|) ≤ 16 * r * δ / γ := by
  have hs : ∑ j, 8 * δ * γ * |v j| ≤ ∑ j : Fin r, (64 * δ^2 + γ^2 * (v j)^2) := by
    apply sum_le_sum
    intro j _
    have ha := sq_nonneg (8*δ - γ*|v j|)
    have he : 0 ≤ 8*δ*γ*|v j| := by positivity
    rw [sub_sq,mul_pow γ,sq_abs] at ha
    nlinarith only [ha,he]
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at hs
  rw [le_div_iff₀ hγ]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hs,mul_le_mul_of_nonneg_left h hγ.le]

theorem interior : LeyInterior := by
  intro r s a I J x v g δ γ hd hγ hr h hg hv hm
  have hgasto := gasto hd.le h hg hv hm
  have hs := sumaAcotada hd hγ hgasto
  refine ⟨hs,fun j => ?_⟩
  have hsq : (v j)^2 ≤ ∑ i, (v i)^2 :=
    single_le_sum (f := fun i => (v i)^2) (fun i _ => sq_nonneg _) (mem_univ j)
  have he := (mul_le_mul_of_nonneg_left hsq hγ.le).trans hgasto
  have ht := mul_le_mul_of_nonneg_left ((le_div_iff₀ hγ).mp hs) hd.le
  have hx : (v j)^2 < 1/16 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ γ^2 by positivity)
    linarith only [hr,ht,mul_le_mul_of_nonneg_left he hγ.le]
  nlinarith only [hx,sq_abs (v j)]

theorem balanzaDesdeMinimo (minimo : LeyMinimo) : LeyBalanza := by
  intro r s n a I J x g C γ hn hr hc hγ ht h
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ 6*n := by exact_mod_cast hr
  have hδ : 0 < C/(n:ℝ) := by positivity
  have hsmall : 1024 * (r:ℝ) * (C / n)^2 < γ^2 := by
    rw [div_pow,←mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)]
    linarith only [mul_le_mul_of_nonneg_right hr' (sq_nonneg C),mul_lt_mul_of_pos_left ht hp]
  obtain ⟨v,hg,hv,hm,he⟩ := minimo h
  obtain ⟨hl,hi⟩ := interior hδ hγ hsmall h hg hv hm
  have heq := he hi
  refine ⟨v,hg,heq,fun j => ?_⟩
  by_cases hj : j ∈ J
  · have hl' : (∑ k, |v k|) ≤ 96*C/γ := by
      refine hl.trans (div_le_div_of_nonneg_right ?_ hγ.le)
      rw [←mul_div_assoc,div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hr' hc.le]
    apply (escala hδ.le h hv heq j hj).trans
    unfold constante
    exact (mul_le_mul_of_nonneg_left ((show 1 + (∑ k, |v k|) ≤ 1 + 96*C/γ by linarith only [hl'])) (by positivity :
      0 ≤ (Real.exp 1)^2 * (C/(n:ℝ)))).trans_eq (by ring)
  · rw [hg.1 j hj,abs_zero]
    unfold constante
    positivity

end
end ReinasMascara
