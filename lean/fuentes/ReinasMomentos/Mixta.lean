import ReinasMomentos.MixtaMeta
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


variable {w f c u a b e h : Indice n → ℝ}

theorem gramEscalado {F : Perfil} {Y : Caminos} (hn : 0 < n) (hy : Trayecto F n (Y n)) :
    GramFirme (inicial Y n) (fuenteEscalada Y n) (campoEscalado Y n) := by
  have hu := fuenteInicial hn hy
  refine ⟨(espacioNewton n).smul_mem ((n:ℝ)^2) hu.1,?_⟩
  intro t ht
  have hz := congrArg ((n:ℝ)^2 * ·) (hu.2 t ht)
  simp only [mul_sum,Pi.sub_apply] at hz
  refine Eq.trans ?_ (hz.trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    unfold inicial campoEscalado
    ring
  · refine sum_congr rfl fun i _ => ?_
    unfold fuenteEscalada inicial
    ring

theorem residuoFirme (hu : GramFirme w f u) (he : RepresentaError w f a e) :
    GramFirme w e (u - a) := by
  refine ⟨(espacioNewton n).sub_mem hu.1 he.1,?_⟩
  intro t ht
  change _ = parFisico e t
  rw [← he.2 _ ht]
  simp only [parFisico,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib,← mul_assoc,hu.2 _ ht]

theorem identidadMixta : leyMixta := by
  intro n w f c u a b e h hu he hh
  have ht := (espacioNewton n).sub_mem hu.1 he.1
  have hz := hh.2 (u-a) ht
  have heq : parFisico f b = parFisico (fun i => w i * b i) u := by
    unfold parFisico
    rw [← hu.2 _ hh.1]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hs : parFisico (fun i => w i * a i) b = parFisico (fun i => w i * b i) a := by
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [mixta,← sub_div,← hz,heq,hs]
  simp only [parFisico,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

theorem precioMixto {s t : Indice n → ℝ} {R : ℝ} (hr : ∀ i, |t i| ≤ R) :
    |parFisico s t| ≤ (∑ i, masas n i * |s i|) * R := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi : 0 ≤ masas n i := by
    rcases i with i|i <;> simp [masas]
  rw [abs_mul,abs_mul,abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left (hr i) (by positivity)

theorem cotaMixta : leyCotaMixta := by
  intro n w f c u a b e h L U A B hn hl hu ha hb hw hg he hh h₁ h₂
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu' := firme hn hl hu (div_nonneg ha hp.le) hw h₁ (residuoFirme hg he)
  rw [identidadMixta hg he hh,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  refine div_le_div_of_nonneg_right ((precioMixto hu').trans ?_) (by positivity)
  have hc : 0 ≤ 8*tasa L U*(A/(n:ℝ)) := by unfold tasa; positivity
  refine (mul_le_mul_of_nonneg_right h₂ hc).trans (le_of_eq ?_)
  field_simp
  ring

end
end ReinasMomentos
