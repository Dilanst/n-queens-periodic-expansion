import ReinasTramo.PerfilLocal
import ReinasTramo.Total
import ReinasTramo.Tres
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

open ReinasEquilibrio ReinasNewton
variable {n : ℕ}

/-- Una banda fija para el logaritmo de la masa reescalada. -/
theorem bandaLog :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : ℂ, bajo/2 ≤ w.re → ‖w‖ ≤ 2*alto → ‖Complex.log w‖ ≤ D := by
  let S := Metric.closedBall (0:ℂ) (2*alto) ∩ {w : ℂ | bajo/2 ≤ w.re}
  have hS : IsCompact S :=
    (isCompact_closedBall (0:ℂ) _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hc : ContinuousOn Complex.log S := by
    intro z hz
    exact (continuousAt_clog (x:=z) (Or.inl
      (lt_of_lt_of_le (half_pos bajoPos) hz.2))).continuousWithinAt
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn hc
  exact ⟨|D|, abs_nonneg _,fun w hl hu =>
    (hD w ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hu,hl⟩).trans (le_abs_self D)⟩

def terminoJ (n : ℕ) (t : ℝ) (a : Ind n (raiz n)) :=
  -(familiaRaiz n t a) * Real.log (escalaT a * familiaRaiz n t a) +
    (if (inc n (raiz n) a).card = 4 then tresLineas n t (familiaRaiz n t a) else 0)

theorem sumaJ (hn : 128 ≤ n) (t : ℝ) (ht : |t| ≤ radioDiag) :
    (∑ a, terminoJ n t a) = entropiaEscala n t - n * Real.log (n:ℝ) := by
  have ht' := ht.trans radioDiagLt.le
  unfold entropiaEscala
  conv_rhs => rhs; lhs; rw [← masaCelda hn t ht']
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro a _
  have h := (existeEscalaDisco hn t ht').1.pos a
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  by_cases H : (inc n (raiz n) a).card = 4
  · simp only [terminoJ,escalaT,H,if_true,Real.log_mul hn'.ne' h.ne']
    ring
  · simp [terminoJ,escalaT,H]

theorem piezaJ (hn : 128 ≤ n) {D : ℝ}
    (hlog : ∀ w : ℂ, bajo/2 ≤ w.re → ‖w‖ ≤ 2*alto → ‖Complex.log w‖ ≤ D)
    (a : Ind n (raiz n)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.closedBall 0 radioDiag) ∧
      (∀ z, ‖z‖ ≤ radioDiag → ‖g z‖ ≤ (2*alto*D+100*alto)*(escalaT a)⁻¹) ∧
      ∀ t : ℝ, |t| ≤ radioDiag → g t = (terminoJ n t a:ℂ) := by
  obtain ⟨f,ha,hb,hr⟩ := discoPerfil hn
  have hp : 0 < n := by omega
  have he : 0 < escalaT a := by unfold escalaT; split <;> positivity
  let S := Metric.closedBall (0:ℂ) radioDiag
  have hf : DifferentiableOn ℂ (f a) S := by
    intro z hz
    change z ∈ Metric.closedBall (0:ℂ) radioDiag at hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (ha a z (by rw [discoP,Metric.mem_ball,dist_zero_right]; exact hz.trans_lt radioDiagLt)).differentiableAt.differentiableWithinAt
  let v (z : ℂ) : ℂ := -(f a z) * Complex.log (f a z) / (escalaT a:ℂ)
  have hd : DifferentiableOn ℂ v S := by
    apply DifferentiableOn.div_const
    apply hf.neg.mul
    apply hf.clog
    intro z hz
    have hz' : ‖z‖ ≤ radioDiag := by simpa only [S,Metric.mem_closedBall,dist_zero_right] using hz
    exact Or.inl ((half_pos bajoPos).trans_le (hb z (hz'.trans radioDiagLt.le) a).1)
  have hv (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : ‖v z‖ ≤ 2*alto*D*(escalaT a)⁻¹ := by
    obtain ⟨hl,hu,_⟩ := hb z (hz.trans radioDiagLt.le) a
    unfold v
    rw [norm_div,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hu (hlog _ hl hu) (norm_nonneg _)
      (by have := altoPos;positivity)) (by positivity)
  have hr' (t : ℝ) (ht : |t| ≤ radioDiag) : v t =
      ((-(familiaRaiz n t a)*Real.log (escalaT a*familiaRaiz n t a):ℝ):ℂ) := by
    obtain ⟨h0,hx⟩ := hr t (ht.trans radioDiagLt.le)
    have hpos := mul_pos he (h0.pos a)
    have hne : (escalaT a:ℂ) ≠ 0 := by exact_mod_cast he.ne'
    unfold v
    rw [hx a,← Complex.ofReal_log hpos.le]
    push_cast
    field_simp
    ring
  have hA := altoPos
  by_cases H : (inc n (raiz n) a).card = 4
  · have e : escalaT a = (n:ℝ) := by simp [escalaT,H]
    obtain ⟨g,hg,hg',hg''⟩ := tresDisco hp (x:=fun t => familiaRaiz n t a) (ha a)
      (fun z hz => (hb z (hz.trans radioDiagLt.le) a).2) (fun t ht => by
        rw [(hr t (ht.trans radioDiagLt.le)).2 a,e,Complex.ofReal_mul,Complex.ofReal_natCast])
    refine ⟨fun z => v z + g z,hd.add hg,?_,?_⟩
    · intro z hz
      refine (norm_add_le _ _).trans ((add_le_add (hv z hz) (hg' z hz)).trans_eq ?_)
      rw [add_mul,e,div_eq_mul_inv]
    · intro t ht
      simp only [hr' t ht,hg'' t ht,terminoJ,H,if_true,Complex.ofReal_add]
  · refine ⟨v,hd,?_,?_⟩
    · intro z hz
      exact (hv z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    · simpa only [terminoJ,H,if_false,add_zero] using hr'

theorem discoJ : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 128 ≤ n →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 radioDiag) ∧
      (∀ z, ‖z‖ ≤ radioDiag → ‖f z‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ radioDiag → (f t).re = campoJ n t - campoJ n 0 := by
  obtain ⟨D,hD,hl⟩ := bandaLog
  let A := 2*alto*D+100*alto
  have hA : 0 ≤ A := by have := altoPos; unfold A; positivity
  refine ⟨2*(5*A+3),by positivity,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  choose G hg hb hr using piezaJ hn hl
  obtain ⟨d,hd,hdb,hdr⟩ := discoDiag hn
  let F := fun z : ℂ => (∑ a, G a z) / (n:ℂ) - d z / (2*(n:ℂ))
  have hF : DifferentiableOn ℂ F (Metric.closedBall 0 radioDiag) := by
    exact ((DifferentiableOn.sum (fun a _ => hg a)).div_const _).sub (hd.div_const _)
  have hFB (z : ℂ) (hz : ‖z‖ ≤ radioDiag) : ‖F z‖ ≤ 5*A+3 := by
    have hG : ‖∑ a, G a z‖ ≤ A * (5*n) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun a _ => hb a z hz)).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sumaEscalaT hp) hA
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    exact add_le_add ((div_le_iff₀ hn').mpr (hG.trans_eq (by ring)))
      ((div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mpr ((hdb z hz).trans_eq (by ring)))
  have hFr (t : ℝ) (ht : |t| ≤ radioDiag) :
      (F t).re = campoJ n t - Real.log n := by
    unfold F
    simp only [fun a => hr a t ht, ← Complex.ofReal_sum]
    rw [sumaJ hn t ht, Complex.sub_re,show (2*(n:ℂ)) = ((2*(n:ℝ):ℝ):ℂ) by push_cast; rfl,
      Complex.div_ofReal_re,hdr t ht,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
    unfold campoJ
    field_simp
    ring
  have h0 := show |(0:ℝ)| ≤ radioDiag by simpa using radioDiagPos.le
  refine ⟨fun z => F z - F 0,hF.sub (differentiableOn_const _),?_,?_⟩
  · intro z hz
    exact (norm_sub_le _ _).trans ((add_le_add (hFB z hz) (hFB 0
      (by simpa using radioDiagPos.le))).trans_eq (by ring))
  · intro t ht
    rw [Complex.sub_re,hFr t ht,← Complex.ofReal_zero,hFr 0 h0]
    ring

end
end ReinasTramo
