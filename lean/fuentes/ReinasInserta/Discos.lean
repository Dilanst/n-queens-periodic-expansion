import ReinasTasas
import Mathlib.Analysis.Complex.Hadamard


namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

open Metric Complex.HadamardThreeLines

/-- Forma local de tres círculos. La prueba aplica las tres líneas a
la parametrización exponencial de cada radio. -/
theorem tresDiscos {f : ℂ → ℂ} {c w : ℂ} {h A B : ℝ}
    (hh : 0 < h)
    (hf : DifferentiableOn ℂ f (closedBall c (4*h)))
    (h₀ : ∀ z ∈ closedBall c h, ‖f z‖ ≤ A)
    (h₁ : ∀ z ∈ closedBall c (4*h), ‖f z‖ ≤ B)
    (hw : w ∈ closedBall c (2*h)) :
    ‖f w‖ ≤ Real.sqrt (A*B) := by
  let g : ℂ → ℂ := fun z => c + (w-c)*Complex.exp ((2*z-1)*(Real.log 2:ℂ))
  rw [mem_closedBall,dist_eq_norm] at hw
  have he (z : ℂ) : dist (g z) c = ‖w-c‖ * Real.exp ((2*z.re-1)*Real.log 2) := by
    unfold g
    generalize Real.log 2 = t
    simp [dist_eq_norm,Complex.norm_exp,Complex.mul_re,norm_mul]
  have hu (z : ℂ) (hz : z.re ≤ 1) : g z ∈ closedBall c (4*h) := by
    rw [mem_closedBall,he]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ 2*h * Real.exp (Real.log 2) := by
        apply mul_le_mul hw _ (Real.exp_pos _).le (by positivity)
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_left hlog (by linarith))
      _ = _ := by rw [Real.exp_log (by norm_num : (0:ℝ)<2)]; ring
  have hmap : Set.MapsTo g (verticalClosedStrip 0 1) (closedBall c (4*h)) :=
    fun z hz => hu z hz.2
  have hd : DiffContOnCl ℂ (f ∘ g) (verticalStrip 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo zero_ne_one]
    have hg : Differentiable ℂ g := by unfold g; fun_prop
    exact hf.comp hg.differentiableOn hmap
  have hb : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip 0 1) := by
    refine ⟨B,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h₁ _ (hmap hz)
  have hl (z : ℂ) (hz : z.re = 0) : ‖(f ∘ g) z‖ ≤ A := by
    apply h₀
    rw [mem_closedBall,he,hz]
    rw [show (2*(0:ℝ)-1)*Real.log 2 = -(Real.log 2) by ring,
      Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith
  have hm : ((1:ℂ)/2) ∈ verticalClosedStrip 0 1 := by
    change ((1:ℂ)/2).re ∈ Set.Icc (0:ℝ) 1
    norm_num
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' (f ∘ g)
    (a:=A) (b:=B) hm hd hb (fun z hz => hl z hz)
    (fun z hz => h₁ _ (hu z (le_of_eq (show z.re = 1 from hz))))
  have hg : g (1/2) = w := by
    unfold g
    rw [show 2*((1:ℂ)/2)-1 = 0 by ring, zero_mul, Complex.exp_zero]
    ring
  have ha : 0 ≤ A := (norm_nonneg _).trans (h₀ c (mem_closedBall_self hh.le))
  rw [Function.comp_apply,hg,show ((1:ℂ)/2).re = 1/2 by norm_num,
    show (1:ℝ)-1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul ha] at hi
  exact hi

/-- Una cadena finita de discos. El número p se puede fijar antes
de escoger la profundidad del desarrollo. -/
def Tubo (f : ℂ → ℂ) (h C : ℝ) (p : ℕ) : Prop :=
  0 < h ∧ ∃ x : ℕ → ℂ, x 0 = 0 ∧ x p = 1 ∧ ∀ i < p,
    dist (x (i+1)) (x i) ≤ h ∧
    DifferentiableOn ℂ f (closedBall (x i) (4*h)) ∧
    ∀ z ∈ closedBall (x i) (4*h), ‖f z‖ ≤ C

theorem porDiscos {f : ℂ → ℂ} {h C : ℝ} {p n : ℕ}
    (ht : Tubo f h C p) (hC : 0 ≤ C) (hn : 0 < n) (a : ℝ)
    (hi : ∀ z ∈ closedBall (0:ℂ) h, ‖f z‖ ≤ C * (n:ℝ)^(-a)) :
    ‖f 1‖ ≤ C * (n:ℝ)^(-(a/2^p)) := by
  obtain ⟨hh,x,hx,hp,hf⟩ := ht
  have aux : ∀ i ≤ p, ∀ z ∈ closedBall (x i) h, ‖f z‖ ≤ C * (n:ℝ)^(-(a/2^i)) := by
    intro i
    induction i with
    | zero => simpa only [hx,pow_zero,div_one] using (fun _ : 0 ≤ p => hi)
    | succ i ih =>
      intro hip z hz
      obtain ⟨hs,hg,hu⟩ := hf i hip
      have h2 : z ∈ closedBall (x i) (2*h) := by
        rw [mem_closedBall]
        exact (dist_triangle z (x (i+1)) (x i)).trans ((add_le_add
          (mem_closedBall.mp hz) hs).trans_eq (by ring))
      refine (tresDiscos hh hg (ih (by omega)) hu h2).trans ?_
      rw [show C * (n:ℝ)^(-(a/2^i)) * C = C^2 * (n:ℝ)^(-(a/2^i)) by ring,
        Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
      rw [show (-(a/2^i))*(1/2:ℝ) = -(a/2^(i+1)) by rw [pow_succ];ring]
  exact aux p le_rfl _ (by rw [hp];exact mem_closedBall_self hh.le)

end
end ReinasInserta
