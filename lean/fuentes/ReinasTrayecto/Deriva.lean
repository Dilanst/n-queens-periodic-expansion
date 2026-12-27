import ReinasTrayecto.DerivaMeta
import ReinasTrayecto.Normal
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem precioExp : LeyPrecio := by
  intro x y h
  let u := y-x
  have hu : u ≤ 1/2 := h
  have hu' : u*2 ≤ 1 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hu
  have hp : 0 < 1-u := by linarith only [hu']
  have h1 : Real.exp u * (1-u) ≤ 1 := by
    have h0 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h0
    simpa [sub_eq_add_neg,add_comm] using h0
  have h2 : Real.exp u ≤ 1+precio u := by
    apply le_of_mul_le_mul_right (h1.trans ?_) hp
    unfold precio
    nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith only [hu'])]
  have he : Real.exp y = Real.exp x * Real.exp u := by
    rw [←Real.exp_add,show x+u=y by unfold u;ring]
  rw [he]
  exact sub_le_iff_le_add'.mpr (by simpa [mul_add,u] using
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le))

theorem testigo : LeyTestigo := by
  intro n J X b ρ C c γ U A d hρ hZ h
  obtain ⟨r,Y,hini,hfin,hinc,hder⟩ := h
  let D := para X b ρ
  let q := rutaPeso X
  have hn := normal hρ hZ
  refine ⟨fun π a => ∑ i, Real.exp (Y i π a),hini,?_,?_⟩
  · intro π a ha
    by_cases hb : bueno (para X b ρ) π a
    · rw [if_pos hb]
      exact sum_nonneg fun _ _ => (Real.exp_pos _).le
    rw [if_neg hb]
    obtain ⟨i,hi⟩ := hfin π a ha hb
    exact (Real.exp_le_exp.mpr hi).trans (single_le_sum
      (f := fun j => Real.exp (Y j π a)) (fun _ _ => (Real.exp_pos _).le) (mem_univ i))
  · intro t ht z
    let S (π : OrdenFila n) := (tramoReal π (D.F π) t).filter (fun a => a.2 = z)
    let H (π : OrdenFila n) (a : Historia n) := hijosReales π (D.F π) t a
    let W (π : OrdenFila n) (a : Historia n) (i : Fin r) :=
      Real.exp (Y i π a) * ∑ y ∈ H π a, probRuta π (q π) y * precio (Y i π y - Y i π a)
    have baja (π : OrdenFila n) (a : Historia n) (ha : a ∈ S π) :
        (∑ y ∈ H π a, probRuta π (q π) y * ∑ i, Real.exp (Y i π y)) -
        probRuta π (q π) a * (∑ i, Real.exp (Y i π a)) ≤ ∑ i, W π a i := by
      have ha' := (mem_filter.mp ha).1
      have hc : (∑ y ∈ H π a, probRuta π (q π) y) = probRuta π (q π) a :=
        (hn π t ht.le a ha').2 ht
      simp only [mul_sum]
      rw [sum_comm,←sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [←hc,sum_mul,←sum_sub_distrib]
      unfold W
      rw [mul_sum]
      refine sum_le_sum fun y hy => ?_
      have hp : 0 ≤ probRuta π (q π) y := (hn π (t+1) ht y (mem_filter.mp hy).1).1
      rw [←mul_sub,mul_left_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (precioExp _ _ (hinc i π t ht a ha' y hy)) hp
    refine (sum_le_sum (fun π _ => sum_le_sum (baja π))).trans ?_
    calc
      _ = ∑ π, ∑ i, ∑ a ∈ S π, W π a i := sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ i, ∑ π, ∑ a ∈ S π, W π a i := sum_comm
      _ ≤ 0 := sum_nonpos (fun i _ => hder i t ht z)
end
end ReinasTrayecto
