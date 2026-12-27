import ReinasEmpareja

namespace ReinasNexos.Palabras
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800


open Filter Topology

variable {κ ι : Type} {H : Finset κ} {R b h c s : ℝ}
    {f : Finset κ → ℝ} {Γ : Finset (Finset κ)}

def costo (Γ : Finset (Finset κ)) (R : ℝ) (f : Finset κ → ℝ) :=
  ∑ I ∈ Γ, |diferenciaActiva f I| * R^(I.card-1)

def serie (A : Finset ι) (T : ι → Finset κ) (w : ι → ℝ) (J : Finset κ) :=
  ∑ i ∈ A, if T i ⊆ J then w i else 0

/-- Las letras pueden repetirse. Al cobrar una palabra se usa una vez
su soporte, sin pagar por todos los conjuntos que lo contienen. -/
theorem letra (A : Finset ι) (T : ι → Finset κ) (w : ι → ℝ) (I : Finset κ) :
    diferenciaActiva (serie A T w) I = ∑ i ∈ A, if T i = I then w i else 0 := by
  unfold diferenciaActiva serie
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => diferenciaZeta _

theorem unaVez (Γ : Finset (Finset κ)) (A : Finset ι)
    (T : ι → Finset κ) (w : ι → ℝ) (hr : 1 ≤ R) :
    costo Γ R (serie A T w) ≤ ∑ i ∈ A, |w i| * R^((T i).card-1) := by
  have hp := zero_le_one.trans hr
  unfold costo
  calc
    _ ≤ ∑ I ∈ Γ, ∑ i ∈ A, if T i = I then |w i| * R^((T i).card-1) else 0 := by
      refine sum_le_sum fun I _ => ?_
      rw [letra]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      by_cases he : T i = I
      · subst I
        simp
      simp [he]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      positivity

theorem limite {g : ℕ → Finset κ → ℝ}
    (ht : ∀ I, Tendsto (fun n => g n I) atTop (𝓝 (f I)))
    (hc : ∀ n, costo Γ R (g n) ≤ b) : costo Γ R f ≤ b := by
  have hd (I : Finset κ) :
      Tendsto (fun n => diferenciaActiva (g n) I) atTop (𝓝 (diferenciaActiva f I)) := by
    unfold diferenciaActiva
    exact tendsto_finset_sum _ fun J _ => (ht J).const_mul _
  have hcost : Tendsto (fun n => costo Γ R (g n)) atTop (𝓝 (costo Γ R f)) := by
    unfold costo
    exact tendsto_finset_sum _ fun I _ => (hd I).abs.mul_const _
  exact le_of_tendsto hcost (Eventually.of_forall hc)

theorem resta (hΓ : Γ ⊆ H.powerset) (hr : 1 ≤ R)
    (hf : ∀ J ⊆ H, |f J| ≤ b) (hb : 0 ≤ b) :
    costo Γ R f ≤ b * Real.exp (2*R*H.card) := by
  have hp := zero_le_one.trans hr
  unfold costo
  calc
    _ ≤ ∑ I ∈ H.powerset, b * (2*R)^I.card := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hΓ
        (f:=fun I => b * (2*R)^I.card) (fun _ _ _ => by positivity))
      refine sum_le_sum fun I hi => ?_
      have h : |diferenciaActiva f I| ≤ (2:ℝ)^I.card*b := by
        unfold diferenciaActiva
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _J ∈ I.powerset, b := by
            refine sum_le_sum fun J hj => ?_
            simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
            exact hf J ((mem_powerset.mp hj).trans (mem_powerset.mp (hΓ hi)))
          _ = _ := by simp
      refine (mul_le_mul h (pow_le_pow_right₀ hr (Nat.sub_le I.card 1))
        (by positivity) (by positivity)).trans ?_
      rw [mul_pow]
      exact le_of_eq (by ring)
    _ = b * (1+2*R)^H.card := by
      rw [← mul_sum]
      have he := prod_one_add (f:=fun _ : κ => 2*R) H
      simp only [prod_const] at he
      rw [he]
    _ ≤ _ := by
      have he : 1+2*R ≤ Real.exp (2*R) := by linarith [Real.add_one_le_exp (2*R)]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) he H.card).trans_eq ?_) hb
      rw [← Real.exp_nat_mul,mul_comm]

theorem conserva (hΓ : Γ ⊆ H.powerset) (hr : 1 ≤ R)
    (hf : ∀ J ⊆ H, |f J| ≤ b*Real.exp (-c*s)) (hb : 0 ≤ b)
    (hx : 4*R*H.card ≤ c*s) :
    costo Γ R f ≤ b * Real.exp (-(c*s)/2) := by
  refine (resta hΓ hr hf (by positivity)).trans ?_
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb

end
end ReinasNexos.Palabras
