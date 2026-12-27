import ReinasC2Cambio
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds

namespace ReinasC2Soportes.Conteo
open ReinasEmpareja.Local (Sitio)
open ReinasInserta ReinasC2Radios.Franja
open Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200

variable {ι : Type} {s d : ℕ} {A : Finset (Sitio s)}
  {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}

theorem numero (T : Finset ι) (d : ℕ) :
    (T.powerset.filter (fun U => U.card ≤ d)).card ≤ (1 + T.card)^d := by
  classical
  let F := T.powerset.filter (fun U => U.card ≤ d)
  have h : ∀ x ∈ F, (x : Finset ι).card ∈ range (d+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  have c : F.card = ∑ j ∈ range (d+1), (F.filter (fun U => U.card = j)).card := by
    exact card_eq_sum_card_fiberwise (f:=Finset.card) h
  change F.card ≤ _
  rw [c,add_comm 1,add_pow]
  refine sum_le_sum fun i hi => ?_
  have hsub : F.filter (fun U => U.card = i) ⊆ T.powersetCard i := by
    intro U hU
    rw [powersetCard_eq_filter]
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hU).1).1,(mem_filter.mp hU).2⟩
  refine (card_le_card hsub).trans ?_
  rw [card_powersetCard,one_pow,mul_one]
  exact (Nat.choose_le_pow T.card i).trans
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem leLado (A : Finset (Sitio s)) : A.card ≤ s^2 := by
  simpa [Sitio,sq] using A.card_le_univ

theorem caras (A : Finset (Sitio s)) (d : ℕ) (D : Sitio s → Sitio s → Prop) :
    ((A.powerset.filter (fun U => U.card ≤ d ∧ ReinasNexos.Aisladas.cubierta D U)).card : ℝ) ≤
    (1+(s:ℝ)^2)^d := by
  have h : A.powerset.filter (fun U => U.card ≤ d ∧ ReinasNexos.Aisladas.cubierta D U)
      ⊆ A.powerset.filter (fun U => U.card ≤ d) :=
    fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩
  have hf := (card_le_card h).trans ((numero A d).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (leLado A) 1) d))
  exact_mod_cast hf

theorem alternada {f g : Finset ι → ℝ} {U : Finset ι} {ε : ℝ}
    (h : ∀ V ⊆ U, |f V - g V| ≤ ε) :
    |diferenciaActiva f U - diferenciaActiva g U| ≤ 2^U.card * ε := by
  unfold diferenciaActiva
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ U.powerset, ε := by
      refine sum_le_sum fun V hv => ?_
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact h V (mem_powerset.mp hv)
    _ = _ := by simp [nsmul_eq_mul]

def corte (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (g : Finset (Sitio s) → ℝ) (d : ℕ) :=
  ∑ U ∈ A.powerset.filter (fun U => U.card ≤ d ∧ ReinasNexos.Aisladas.cubierta D U),
    diferenciaActiva g U

theorem transfiere {f g : Finset (Sitio s) → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ V ⊆ A, V.card ≤ d → |f V - g V| ≤ 4*ε) :
    |corte A D f d - corte A D g d| ≤ 4*(2:ℝ)^d * (1+(s:ℝ)^2)^d * ε := by
  unfold corte
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let T := A.powerset.filter (fun U => U.card ≤ d ∧ ReinasNexos.Aisladas.cubierta D U)
  calc
    _ ≤ ∑ _ ∈ T, (2:ℝ)^d * (4*ε) := by
      refine sum_le_sum fun U hu => ?_
      obtain ⟨hu',hd,_⟩ := mem_filter.mp hu
      exact (alternada (U:=U) (fun V hv =>
        h V (hv.trans (mem_powerset.mp hu')) ((card_le_card hv).trans hd))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (by positivity))
    _ = (T.card:ℝ)*((2:ℝ)^d * (4*ε)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (1+(s:ℝ)^2)^d*((2:ℝ)^d * (4*ε)) :=
      mul_le_mul_of_nonneg_right (caras A d D) (by positivity)
    _ = _ := by ring

end
end ReinasC2Soportes.Conteo
