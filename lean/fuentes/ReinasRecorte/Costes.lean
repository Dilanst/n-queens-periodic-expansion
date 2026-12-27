import ReinasInserta
import Mathlib.Data.Nat.Choose.Sum

/-! Cota de coste uniforme. La constante C recoge las decoraciones y los
pesos físicos elevados al coste. El exponente factorial 51 se deduce de
los dos recuentos, sin pagar otra vez las particiones ordenadas. -/
namespace ReinasRecorte
noncomputable section
open Finset ReinasOperador

def bruto (C s : ℝ) (j : ℕ) : ℝ :=
  C ^ j * (46 * (j : ℝ)) ^ (23 * j) * (28 * (j : ℝ)) ^ (28 * j) / s ^ j

def baseBruta (C : ℝ) : ℝ := C * 46 ^ 23 * 28 ^ 28 * Real.exp 1 ^ 51

def baseCoste (C : ℝ) : ℝ := 2 * baseBruta C

theorem baseBruta_nn {C : ℝ} (hC : 0 ≤ C) : 0 ≤ baseBruta C := by
  unfold baseBruta
  positivity

theorem baseCoste_nn {C : ℝ} (hC : 0 ≤ C) : 0 ≤ baseCoste C :=
  mul_nonneg (by norm_num) (baseBruta_nn hC)

theorem costeNN {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (j : ℕ) :
    0 ≤ mayorante A s j := by
  unfold mayorante
  positivity

theorem costeBruto {C s : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (j : ℕ) :
    bruto C s j ≤ mayorante (baseBruta C) s j := by
  have hf : (j : ℝ) ^ j ≤ Real.exp 1 ^ j * (j.factorial : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j)
  let B := C ^ j * ((46 : ℝ) ^ 23) ^ j * ((28 : ℝ) ^ 28) ^ j
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    bruto C s j = B * ((j : ℝ) ^ j) ^ 51 / s ^ j := by
      unfold bruto B
      rw [mul_pow, mul_pow 28, ← pow_mul, ← pow_mul, ← pow_mul]
      ring
    _ ≤ B * (Real.exp 1 ^ j * (j.factorial : ℝ)) ^ 51 / s ^ j := by gcongr
    _ = mayorante (baseBruta C) s j := by
      unfold mayorante baseBruta B
      simp only [mul_pow, ← pow_mul]
      ring

theorem costeProducto {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (i j : ℕ) :
    mayorante A s i * mayorante A s j ≤ mayorante A s (i + j) := by
  have hf : (i.factorial : ℝ) * (j.factorial : ℝ) ≤ ((i+j).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  unfold mayorante
  rw [div_mul_div_comm, mul_mul_mul_comm, ← pow_add, ← mul_pow, ← pow_add]
  gcongr

/-- Recurrencia de Pascal sobre las listas efectivas de los lazos. -/
theorem longitudPaso (v j : ℕ) :
    (ReinasCoste.composiciones (v+1) (j+1)).length =
    (ReinasCoste.composiciones v j).length + (ReinasCoste.composiciones (v+1) j).length := by
  simp only [ReinasCoste.composiciones, List.range_succ_eq_map, List.length_flatMap,
    List.map_cons, List.map_map, Function.comp_def, List.length_map, List.sum_cons,
    Nat.add_sub_add_right, Nat.sub_zero]

theorem longitudElegir (j v : ℕ) :
    (ReinasCoste.composiciones (v+1) (j+1)).length = j.choose v := by
  induction j generalizing v with
  | zero =>
    cases v with
    | zero => rfl
    | succ v => simp [longitudPaso, ReinasCoste.composiciones]
  | succ j ih =>
    rw [longitudPaso, ih]
    cases v with
    | zero => simp [ReinasCoste.composiciones]
    | succ v => rw [ih, Nat.choose_succ_succ]

theorem longitudCostes (j : ℕ) :
    (∑ v ∈ Icc 1 (j+1), (ReinasCoste.composiciones v (j+1)).length) = 2 ^ j := by
  have he : Icc 1 (j+1) = (range (j+1)).image Nat.succ := by
    ext v
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨v-1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [he, sum_image (Nat.succ_injective.injOn)]
  simp only [longitudElegir]
  exact Nat.sum_range_choose j

theorem costesPositivos : ∀ (v j : ℕ), ∀ c ∈ ReinasCoste.composiciones v j, ∀ i ∈ c, 0 < i
  | 0, j, c, hc, i, hi => by
    simp only [ReinasCoste.composiciones] at hc
    split at hc <;> simp_all
  | v+1, j, c, hc, i, hi => by
    simp only [ReinasCoste.composiciones, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨k, _, l, hl, rfl⟩ := hc
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact costesPositivos v _ l hl i hi

end
end ReinasRecorte
