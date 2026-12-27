import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Sum
import ReinasC2Radios.Traslado
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace ReinasC2Cambio.Suma
open ReinasC2Radios.Traslado ReinasC2Campo ReinasC2Paso
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open Finset Filter Topology Metric
open scoped Classical NNReal ENNReal
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

variable {s : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {ζ χ δ : ℝ} {P : ReinasC2Gamma.Carta.Datos A M ζ χ δ}


variable {C R : ℝ} {u : Origen s} {y z : Punto s}

def masa (x : Punto s) : ℝ := ∑ i, |x i|

theorem positiva (x : Punto s) : 0 ≤ masa x := sum_nonneg fun _ _ => abs_nonneg _

theorem potencia (x : Punto s) (l : ℕ) :
    (∑ i : Fin l → Sitio s, ∏ t, |x (i t)|) = masa x ^ l := by
  rw [← Fintype.prod_sum (κ:=fun _ : Fin l => Sitio s) (fun _ i => |x i|)]
  simp [masa]

def par (u : Origen s) (y z : Punto s) (q : ℕ × ℕ) :=
  ∑ i : Fin q.1 → Sitio s, termino u (esc y) q.1 i q.2 ∅ * ∏ t, z (i t)

theorem precio (hu : Acota u C R)
    {l j : ℕ} (h : 2 ≤ l+j) (i : Fin l → Sitio s) (y : Punto s) :
    |termino u (esc y) l i j ∅| ≤
    ((l+j).choose j : ℝ) * (C*s*(R/s)^(l+j) * masa y ^ j) := by
  unfold termino
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((l+j).choose j : ℝ)),← potencia,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (hu _ h _) (prod_nonneg fun _ _ => abs_nonneg _)

theorem fila (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : Acota u C R)
    (hy : R/s * masa y ≤ 1/4) (l : ℕ) (i : Fin l → Sitio s) :
    Summable (fun j => termino u (esc y) l i j ∅) := by
  have hv := positiva y
  have hh : 2*(R/s)*masa y < 1 := by linarith
  apply Summable.of_norm_bounded_eventually_nat _
    ((summable_geometric_of_lt_one (by positivity) hh).mul_left (C*s*(2*(R/s))^l))
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [Real.norm_eq_abs]
  have hch : ((l+j).choose j : ℝ) ≤ 2^(l+j) := by
    exact_mod_cast (Nat.choose_le_two_pow (l+j) j (by omega)).le
  refine (precio hu (j:=j) (by omega) i y).trans ?_
  refine (mul_le_mul_of_nonneg_right hch (by positivity :
    0 ≤ C*s*(R/s)^(l+j) * masa y ^ j)).trans (le_of_eq ?_)
  rw [pow_add,pow_add,mul_pow,mul_pow,mul_pow]
  ring

theorem precioPar (hu : Acota u C R)
    {l j : ℕ} (h : 2 ≤ l+j) (y z : Punto s) :
    |par u y z (l,j)| ≤
    ((l+j).choose j : ℝ) * (C*s*(R/s)^(l+j) * masa y ^ j) * masa z ^ l := by
  rw [← potencia z, mul_sum]
  unfold par
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (precio hu h i y) (prod_nonneg fun _ _ => abs_nonneg _)

theorem agrupa {f : ℕ × ℕ → ℝ}
    (h : Summable (fun n : ℕ => ∑ q ∈ antidiagonal n, |f q|)) :
    HasSum f (∑' n : ℕ, ∑ q ∈ antidiagonal n, f q) := by
  have hs : Summable f := by
    apply summable_norm_iff.mp
    rw [← Finset.sigmaAntidiagonalEquivProd.summable_iff]
    refine (summable_sigma_of_nonneg (fun x => norm_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    conv at h => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype]
    simp only [Real.norm_eq_abs] at *
    exact h
  convert hs.hasSum using 1
  conv_lhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
  exact ((sigmaAntidiagonalEquivProd.summable_iff.mpr hs).tsum_sigma'
    (fun _ => (hasSum_fintype _).summable)).symm

theorem suma (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : Acota u C R)
    (hyz : R/s * (masa y + masa z) ≤ 3/4) :
    HasSum (par u y z) (∑' n : ℕ, ∑ q ∈ antidiagonal n, par u y z q) := by
  apply agrupa
  have hy := positiva y
  have hz := positiva z
  have hh : R/s * (masa z + masa y) < 1 := by linarith
  apply Summable.of_norm_bounded_eventually_nat _
    ((summable_geometric_of_lt_one (by positivity) hh).mul_left (C*s))
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_pow,add_pow,mul_sum,mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hle : l ≤ n := Nat.le_of_lt_succ (mem_range.mp hl)
  have h := precioPar hu (l:=l) (j:=n-l) (by omega) y z
  refine h.trans (le_of_eq ?_)
  rw [Nat.add_sub_of_le hle,Nat.choose_symm hle]
  ring

end
end ReinasC2Cambio.Suma
