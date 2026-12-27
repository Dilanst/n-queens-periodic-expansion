import ReinasMarca.Deriva
import Mathlib.Tactic.FieldSimp

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open PowerSeries


/-- Cada coeficiente se calcula con una suma finita en el anillo de partida. -/
def parcialExp (f : Formal) (k : ℕ) := ∑ j ∈ range (k+1), esc ((j.factorial:ℝ)⁻¹) * f^j

def expFis (f : Formal) : Formal :=
  PowerSeries.mk fun k => coeff PolVW k (parcialExp f k)

theorem expInicial (f : Formal) : constantCoeff PolVW (expFis f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,expFis,coeff_mk]
  simp [parcialExp,coeff_zero_one]

theorem factorialBaja (i : ℕ) :
    esc ((((i+1).factorial:ℕ):ℝ)⁻¹) * ((i+1:ℕ):Formal) = esc ((i.factorial:ℝ)⁻¹) := by
  rw [← map_natCast esc (i+1),← map_mul]
  have h : ((i+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ h,mul_one]

theorem dvParcial (f : Formal) (k : ℕ) :
    dv (parcialExp f (k+1)) = parcialExp f k * dv f := by
  unfold parcialExp
  rw [dvFin,sum_range_succ',sum_mul]
  have e : dv (esc ((Nat.factorial 0:ℝ)⁻¹) * f^0) = 0 := by simp [dvUno]
  rw [e,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [dvPor,dvEsc,zero_mul,zero_add,dvPot,← mul_assoc,← mul_assoc,factorialBaja]

theorem igualHasta {f : Formal} (hf : constantCoeff PolVW f = 0)
    {n k : ℕ} (hn : n ≤ k) :
    coeff PolVW n (expFis f) = coeff PolVW n (parcialExp f k) := by
  unfold expFis
  rw [coeff_mk]
  induction k,hn using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have hdiv : (X:Formal)^(k+1) ∣ esc ((((k+1).factorial:ℕ):ℝ)⁻¹) * f^(k+1) :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) (k+1)) _
    have hz := X_pow_dvd_iff.mp hdiv n (Nat.lt_succ_of_le h)
    rw [ih]
    unfold parcialExp
    rw [sum_range_succ _ (k+1),map_add,hz,add_zero]

theorem dvExpFis {f : Formal} (hf : constantCoeff PolVW f = 0) :
    dv (expFis f) = expFis f * dv f := by
  apply PowerSeries.ext
  intro n
  rw [leeDv,igualHasta hf (Nat.le_succ n),← leeDv,dvParcial,
      coeff_mul,coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have he : p.1+p.2 = n := Finset.mem_antidiagonal.mp hp
  have hle : p.1 ≤ n := he ▸ Nat.le_add_right _ _
  rw [igualHasta hf hle]

end
end ReinasMarca
