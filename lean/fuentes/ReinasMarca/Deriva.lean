import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

abbrev PolVW := Polynomial (Polynomial ℝ)
abbrev Formal := PowerSeries PolVW

def varV : PolVW := Polynomial.X
def varW : PolVW := Polynomial.C Polynomial.X
def escP : ℝ →+* PolVW := Polynomial.C.comp Polynomial.C
def esc : ℝ →+* Formal := (PowerSeries.C PolVW).comp escP

open PowerSeries

/-- Derivación en v, manteniendo w y el parámetro formal independientes. -/
def dv (f : Formal) : Formal :=
  PowerSeries.mk fun k => Polynomial.derivative (coeff PolVW k f)

theorem leeDv (f : Formal) (k : ℕ) :
    coeff PolVW k (dv f) = Polynomial.derivative (coeff PolVW k f) :=
  by rw [dv,coeff_mk]

theorem dvMas (f g : Formal) : dv (f+g) = dv f + dv g := by
  apply PowerSeries.ext
  intro n
  rw [map_add,leeDv,leeDv,leeDv,map_add,Polynomial.derivative_add]

theorem dvMenos (f g : Formal) : dv (f-g) = dv f - dv g := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,leeDv,leeDv,leeDv,map_sub,map_sub]

theorem dvPor (f g : Formal) : dv (f*g) = dv f * g + f * dv g := by
  apply PowerSeries.ext
  intro n
  simp only [leeDv, map_add, coeff_mul, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem dvConst (p : PolVW) : dv (C PolVW p) = C PolVW (Polynomial.derivative p) := by
  apply PowerSeries.ext
  intro n
  rw [leeDv,coeff_C,coeff_C]
  split <;> simp

theorem dvUno : dv 1 = 0 := by
  simpa using dvConst (1:PolVW)

theorem dvX : dv X = 0 := by
  apply PowerSeries.ext
  intro n
  rw [leeDv,coeff_X]
  split <;> simp

theorem dvEsc (x : ℝ) : dv (esc x) = 0 := by
  change dv (C PolVW (Polynomial.C (Polynomial.C x))) = 0
  rw [dvConst,Polynomial.derivative_C,map_zero]

theorem dvPot (f : Formal) (k : ℕ) : dv (f^(k+1)) = (k+1:ℕ) * f^k * dv f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),dvPor,ih,pow_succ]
    push_cast
    ring

theorem dvFin {ι : Type} (s : Finset ι) (f : ι → Formal) :
    dv (∑ i ∈ s, f i) = ∑ i ∈ s, dv (f i) := by
  apply PowerSeries.ext
  intro n
  simp only [leeDv,map_sum,Polynomial.derivative_sum]

theorem leeNatPor (k n : ℕ) (f : Formal) :
    coeff PolVW k ((n:Formal)*f) = n * coeff PolVW k f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem leeExpX (f : Formal) (n : ℕ) :
    coeff PolVW (n+2) (X^2*f) = coeff PolVW n f := by rw [coeff_X_pow_mul]

end
end ReinasMarca
