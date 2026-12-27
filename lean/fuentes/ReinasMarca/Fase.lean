import ReinasMarca.Deriva

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open PowerSeries


def eje (p : PolVW) : Formal := 1 + PowerSeries.X * PowerSeries.C PolVW p
def invEje (p : PolVW) : Formal := PowerSeries.mk fun n => (-p)^n
def lado (p : PolVW) : Formal := PowerSeries.mk (fun n => match n with
  | 0 => 0
  | k+1 => -(escP (((k+3:ℕ):ℝ)⁻¹) * (-p)^(k+3)))

def centroVW := eje varV
def inversoVW := invEje (varV+varW) * invEje (varV-varW)
def accionVW := lado (varV+varW) + lado (varV-varW)

theorem invDerecho (p : PolVW) : eje p * invEje p = 1 := by
  unfold eje
  rw [add_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [map_add,coeff_zero_eq_constantCoeff_apply (X*_),
      map_mul,constantCoeff_X,zero_mul,add_zero,invEje,coeff_mk,pow_zero,coeff_zero_one]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,coeff_C_mul,invEje,coeff_mk,coeff_mk,coeff_one,
      if_neg (Nat.succ_ne_zero n),pow_succ]
    ring

theorem inicialLado (p : PolVW) : constantCoeff PolVW (lado p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,lado,coeff_mk]

theorem inicialAccion : constantCoeff PolVW accionVW = 0 := by
  rw [accionVW,map_add,inicialLado,inicialLado,add_zero]

theorem derivR : Polynomial.derivative (varV+varW) = 1 := by
  simp [varV,varW]

theorem derivC : Polynomial.derivative (varV-varW) = 1 := by
  simp [varV,varW]

theorem sumaEjes :
    eje (varV+varW) + eje (varV-varW) = 2*centroVW := by
  unfold centroVW eje
  rw [map_add,map_sub]
  ring

theorem derivEje (p : PolVW) (hp : Polynomial.derivative p = 1) :
    dv (eje p) = X := by
  rw [eje,dvMas,dvUno,dvPor,dvX,dvConst,hp,map_one]
  ring

theorem derivLado (p : PolVW) (hp : Polynomial.derivative p = 1) :
    X*dv (lado p) = invEje p - 1 + X*C PolVW p := by
  apply PowerSeries.ext
  intro n
  rw [map_add,map_sub,invEje,coeff_mk]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,leeDv,lado,coeff_mk,coeff_one,if_neg (Nat.succ_ne_zero n),coeff_C]
    cases n with
    | zero => simp
    | succ k =>
      have he : Polynomial.derivative (escP (((k+3:ℕ):ℝ)⁻¹)) = 0 :=
        Polynomial.derivative_C
      have hu : escP (((k+3:ℕ):ℝ)⁻¹) * ((k+3:ℕ):PolVW) = 1 := by
        have hn : ((k+3:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+2)
        rw [← map_natCast escP, ← map_mul, inv_mul_cancel₀ hn,map_one]
      simp only [map_neg,Polynomial.derivative_mul,he,zero_mul,zero_add,
        Polynomial.derivative_pow,map_natCast,hp,if_neg (Nat.succ_ne_zero k),sub_zero,add_zero]
      rw [← mul_assoc,← mul_assoc,hu]
      simp [Nat.succ_eq_add_one]
      ring
end
end ReinasMarca
