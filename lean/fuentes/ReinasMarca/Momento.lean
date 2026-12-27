import ReinasMarca.Diferencial
import ReinasMarca.Wick
import ReinasOperador.EnunciadosFactorial

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open PowerSeries


def leeW (n : ℕ) (f : Formal) := wick (coeff PolVW n f)
def momento (h k : ℕ) := leeW (2*k) (integrando h)

theorem ibpSerie (F : Formal) (n : ℕ) :
    leeW n (X*(dv F - C PolVW (4*varV)*F)) = 0 := by
  unfold leeW
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,wick_cero]
  | succ n =>
    rw [coeff_succ_X_mul,map_sub,leeDv,coeff_C_mul]
    exact wick_ibp _

theorem leeResta (F G : Formal) (n : ℕ) :
    leeW n (F-G) = leeW n F - leeW n G := by
  rw [leeW,leeW,leeW,map_sub,wick_resta]

theorem leeNat (F : Formal) (m n : ℕ) :
    leeW n ((m:Formal)*F) = (m:ℝ)*leeW n F := by
  rw [leeW,leeW,leeNatPor,wick_nat]

theorem leeContacto (h k : ℕ) :
    leeW (2*k) (integrando h - X^2 * ((h:Formal)*integrando h)) =
      ReinasOperador.marca momento h k := by
  rw [leeResta]
  cases k with
  | zero =>
    rw [Nat.mul_zero,leeW,leeW,coeff_zero_eq_constantCoeff_apply (X^2*_),
      map_mul,map_pow,constantCoeff_X,zero_pow (by decide : 2 ≠ 0),zero_mul,
      wick_cero,sub_zero,ReinasOperador.marca]
    rfl
  | succ k =>
    rw [ReinasOperador.marca,show 2*(k+1) = 2*k+2 by omega]
    unfold momento leeW
    rw [leeExpX,leeNatPor,wick_nat,show 2*(k+1) = 2*k+2 by omega]

theorem recurrencia (h k : ℕ) :
    ReinasOperador.marca momento (h+1) k = momento h k := by
  have e := ibpSerie (densidad h) (2*k)
  rw [diferencial,show (2:Formal) = ((2:ℕ):Formal) by simp,
    leeNat,leeResta,leeContacto] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))

theorem invInicial (p : PolVW) : constantCoeff PolVW (invEje p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, invEje, coeff_mk, pow_zero]

theorem momentoInicial (h : ℕ) : momento h 0 = 1 := by
  unfold momento leeW integrando
  simp only [Nat.mul_zero, coeff_zero_eq_constantCoeff_apply, map_mul,expInicial,
    map_pow, inversoVW, invInicial,centroVW,eje,map_add,constantCoeff_X,
    map_one,zero_mul,add_zero,one_mul,one_pow,wick_uno]
end
end ReinasMarca
