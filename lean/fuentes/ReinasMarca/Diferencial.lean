import ReinasMarca.Fase
import ReinasMarca.Exponencial

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open PowerSeries


theorem sumaInversos :
    invEje (varV+varW) + invEje (varV-varW) = 2*centroVW*inversoVW := by
  rw [← sumaEjes, inversoVW]
  generalize hp : varV+varW = p
  generalize hq : varV-varW = q
  calc
    _ = (eje q * invEje q)*invEje p + (eje p * invEje p)*invEje q := by
      rw [invDerecho,invDerecho,one_mul,one_mul]
    _ = _ := by ring

theorem dInvEje (p : PolVW) (hp : Polynomial.derivative p = 1) :
    dv (invEje p) = -X * invEje p ^ 2 := by
  have h := congrArg dv (invDerecho p)
  rw [dvPor,derivEje p hp,dvUno] at h
  calc
    _ = (dv (invEje p))*(eje p*invEje p) := by rw [invDerecho,mul_one]
    _ = (X * invEje p + eje p * dv (invEje p)) * invEje p - X*invEje p^2 := by ring
    _ = _ := by rw [h]; ring

theorem dInverso : dv inversoVW = -2*X*centroVW*inversoVW^2 := by
  calc
    _ = -X*inversoVW*(invEje (varV+varW) + invEje (varV-varW)) := by
      unfold inversoVW
      rw [dvPor,dInvEje _ derivR,dInvEje _ derivC]
      ring
    _ = _ := by rw [sumaInversos]; ring

theorem dAccion :
    X*(dv accionVW - 4*C PolVW varV) = 2*centroVW*(inversoVW-1) := by
  rw [accionVW,dvMas,mul_sub,mul_add,derivLado _ derivR,derivLado _ derivC]
  rw [map_add,map_sub,← sub_eq_zero]
  have h := sumaInversos
  unfold centroVW eje at h ⊢
  rw [← sub_eq_zero] at h
  convert h using 1
  ring

def densidad (h : ℕ) := expFis accionVW * inversoVW^(h+1)
def integrando (h : ℕ) := expFis accionVW * centroVW * inversoVW^(h+1)

/-- Derivada de toda la densidad, incluido el jacobiano de la marca de contacto. -/
theorem diferencial (h : ℕ) :
    X*(dv (densidad h) - (C PolVW (4*varV))*densidad h) =
      2 * ((integrando (h+1) - X^2 * (((h+1:ℕ):Formal)*integrando (h+1))) -
        integrando h) := by
  unfold densidad integrando
  rw [dvPor,dvExpFis inicialAccion,dvPot,dInverso,map_mul,map_ofNat]
  calc
    _ = expFis accionVW * inversoVW^(h+1) * (X*(dv accionVW - 4*C PolVW varV)) -
          2*X^2*centroVW*expFis accionVW*((h+1:ℕ):Formal)*inversoVW^(h+2) := by ring
    _ = _ := by rw [dAccion]; ring
end
end ReinasMarca
