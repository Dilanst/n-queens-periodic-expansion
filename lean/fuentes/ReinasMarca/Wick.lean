import ReinasCorrespondencia
import Mathlib.Algebra.Polynomial.Derivative

namespace ReinasMarca
open Polynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {R : Type} [CommRing R]

/-- Momento univariado. El parámetro es la varianza. -/
def momentoG (r : R) : ℕ → R
  | 0 => 1
  | 1 => 0
  | n+2 => r * ((n:R)+1) * momentoG r n

/-- Funcional sobre los polinomios, definido por suma finita de coeficientes. -/
def gaussFormal (r : R) : R[X] →ₗ[R] R :=
  Polynomial.lsum (fun n => momentoG r n • (LinearMap.id : R →ₗ[R] R))

theorem gauss_monomio (r : R) (n : ℕ) (a : R) :
    gaussFormal r (monomial n a) = momentoG r n * a := by
  change (monomial n a : R[X]).sum (fun k b => momentoG r k * b) = _
  exact sum_monomial_index a (fun k b => momentoG r k * b) (mul_zero _)

theorem gauss_constante (r a : R) : gaussFormal r (C a) = a := by
  rw [← monomial_zero_left, gauss_monomio,momentoG,one_mul]

theorem gauss_uno (r : R) : gaussFormal r 1 = 1 := by
  simpa using gauss_constante r 1

/-- Integración por partes formal para toda inversa d de la varianza.
Se comprueba en monomios, incluido el término constante. -/
theorem gauss_ibp (r d : R) (hd : d*r = 1) (p : R[X]) :
    gaussFormal r (derivative p - C d * X * p) = 0 := by
  have aux (q : R[X]) : gaussFormal r (derivative q) = d * gaussFormal r (X*q) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add,hp,hq,mul_add (X:R[X]),map_add,mul_add d]
    | monomial n a =>
      cases n with
      | zero =>
        rw [derivative_monomial,X_mul_monomial,gauss_monomio,gauss_monomio]
        simp [momentoG]
      | succ n =>
        rw [derivative_monomial_succ,X_mul_monomial,gauss_monomio,gauss_monomio]
        change momentoG r n * (a * ((n:R)+1)) = d * (momentoG r (n+2) * a)
        simp only [momentoG]
        calc
          _ = (d*r)*(((n:R)+1)*momentoG r n*a) := by rw [hd];ring
          _ = _ := by ring
  rw [map_sub,aux,mul_assoc (C d),← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,sub_self]

/-- v es la X exterior y w la interior. Las varianzas 1/4 y 1/2 del
lema factorial se aplican a las dos variables independientes. -/
def wick (p : (ℝ[X])[X]) : ℝ :=
  gaussFormal (1/2:ℝ) (gaussFormal (C (1/4:ℝ)) p)

def wickLineal : (ℝ[X])[X] →ₗ[ℝ] ℝ :=
  (gaussFormal (1/2:ℝ)).comp ((gaussFormal (C (1/4:ℝ))).restrictScalars ℝ)

theorem wick_uno : wick 1 = 1 := by
  rw [wick,gauss_uno,gauss_uno]

theorem wick_cero : wick 0 = 0 := wickLineal.map_zero

theorem wick_suma (p q : (ℝ[X])[X]) : wick (p+q) = wick p + wick q :=
  wickLineal.map_add p q

theorem wick_resta (p q : (ℝ[X])[X]) : wick (p-q) = wick p - wick q :=
  map_sub wickLineal p q

theorem wick_menos (p : (ℝ[X])[X]) : wick (-p) = -wick p := map_neg wickLineal p

theorem wick_nat (k : ℕ) (p : (ℝ[X])[X]) : wick ((k:(ℝ[X])[X])*p) = (k:ℝ)*wick p := by
  rw [← nsmul_eq_mul,← nsmul_eq_mul]
  exact map_nsmul wickLineal k p

theorem wick_real (x : ℝ) (p : (ℝ[X])[X]) : wick (x • p) = x * wick p :=
  wickLineal.map_smul x p

theorem wick_ibp (p : (ℝ[X])[X]) : wick (derivative p - 4 * X * p) = 0 := by
  have h : (C (4:ℝ)) * C (1/4:ℝ) = 1 := by rw [← map_mul]; norm_num
  have hp := gauss_ibp _ _ h p
  have hc : C (C (4:ℝ)) = (4 : (ℝ[X])[X]) := by rw [map_ofNat,map_ofNat]
  rw [hc] at hp
  rw [wick,hp,map_zero]

end
end ReinasMarca
