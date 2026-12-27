import ReinasMarca.Wick
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace ReinasMarca
open Polynomial
noncomputable section
set_option maxHeartbeats 2200000
variable {R S : Type} [CommRing R] [CommRing S]

theorem momento_mapa (f : R →+* S) (r : R) (n : ℕ) :
    f (momentoG r n) = momentoG (f r) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [momentoG]
  | one => simp [momentoG]
  | more n h _ => simp [momentoG,h]

theorem gauss_mapa (f : R →+* S) (r : R) (p : R[X]) :
    f (gaussFormal r p) = gaussFormal (f r) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,map_add,hp,hq]
  | monomial n a => rw [map_monomial,gauss_monomio,gauss_monomio,map_mul,momento_mapa]

theorem momento_signo (r : R) (n : ℕ) :
    (-1:R)^n * momentoG r n = momentoG r n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [momentoG]
  | more n h _ =>
    change (-1:R)^(n+2) * momentoG r (n+2) = momentoG r (n+2)
    rw [pow_add]
    simp only [momentoG]
    calc
      _ = r*((n:R)+1)*((-1:R)^n * momentoG r n) := by ring
      _ = _ := by rw [h]

theorem gauss_reflejo (r : R) (p : R[X]) :
    gaussFormal r (p.comp (-X)) = gaussFormal r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,map_add,map_add,hp,hq]
  | monomial n a =>
    have h : C ((-1:R)^n) = (-1:R[X])^n := by simp
    rw [monomial_comp,neg_eq_neg_one_mul (X:R[X]),mul_pow,← h,← mul_assoc,← map_mul,
      C_mul_X_pow_eq_monomial,gauss_monomio,gauss_monomio]
    calc
      _ = ((-1:R)^n * momentoG r n) * a := by ring
      _ = _ := by rw [momento_signo]

theorem wick_monomio (i j : ℕ) (a : ℝ) :
    wick (monomial i (monomial j a)) = momentoG (1/4:ℝ) i * (momentoG (1/2:ℝ) j * a) := by
  rw [wick,gauss_monomio,← momento_mapa (C : ℝ →+* ℝ[X]),← Polynomial.smul_eq_C_mul,
    map_smul,smul_eq_mul,gauss_monomio]

def reflejaInterior : ℝ[X] →+* ℝ[X] :=
  (Polynomial.aeval (R:=ℝ) (-(X:ℝ[X]))).toRingHom

/-- Simetría simultánea v ↦ -v, w ↦ -w. Se eleva a la serie aplicando
PowerSeries.map a sus coeficientes. -/
def reflejo : (ℝ[X])[X] →+* (ℝ[X])[X] :=
  (Polynomial.aeval (R:=ℝ[X]) (-(X:(ℝ[X])[X]))).toRingHom.comp (mapRingHom reflejaInterior)

theorem reflejaInterior_aplica (p : ℝ[X]) : reflejaInterior p = p.comp (-X) := rfl

theorem reflejo_aplica (p : (ℝ[X])[X]) :
    reflejo p = (p.map reflejaInterior).comp (-X) := rfl

theorem reflejo_real (a : ℝ) : reflejo (C (C a)) = C (C a) := by
  rw [reflejo_aplica,map_C,reflejaInterior_aplica,C_comp,C_comp]

theorem reflejo_v : reflejo X = -X := by
  rw [reflejo_aplica,Polynomial.map_X,X_comp]

theorem reflejo_w : reflejo (C (X:ℝ[X])) = -(C (X:ℝ[X])) := by
  rw [reflejo_aplica,map_C,reflejaInterior_aplica,X_comp,C_comp,map_neg]

theorem wick_reflejo (p : (ℝ[X])[X]) : wick (reflejo p) = wick p := by
  have h : reflejaInterior (C (1/4:ℝ)) = C (1/4:ℝ) := by
    rw [reflejaInterior_aplica,C_comp]
  have hg := gauss_mapa reflejaInterior (C (1/4:ℝ)) p
  rw [h] at hg
  rw [wick,reflejo_aplica,gauss_reflejo,← hg,reflejaInterior_aplica,gauss_reflejo,wick]

theorem wick_anula_impar (p : (ℝ[X])[X]) (hp : reflejo p = -p) : wick p = 0 := by
  have h := wick_reflejo p
  rw [hp,wick_menos] at h
  linarith

end
end ReinasMarca
