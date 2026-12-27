import ReinasPuente.Tramo
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEstabilidad ReinasEnergia
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000

variable {n : ℕ} {t : ℝ}

/-- Normalización por el margen de la respuesta de la línea, sin la
corrección de calibre en el denominador. -/
def normal (n : ℕ) (t : ℝ) :
    Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℂ :=
  Matrix.of fun i j =>
    ((corregida (inc n (raiz n)) (respuestaEscala n t) (polar n (raiz n)) i j /
      cruce (inc n (raiz n)) univ (respuestaEscala n t) i i : ℝ) : ℂ)

theorem normalDet (n : ℕ) (t : ℝ) :
    (normal n t).det = ((detEscala n t /
      ∏ i, cruce (inc n (raiz n)) univ (respuestaEscala n t) i i : ℝ) : ℂ) := by
  let d := fun i => cruce (inc n (raiz n)) univ (respuestaEscala n t) i i
  let W := Matrix.of fun i j =>
    corregida (inc n (raiz n)) (respuestaEscala n t) (polar n (raiz n)) i j
  have eq : normal n t =
      Complex.ofRealHom.mapMatrix (Matrix.of fun i j => (d i)⁻¹ * W i j) := by
    ext i j
    change ((W i j / d i : ℝ) : ℂ) = (((d i)⁻¹ * W i j : ℝ) : ℂ)
    rw [div_eq_inv_mul]
  rw [eq,← RingHom.map_det,Matrix.det_mul_column (fun i => (d i)⁻¹) W,prod_inv_distrib]
  change (((∏ i, d i)⁻¹ * W.det : ℝ) : ℂ) = ((W.det / ∏ i, d i : ℝ) : ℂ)
  rw [div_eq_inv_mul]

theorem normalLog (hc : ∀ i, cruce (inc n (raiz n)) univ (respuestaEscala n t) i i ≠ 0)
    (hd : (normal n t).det ≠ 0) :
    (Complex.log (normal n t).det).re = 2 * campoB n t := by
  have hdet : detEscala n t ≠ 0 := by
    intro h
    exact hd (by simp [normalDet,h])
  have hprod : (∏ i, cruce (inc n (raiz n)) univ (respuestaEscala n t) i i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  rw [normalDet,Complex.log_ofReal_re,Real.log_div hdet hprod,
     Real.log_prod _ _ (fun i _ => hc i),campoB,diagEscala]
  ring

end
end ReinasTramo

