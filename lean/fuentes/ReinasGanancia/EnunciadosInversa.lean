import ReinasExistencia.Inversa
import Mathlib.Algebra.Module.LinearMap.End

namespace ReinasGanancia
open Finset
noncomputable section

/-- Identidad de regularización con a = m+1 en un anillo sin hipótesis
de conmutatividad. La conmutación de K y L debe deducirse. -/
def LeyRegulariza : Prop :=
  ∀ {R : Type} [Ring R] {K L : R}, (1+K)*L = 1 → L*(1+K) = 1 →
    ∀ m : ℕ, L = (∑ i ∈ range (2*m), (-K)^i) + K^m * L * K^m

/-- H conserva los valores puntuales, incluidas las caras. E representa
el espacio de clases. La forma q modela el emparejamiento real y c las
secciones de H. Aquí no se exige construir el operador inverso. -/
structure Nucleo (ι E : Type) [AddCommGroup E] [Module ℝ E] where
  H : ι → ι → ℝ
  c : ι → E
  q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  K : Module.End ℝ E
  L : Module.End ℝ E
  simH : ∀ x y, H x y = H y x
  simq : ∀ u v, q u v = q v u
  adj : ∀ u v, q (K u) v = q u (K v)
  der : (1+K)*L = 1
  izq : L*(1+K) = 1

variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

def Nucleo.J (N : Nucleo ι E) (x y : ι) : ℝ :=
  -N.H x y + N.q (N.c x) (N.L (N.c y))

/-- El índice k cuenta los factores adicionales al primero, por lo que
iterada k corresponde a H elevado por composición a k+1. -/
def Nucleo.iterada (N : Nucleo ι E) : ℕ → ι → ι → ℝ
  | 0 => N.H
  | k+1 => fun x y => N.q (N.c x) ((N.K^k) (N.c y))

/-- La relación R indica que una función representa una clase. Se pide
solo la compatibilidad con restas, las columnas de H y la acción de K. -/
def Secciones (N : Nucleo ι E) (R : (ι → ℝ) → E → Prop) : Prop :=
  (∀ f g u v, R f u → R g v → R (fun x => f x - g x) (u-v)) ∧
  (∀ y, R (fun x => N.H x y) (N.c y)) ∧
  ∀ v, R (fun x => N.q (N.c x) v) (N.K v)

def LeyCaras : Prop :=
  ∀ {ι E : Type} [AddCommGroup E] [Module ℝ E] (N : Nucleo ι E)
    {R : (ι → ℝ) → E → Prop}, Secciones N R →
    (∀ y k, R (fun x => N.iterada k x y) ((N.K^k) (N.c y))) ∧
    (∀ y, R (fun x => N.J x y) (-(N.L (N.c y)))) ∧
    (∀ x, R (N.J x) (-(N.L (N.c x)))) ∧
    ∀ x y, N.J x y = N.J y x ∧
      N.J x y + N.H x y + N.q (N.c x) (-(N.L (N.c y))) = 0 ∧
      N.J x y + N.H x y + N.q (N.c y) (-(N.L (N.c x))) = 0

/-- La potencia residual se reparte entre las dos secciones. La suma
contiene exactamente 2a-1 términos para a = m+1. -/
def LeyExpansionJ : Prop :=
  ∀ {ι E : Type} [AddCommGroup E] [Module ℝ E] (N : Nucleo ι E)
    (m : ℕ) (x y : ι),
    N.J x y = (∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) * N.iterada k x y) +
      N.q ((N.K^m) (N.c x)) (N.L ((N.K^m) (N.c y)))

end
end ReinasGanancia
