import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# Comparación estacionaria: objetos comunes

Las funciones de `t` de la comparación estacionaria se representan por sus series de
Taylor en cero. `𝒯` asigna a una casilla la suma de los potenciales de sus cuatro líneas
y `ℛ` integra a lo largo de cada línea. Las potencias de vectores son por componentes.
-/

namespace ReinasComparacion
open PowerSeries
noncomputable section

/-- Vector de los coeficientes de grado `k` de una familia de series. -/
def grado {ι K : Type} [Semiring K] (k : ℕ) (f : ι → PowerSeries K) : ι → K :=
  fun i => coeff K k (f i)

/-- Serie que resulta de aplicar `T` a cada coeficiente. -/
def aplicar {ι κ K : Type} [CommSemiring K] (T : (ι → K) →ₗ[K] (κ → K))
    (f : ι → PowerSeries K) : κ → PowerSeries K :=
  fun j => PowerSeries.mk fun k => T (grado k f) j

/-- Derivada de los márgenes en la medida elegida, `G w = ℛ(p 𝒯 w) + U w`. -/
def derivadaMargen {Cas Lin K : Type} [CommSemiring K] (𝒯 : (Lin → K) →ₗ[K] (Cas → K))
    (ℛ : (Cas → K) →ₗ[K] (Lin → K)) (p : Cas → K) (U : Lin → K) (w : Lin → K) :
    Lin → K :=
  fun ℓ => ℛ (fun c => p c * 𝒯 w c) ℓ + U ℓ * w ℓ

/-- Derivada de una serie de matrices, coeficiente a coeficiente. -/
def derivadaMat {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : PowerSeries (Matrix ι ι K)) : PowerSeries (Matrix ι ι K) :=
  PowerSeries.mk fun k => ((k : K) + 1) • coeff (Matrix ι ι K) (k + 1) M

/-- Primer núcleo de (C.10), `K₁ = S₁ - A(G + E)`. -/
def nucleoUno {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (S₁ A G E : Matrix ι ι K) : Matrix ι ι K :=
  S₁ - A * (G + E)

/-- Segundo núcleo de (C.10), `K₂ = S₂ - A S₁ + (A² - B)(G + E)`. -/
def nucleoDos {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (S₁ S₂ A B G E : Matrix ι ι K) : Matrix ι ι K :=
  S₂ - A * S₁ + (A * A - B) * (G + E)

/-- Coeficiente estacionario de (C.8), `d_{j-1} = -[t^{j+1}]J - [t^{j+2}]l + [t^j]b`.
Es la misma expresión que `estacionarios` de la parte del predictor, para un tablero fijo. -/
def estacionario {K : Type} [Ring K] (J l b : ℕ → K) (j : ℕ) : K :=
  -J (j + 1) - l (j + 2) + b j

end
end ReinasComparacion
