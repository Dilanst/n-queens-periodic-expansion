import Elemental
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# El primer coeficiente periódico, con un enunciado elemental

Este archivo sólo importa la biblioteca general y `Elemental.lean`. Escribe con palabras de los artículos el
perfil continuo, las dos integrales J_R y J_D y el teorema `thm:third`, sin las fórmulas de K₃ y
de B₂.
-/
namespace Elemental
open Finset
noncomputable section

/-- Densidad de un perfil con factores f (filas y columnas), d (diferencias) y s (sumas) en el punto (r, c) del
cuadrado. -/
def densidad (f d s : ℝ → ℝ) (r c : ℝ) : ℝ := f r * f c * d (r-c) * s (r+c)

/-- El perfil continuo normalizado: factores positivos y lipschitzianos; las filas y las columnas llevan masa
uno, y el factor de cada oblicua es lo que le falta a su masa para llegar a uno. -/
structure PerfilContinuo (f d s : ℝ → ℝ) : Prop where
  lisoF : ∃ L, LipschitzOnWith L f (Set.Icc 0 1)
  lisoD : ∃ L, LipschitzOnWith L d (Set.Icc (-1) 1)
  lisoS : ∃ L, LipschitzOnWith L s (Set.Icc 0 2)
  positivoF : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < f t
  positivoD : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < d t
  positivoS : ∀ t ∈ Set.Icc (0:ℝ) 2, 0 < s t
  filas : ∀ r ∈ Set.Icc (0:ℝ) 1, ∫ c in (0:ℝ)..1, densidad f d s r c = 1
  columnas : ∀ c ∈ Set.Icc (0:ℝ) 1, ∫ r in (0:ℝ)..1, densidad f d s r c = 1
  diferencias : ∀ t ∈ Set.Icc (-1:ℝ) 1, (∫ c in (max 0 (-t))..(min 1 (1-t)), densidad f d s (t+c) c) = 1 - d t
  sumas : ∀ q ∈ Set.Icc (0:ℝ) 2, (∫ c in (max 0 (q-1))..(min 1 q), densidad f d s (q-c) c) = 1 - s q

/-- J_R: cuatro casillas en las filas 2/3, 2/3, 0 y 1. -/
def JR (f d s : ℝ → ℝ) : ℝ := ∫ c in (0:ℝ)..(1/3),
  densidad f d s (2/3) c * densidad f d s (2/3) (c+2/3) * densidad f d s 0 c * densidad f d s 1 (c+1/3)

/-- J_D: cuatro casillas en las columnas 1/3, 2/3, 1 y 0. -/
def JD (f d s : ℝ → ℝ) : ℝ := ∫ r in (0:ℝ)..(2/3),
  densidad f d s r (1/3) * densidad f d s (r+1/3) (2/3) * densidad f d s r 1 * densidad f d s (r+1/3) 0

/-- b₃ = (8 J_R + 4 J_D)/3. -/
def b3 (f d s : ℝ → ℝ) : ℝ := (8 * JR f d s + 4 * JD f d s)/3

/-- Coeficientes periódicos en n con resto O(n^(-K-1)) para cada K fijo, con ℓ_n evaluado en el maximizador. El
índice 0 no se usa y se fija en cero. -/
def Desarrollo (c : ℕ → ℤ → ℝ) : Prop :=
  (∀ z, c 0 z = 0) ∧ (∀ s : ℕ, 1 ≤ s → ∃ m : ℕ, 0 < m ∧ ∀ z : ℤ, c s (z+m) = c s z) ∧
  ∀ p : (n : ℕ) → Fin n → Fin n → ℝ, (∃ N, ∀ n ≥ N, Maximo (p n)) → ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ),
    ∀ n ≥ N, |Real.log (cuenta n) - (ell n (p n) + ∑ s ∈ Icc 1 K, c s n/(n:ℝ)^s)| ≤ C/(n:ℝ)^(K+1)

/-- El perfil continuo existe; la serie del desarrollo existe y es única; y para cualquier perfil continuo b₃ es
positivo y el tercer coeficiente es c₃(z) = K₃ + B₂ (−1)^z + b₃ (1 si 3 ∣ z, 0 si no, menos 1/3). -/
def EnunciadoTercero : Prop :=
  (∃ f d s, PerfilContinuo f d s) ∧ ∃ c, Desarrollo c ∧ (∀ c', Desarrollo c' → c' = c) ∧
    ∀ f d s, PerfilContinuo f d s → 0 < b3 f d s ∧ ∃ K₃ B₂ : ℝ, ∀ z : ℤ,
      c 3 z = K₃ + B₂ * (-1)^z + b3 f d s * ((if (3:ℤ) ∣ z then 1 else 0) - 1/3)

end
end Elemental
