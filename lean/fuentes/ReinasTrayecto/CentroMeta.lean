import ReinasTrayecto.Base
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}

def delta (i j : Fin r) : ℝ := if i = j then 1 else 0

def corregida (a : Fin s → Finset (Fin r)) (p : Fin s → ℝ) (g : Fin r → ℝ) (i j : Fin r) :=
  cruce a univ p i j + g i*g j/(∑ k, g k ^ 2)

/-- Ecuaciones de la descomposición ortogonal, sin suponer trazas ni cotas. -/
def espectro (W : Fin r → Fin r → ℝ) (x : Fin r → ℝ) :=
  ∃ U : Fin r → Fin r → ℝ,
    (∀ i j, (∑ k, U i k * U j k) = delta i j) ∧
    (∀ k, (∑ i, (U i k)^2) = 1) ∧
    ∀ i k, (∑ j, W i j * U j k) = x k * U i k

def LeyMomentos : Prop :=
  ∀ {r : ℕ} {W : Fin r → Fin r → ℝ} {x : Fin r → ℝ}, espectro W x →
    (∑ i, (x i - 1)) = (∑ i, (W i i - 1)) ∧
    (∑ i, (x i - 1)^2) = ∑ i, ∑ j, (W i j - delta i j)^2

def energiaDet (D : ℝ) := 2*((6*D)^2+1)
def cotaDet (D γ : ℝ) := 1 + energiaDet D / min γ 1

def LeyDet : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {g x : Fin r → ℝ}
    {D γ : ℝ}, 0 < n → r ≤ 6*n → 0 ≤ D → 0 < γ →
    Banda a univ univ p g (D/(n:ℝ)) γ → equilibrioEn a univ p univ →
    (∑ i, g i ^ 2) ≠ 0 → espectro (corregida a p g) x →
    0 < (∏ i, x i) ∧ |Real.log (∏ i, x i)| ≤ cotaDet D γ

end
end ReinasTrayecto
