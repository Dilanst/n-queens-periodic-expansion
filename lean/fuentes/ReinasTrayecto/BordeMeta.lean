import ReinasTrayecto.CentroMeta
import ReinasTrayecto.ArbolMeta
import ReinasTrayecto.FactorMeta
import ReinasTrayecto.CorteMeta
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n r s : ℕ}

def casillasDos (a : Fin s → Finset (Fin r)) (p : Fin s → ℝ) :=
  ∑ i, if (a i).card = 4 then (p i)^2 else 0

def LeyDos : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {D : ℝ},
    0 < n → r ≤ 6*n → 0 ≤ D → equilibrioEn a univ p univ →
    (∀ i, 0 ≤ p i) → (∀ i, (a i).card = 4 → p i ≤ 2*D/(n:ℝ)) →
    0 ≤ casillasDos a p ∧ casillasDos a p ≤ 3*D

/-- Fórmula en una máscara concreta para los dos extremos. Los B positivos
aparecen ya con su fondo de torres descontado. -/
def Formula (J n m : ℕ) (L : Finset ℕ) (U y : ℝ) :=
  ∀ (p : Ind n L → ℝ) (w : Fin L.card → ℝ),
    (∀ i, p i = Real.exp (lectura (inc n L) w i)) → equilibrioEn (inc n L) univ p univ →
    ∃ (x : Fin L.card → ℝ) (B : Fin J → ℝ),
      espectro (corregida (inc n L) p (polar n L)) x ∧
      (∀ i, |B i| ≤ U) ∧
      y = baseTorres m - Real.log ((∏ i, x i) / 2) / 2 -
        (3/2)*casillasDos (inc n L) p + ∑ i, B i

def recargo (J : ℕ) (D g U : ℝ) := cotaDet (2*D) (g/2)/2 + (3/2)*(3*D) + J*U

def LeyExtremo : Prop :=
  ∀ {n t J : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C b c γ U y : ℝ},
    0 < C → 0 < b → 0 < c → 0 < γ → γ ≤ 1 →
    dominio (C/b) (pleno c γ) n → t < n → ParcialLegal π t z →
    b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) → Perfil π t z q C c γ →
    Formula J n (n-t) (vivas π t z) U y →
    |y - baseTorres (n-t) - Real.log 2 / 2| ≤ recargo J (C/b) (pleno c γ) U

def Fronteras (D : Datos n) (π : OrdenFila n) (J : ℕ) (C c γ U : ℝ) :=
  (∀ z : Posicion n, ParcialLegal π 0 z → ∃ q, Perfil π 0 z q C c γ ∧
    Formula J n n (vivas π 0 z) U (D.p - accion π 0 z)) ∧
  ∀ a ∈ tramoReal π (D.F π) D.T, ∃ q, Perfil π a.1 a.2 q C c γ ∧
    Formula J n (n-a.1) (vivas π a.1 a.2) U (pot D π a - accion π a.1 a.2)

def LeyTrayectoria : Prop :=
  ∀ {C b c γ U : ℝ} {J : ℕ}, 0 < C → 0 < b → b < 1 → 0 < c → 0 < γ → γ ≤ 1 →
    ∃ (N : ℕ) (V : ℝ), ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ {D : Datos n} {π : OrdenFila n} {q : Campos n}, D.T = parada b n →
      reconstruye D π q C c γ → Fronteras D π J C c γ U →
      Trayecto D π (elige π q) (accion π) V C b c γ

end
end ReinasTrayecto
