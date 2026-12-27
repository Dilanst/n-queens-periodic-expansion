import ReinasTrayecto.EjesMeta
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t : ℕ}

abbrev Campos (n : ℕ) := ℕ → Posicion n → Peso

def elige (π : OrdenFila n) (q : Campos n) : Pesos n :=
  fun t z k => if h : t < n then q t z (cuatro (π ⟨t,h⟩) k) else 0

def reconstruye (D : Datos n) (π : OrdenFila n) (q : Campos n) (C c γ : ℝ) :=
  ∀ t < D.T, ∀ z, ParcialLegal π t z → sinSalida π (D.F π) t z → ¬D.F π t z →
    Perfil π t z (q t z) C c γ

def LeyInsercionReal : Prop :=
  ∀ {C b c γ : ℝ}, 0 < C → 0 < b → 0 < c → 0 < γ → γ ≤ 1 →
    ∃ (ε : ℕ → ℝ) (N : ℕ), ErrorO 1 ε ∧ ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ {t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} (h : t < n),
      ParcialLegal π t z → b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) →
      Perfil π t z q C c γ →
      (∑ k ∈ columnas π t h z, q (cuatro (π ⟨t,h⟩) k)) = 1 ∧
      ∀ k ∈ columnas π t h z,
        |accion π (t+1) (coloca π t h z k) - accion π t z -
          Real.log (q (cuatro (π ⟨t,h⟩) k))| ≤ 14*ε n

def LeyArbol : Prop :=
  ∀ {C b c γ : ℝ}, 0 < C → 0 < b → 0 < c → 0 < γ → γ ≤ 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ {D : Datos n} {π : OrdenFila n} {q : Campos n} {V : ℝ},
      (∀ t ≤ D.T, b*(n:ℝ) ≤ ((n-t:ℕ):ℝ)) → reconstruye D π q C c γ →
      (∀ a ∈ tramoReal π (D.F π) D.T,
        |(pot D π a - accion π a.1 a.2) - (D.p - accion π 0 (restringe π 0 a.2))| ≤ V) →
      Trayecto D π (elige π q) (accion π) V C b c γ

end
end ReinasTrayecto
