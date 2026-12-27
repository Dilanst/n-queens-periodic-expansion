import ReinasEquilibrio.Base
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

def antes {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val,by omega⟩
def despues {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val+1,by omega⟩
def salto {m : ℕ} (v : Fin m → ℝ) (i : Fin (m-1)) := v (despues i) - v (antes i)
def vt {m : ℕ} (v : Fin m → ℝ) := ∑ i, |salto v i|
def cu {m : ℕ} (v : Fin m → ℝ) := ∑ i, (salto v i)^2

def alto := Real.exp 26000
def bajo := Real.exp (-26000)
def reserva := 8*alto/bajo

def LeyEjes := ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Exacta x →
   vt x.d + vt x.a ≤ reserva → Saltos x.r (C/n) ∧ Saltos x.c (C/n)
def LeyTotal := ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Exacta x → vt x.d + vt x.a ≤ reserva
def LeyOblicuas := ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : ℕ}, 128 ≤ n →
   ∀ {x : Tabla n}, Exacta x → vt x.d + vt x.a ≤ reserva →
   Saltos x.r (C/n) → Saltos x.d (B/n) ∧ Saltos x.a (B/n)
end
end ReinasEquilibrio
