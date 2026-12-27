import ReinasPaso
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}

def lectura (a : Fin s → Finset (Fin r)) (v : Fin r → ℝ) (i : Fin s) :=
  ∑ j ∈ a i, v j

def margen (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (x : Fin s → ℝ) (j : Fin r) :=
  ∑ i ∈ I.filter (fun i => j ∈ a i), x i

def cambia (a : Fin s → Finset (Fin r)) (x : Fin s → ℝ) (v : Fin r → ℝ) (i : Fin s) :=
  x i * Real.exp (lectura a v i)

def calibre (J : Finset (Fin r)) (g v : Fin r → ℝ) : Prop :=
  (∀ j ∉ J, v j = 0) ∧ (∑ j ∈ J, g j * v j) = 0

def energia (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (x : Fin s → ℝ) (v : Fin r → ℝ) :=
  ∑ i ∈ I, x i * (lectura a v i)^2

def brecha (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r))
    (x : Fin s → ℝ) (g : Fin r → ℝ) (γ : ℝ) : Prop :=
  ∀ v, calibre J g v → γ * (∑ j, (v j)^2) ≤ energia a I x v

def cruce (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (x : Fin s → ℝ)
    (j k : Fin r) := ∑ i ∈ I.filter (fun i => j ∈ a i ∧ k ∈ a i), x i

structure Banda (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r))
    (x : Fin s → ℝ) (g : Fin r → ℝ) (δ γ : ℝ) : Prop where
  pos : ∀ i ∈ I, 0 ≤ x i
  corta : ∀ i ∈ I, (a i).card ≤ 4
  vive : ∀ i ∈ I, a i ⊆ J
  nula : ∀ i ∈ I, lectura a g i = 0
  sim : (∑ j ∈ J, g j) = 0
  falta : ∀ j ∈ J, 1 - δ ≤ margen a I x j ∧ margen a I x j ≤ 1
  dos : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → cruce a I x j k ≤ δ
  gap : brecha a I J x g γ

end
end ReinasMascara
