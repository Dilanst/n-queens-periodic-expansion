import ReinasOperador.EnunciadosFactorial

namespace ReinasOperador
open Finset
noncomputable section

/-- Multiplicación formal por la serie geométrica de razón i*u. -/
def geometrica (i : ℕ) (c : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) (c 0)
    (fun k prev => c (k+1) + (i:ℝ)*prev)

/-- Expresiones racionales con signo y su serie. El coste mayorante
cuenta un factor 2 por denominador y suma módulos antes de cancelar.
No se requiere que todos los factores procedan de una sola inserción. -/
inductive Paquete (N : ℕ) : ℝ → (ℝ → ℝ) → (ℕ → ℝ) → Prop where
  | constante (r : ℝ) :
      Paquete N |r| (fun _ => r) (fun k => if k = 0 then r else 0)
  | polo {B F c} (i : ℕ) (hi : i ≤ N) (h : Paquete N B F c) :
      Paquete N (2*B) (fun u => F u * (1 - (i:ℝ)*u)⁻¹) (geometrica i c)
  | suma {B D F G c d} (h : Paquete N B F c) (h' : Paquete N D G d) :
      Paquete N (B+D) (fun u => F u + G u) (fun k => c k + d k)
  | mayor {B D F c} (h : Paquete N B F c) (h' : B ≤ D) : Paquete N D F c

def residuo (F : ℝ → ℝ) (c : ℕ → ℝ) (k : ℕ) (x : ℝ) :=
  F x - ∑ i ∈ range k, c i * x^i

def LeyAdjuntaIns : Prop :=
  ∀ {N h : ℕ} {B : ℝ} {F : ℝ → ℝ} {c : ℕ → ℝ},
    Paquete N B F c → h ≤ N →
    Paquete N (2^h*B) (fun u => F u * insercion h u)
      (fun k => ∑ i ∈ range (k+1), coefIns h i * c (k-i))

def LeyColaPaquete : Prop :=
  ∀ {N : ℕ} {B x : ℝ} {F : ℝ → ℝ} {c : ℕ → ℝ}, Paquete N B F c →
    0 ≤ x → (N:ℝ)*x ≤ 1/2 → 0 ≤ B ∧
    ∀ k : ℕ, |residuo F c k x| ≤ B*(2*N*x)^k

def gradoAux (N J : ℕ) := 2*N+5*J+2
def costeMax (N J : ℕ) := 7*N+15*J+6
def mayorante (A s : ℝ) (j : ℕ) := A^j * (j.factorial:ℝ)^51 / s^j

/-- Se incluye el peso de radio en los coeficientes y en F. El índice
a recorre los grados de inserción a+1. -/
def LeyRectangulo : Prop :=
  ∀ {N : ℕ} {s : ℝ} {F : ℕ → ℝ → ℝ} {c : ℕ → ℕ → ℝ}, 1 ≤ s → (2*(N:ℝ))^2 ≤ s →
    (∀ a < N, Paquete N ((s/2)^(a+1)) (F a) (c a)) →
    ∀ J : ℕ, (∑ a ∈ range N, |residuo (F a) (c a) (gradoAux N J+1) (1/s)|)
      ≤ 1 / s^(J+1)

/-- El control de la razón se usa solo hasta el último coste retenido. -/
def LeyExceso : Prop :=
  ∀ (N J : ℕ) {A s : ℝ}, 0 ≤ A → 0 < s → 2*A*(costeMax N J:ℝ)^51 ≤ s →
    (∑ i ∈ range (costeMax N J-J), mayorante A s (J+1+i)) ≤ 2*mayorante A s (J+1)

end
end ReinasOperador
