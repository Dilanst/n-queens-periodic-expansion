import ReinasAnaliticas.Base

/-! El índice cero designa la clase de los múltiplos de seis.
Las cotas asintóticas se aplican a tamaños positivos. -/
namespace ReinasAnaliticas
noncomputable section

def signo (n : ℕ) : ℝ := if n % 2 = 0 then 1 else -1
def tercio (n : ℕ) : ℝ := (if n % 3 = 0 then 1 else 0) - 1/3
def c3 (K B b : ℝ) (n : ℕ) : ℝ := K + B * signo n + b * tercio n

def Rango (B b : ℝ) : Prop := B < -(101/100) ∧ 2 < b ∧ b < 501/250

def Separacion (f : ℕ → ℝ) : Prop :=
  f 2 = f 4 ∧ f 1 = f 5 ∧ 2/125 < f 0 - f 2 ∧
  2/125 < f 1 - f 0 ∧ 2/125 < f 3 - f 1

def Minimo (f : ℕ → ℝ) (p : ℕ) : Prop :=
  0 < p ∧ Periodo f p ∧ ∀ q : ℕ, Periodo f q → p ∣ q

def ClasesSeis : Prop :=
  ∀ K B b : ℝ, Rango B b →
    2/125 < 2 * |B| - b ∧ Separacion (c3 K B b) ∧ Minimo (c3 K B b) 6

def F (R : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)^2 * R n
def D (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (F R (n+1) - 2 * F R n + F R (n-1))

def Resto (R : ℕ → ℝ) (a c K B b C : ℝ) (N : ℕ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, N ≤ n → 0 < n →
    |R n - (a / n + c / (n : ℝ)^2 + c3 K B b n / (n : ℝ)^3)| ≤ C / (n : ℝ)^4

def CotaSegunda : Prop :=
  ∀ (R : ℕ → ℝ) (a c K B b C M : ℝ) (N : ℕ),
  Resto R a c K B b C N → (∀ m, |c3 K B b m| ≤ M) →
  ∀ n : ℕ, 2 ≤ n → N+1 ≤ n →
    |D R n - (-4 * B * signo n - 3 * b * tercio n)| ≤ (3*M + 7*C) / n

def Alterna (R : ℕ → ℝ) : Prop := ∃ N₀ : ℕ, ∀ n ≥ N₀, 3/100 < signo n * D R n

def AlternanciaEventual : Prop :=
  ∀ (R : ℕ → ℝ) (a c K B b C : ℝ) (N : ℕ),
  Resto R a c K B b C N → Rango B b → Alterna R

def residuoLog (Q logPred : ℕ → ℝ) (n : ℕ) := Real.log (Q n) - logPred n

def Aplicacion : Prop :=
  ∀ (Q logPred : ℕ → ℝ) (a c K B b C : ℝ) (N : ℕ),
    Resto (residuoLog Q logPred) a c K B b C N → Rango B b →
    Minimo (c3 K B b) 6 ∧ Separacion (c3 K B b) ∧ Alterna (residuoLog Q logPred)

def Controles : Prop :=
  (¬ Separacion (c3 0 (-1) 2)) ∧
  (¬ Minimo (c3 0 0 2) 6) ∧ (¬ Minimo (c3 0 (-2) 0) 6) ∧
  (¬ Alterna (fun _ => 0)) ∧
  (¬ ∀ K B b : ℝ, Rango B b → c3 K B b 3 < c3 K B b 2)
end
end ReinasAnaliticas
