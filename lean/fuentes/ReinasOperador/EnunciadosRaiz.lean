import ReinasOperador.EnunciadosFactorial
import ReinasGanancia.EnunciadosOrden

namespace ReinasOperador
open Finset ReinasGanancia ReinasExistencia ReinasAnaliticas
noncomputable section

/-- El fondo sin índices marcados se usa en la raíz a todo orden J. -/
def LeyLogFondo : Prop :=
  ∀ {n : ℕ}, 0 < n →
    Real.log (fondo n 0) = (n:ℝ) + Real.log ((n.factorial:ℝ)/(n:ℝ)^n)

def inicial (P det : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J n : ℕ) : ℝ :=
  P n + Real.log (fondo n 0) - (1/2)*Real.log (det n/2) +
    ∑ j ∈ range (J+1), (B j n - T j n)

def junta (a B : ℕ → ℕ → ℝ) (j n : ℕ) : ℝ :=
  a j n + (n:ℝ)^j * B j n

/-- L recoge el término dominante de Stirling. La contribución T de las
torres puras se compara con los coeficientes γ a todo orden positivo.
El coste cero queda en la parte que contiene el determinante. -/
def principal (P det L : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  P n - (1/2)*Real.log (det n/2) + (B 0 n - T 0 n) + L n

def residuoStirling (L γ : ℕ → ℝ) (J n : ℕ) : ℝ :=
  (n:ℝ) + Real.log ((n.factorial:ℝ)/(n:ℝ)^n) - L n -
    parcial (fun j _ => γ j) J n

def LeyCancelacionRaiz : Prop :=
  ∀ (P det L γ : ℕ → ℝ) (a B T : ℕ → ℕ → ℝ) (J n : ℕ), 0 < n →
    (∀ i < J, T (i+1) n = γ (i+1)/(n:ℝ)^(i+1)) →
    inicial P det B T J n - parcial (junta a B) J n =
      principal P det L B T n - parcial a J n + residuoStirling L γ J n

/-- Paso al enunciado heredado para una misma familia de potenciales.
La identificación de los coeficientes universales y las dos expansiones
de partida permanecen como hipótesis separadas. -/
def LeyRaizOperador : Prop :=
  ∀ (D : OrdenMotor) (P det L γ ℓ : ℕ → ℝ) (a B T : ℕ → ℕ → ℝ),
    (∀ J : ℕ, 1 ≤ J → ∃ M : ℕ, ∀ n ≥ M, 0 < n →
      (D J n).p = inicial P det B T J n ∧
      ∀ i < J, T (i+1) n = γ (i+1)/(n:ℝ)^(i+1)) →
    (∀ J : ℕ, 1 ≤ J → ErrorO (J+1) (residuoStirling L γ J)) →
    (∀ J : ℕ, 1 ≤ J → ErrorO (J+1)
      (fun n => principal P det L B T n - ℓ n - parcial a J n)) →
    OrdenRaiz D ℓ (junta a B)

end
end ReinasOperador
