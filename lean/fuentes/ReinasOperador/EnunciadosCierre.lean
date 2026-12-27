import ReinasOperador.EnunciadosEnlace
import ReinasOperador.EnunciadosRaiz
import ReinasOperador.EnunciadosFila
import ReinasGanancia.EnunciadosFinal

namespace ReinasOperador
open Finset ReinasExistencia ReinasAnaliticas ReinasGanancia ReinasTaylor
noncomputable section

/-- Reemplaza el precio logarítmico por los paquetes de cada fila. -/
def PaquetesDeFila (D : OrdenMotor) : Prop :=
  ∃ (lam cara fuera : ℝ) (σ : ℕ → ℝ), 0 < lam ∧ 0 < cara ∧ 0 < fuera ∧
    ∀ K J : ℕ, 1 ≤ K → Suficiente K J lam cara fuera (σ K) →
      ∃ (C A c d E : ℝ) (N : ℕ), 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧ 0 < d ∧ 0 ≤ E ∧
        ∀ n : ℕ, N ≤ n → 0 < n →
        OrdenMedia (D J n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
        ∀ i ∈ (D J n).s, 0 < (D J n).peso i →
          let r := (D J n).ruta i
          1 ≤ r.T ∧ r.T < n ∧
          (∀ t < r.T, ∀ j ∈ r.s t, ∃ (m : ℕ) (a s : ℝ) (e : ℕ → ℝ),
            0 ≤ a ∧ 1 ≤ s ∧ (n:ℝ)^fuera ≤ s ∧ (2*(m:ℝ))^2 ≤ s ∧
            2*a*(costeMax m J:ℝ)^51 ≤ s ∧ costeIns a J / s^(J+1) ≤ 1/2 ∧
            2*costeIns a J ≤ C ∧ Recorte m J a s e ∧ fila r t j - 1 = ∑ l ∈ range m, e l) ∧
          PrefijosBuenos r (C * costeLlegada K J n lam cara (σ K) d) ∧
          ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (E * (1 + (n:ℝ)^(2/3:ℝ)))

def LeyPaquetesDeFila : Prop := ∀ D, PaquetesDeFila D → Presupuestos D

def LeySumaRed : Prop :=
  ∀ (p : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℝ),
    (∀ i ∈ s, ∃ a, Corte (f i) a p) → ∃ a, Corte (fun n => ∑ i ∈ s, f i n) a p

/-- Los hijos con entradas de inversas se reemplazan por productos de
palabras finitas antes de exigir el árbol del perfil. -/
inductive Rama (P : Perfil) : ℕ → (ℕ → ℝ) → Prop where
  | anterior {p f} (h : Ramas P p f) : Rama P p f
  | suma {p : ℕ} (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (h : ∀ i ∈ s, Rama P p (f i)) :
      Rama P p (fun n => ∑ i ∈ s, f i n)
  | paso {p f} (g : ℕ → ℕ → ℝ) (h : ErrorO (p+1) (fun n => f n - sumaMalla g p n))
      (hijos : ∀ i : ℕ, i ≤ p → Rama P (p-i) (g i)) : Rama P p f
  | producto {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} {s : Finset β}
      {w : ∀ n, ι n → ℝ} {f g : ∀ n, ι n → β → ℝ} {d p N : ℕ} {L A B C : ℝ}
      (h : RedAcotada S s w f g d p N L A B C)
      (hijo : Rama P p (normalizada S d (red s w g))) :
      Rama P p (normalizada S d (red s w f))

def LeyRama : Prop := ∀ {P : Perfil} {p : ℕ} {f : ℕ → ℝ},
    Fisico P → Rama P p f → ∃ a, Corte f a p

def LeyCierre : Prop :=
  ∀ (P : Perfil) (D : OrdenMotor) (P₀ det L γ ℓ : ℕ → ℝ) (a B T : ℕ → ℕ → ℝ),
    Fisico P → PaquetesDeFila D →
    (∀ J : ℕ, 1 ≤ J → ∃ M : ℕ, ∀ n ≥ M, 0 < n →
      (D J n).p = inicial P₀ det B T J n ∧
      ∀ i < J, T (i+1) n = γ (i+1)/(n:ℝ)^(i+1)) →
    (∀ J : ℕ, 1 ≤ J → ErrorO (J+1) (residuoStirling L γ J)) →
    (∀ J : ℕ, 1 ≤ J → ErrorO (J+1)
      (fun n => principal P₀ det L B T n - ℓ n - parcial a J n)) →
    (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Rama P p (junta a B j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q ℓ) c
end
end ReinasOperador
