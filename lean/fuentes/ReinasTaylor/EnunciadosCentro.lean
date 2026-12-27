import ReinasTaylor.EnunciadosRed
namespace ReinasTaylor
open ReinasExistencia Set Finset
noncomputable section

/-- Se puede mover el origen del polinomio aunque y sea un punto virtual
exterior. No se evalúa la función en y. -/
def LeyCentro : Prop :=
  ∀ {p j r : ℕ} {a b M : ℝ} {F : Campos}, Regular p a b M F → j+r ≤ p →
    ∀ y : ℝ, Deriva a b (fun x => poli F j r x y)
      (fun x => F (j+r+1) x * mon r x y)

def LeyMueve : Prop :=
  ∀ {p n : ℕ} {a b M : ℝ} {F : Campos}, Acotado p a b M F → 0 < n →
    ∀ (w : ℕ → ℝ) (x z y : ℝ), a ≤ x → x ≤ z → z ≤ b →
    z-x ≤ 1/(n:ℝ) → z ≤ y → y-x ≤ 1/(n:ℝ) →
    |evalExt F p n w z y - evalExt F p n w x y| ≤
      carga p w * M / (n:ℝ)^(p+1)

def LeySalto : Prop :=
  ∀ {p n : ℕ} {w : ℕ → ℝ}, PesosEuler p w → 1 ≤ p → 0 < n →
    ∀ (F : Campos) (x : ℝ),
      evalExt F p n w x (x+1/(n:ℝ)) = aplica p n w (fun j => F j x) + F 1 x / n

def LeyRecinto : Prop :=
  ∀ {p n m : ℕ} {a b M : ℝ} {F : Campos} {w : ℕ → ℝ},
    Acotado p a b M F → PesosEuler p w → 1 ≤ p → 0 < n → a ≤ b →
    ∀ t : ℝ, a ≤ t → t-a ≤ 1/(n:ℝ) → b ≤ t+(m:ℝ)/n → t+(m:ℝ)/n-b ≤ 1/(n:ℝ) →
    |(∑ i ∈ range m, F 1 (t+(i:ℝ)/n)) / (n:ℝ) -
      (evalExt F p n w b (t+(m:ℝ)/n) - evalExt F p n w a t)| ≤
      (b-a+2)*carga p w*M / (n:ℝ)^(p+1)

end
end ReinasTaylor
