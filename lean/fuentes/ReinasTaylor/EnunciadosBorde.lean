import ReinasTaylor.EnunciadosTaylor
namespace ReinasTaylor
open ReinasExistencia Finset Set
noncomputable section

/-- Dos sentidos, sin exigir datos fuera de la rama. -/
def LeyDosLados : Prop :=
  ∀ {p : ℕ} {a b M : ℝ} {F : Campos}, Regular p a b M F →
    ∀ (j r : ℕ), j+r=p+1 → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |F j y - poli F j r x y| ≤ M * (|y-x|^(r+1) / (Nat.factorial (r+1):ℝ))

/-- Un grado menos que el desarrollo local. Incluye j = p+1
a través de la cota de la última derivada. -/
def Acotado (p : ℕ) (a b M : ℝ) (F : Campos) : Prop :=
  Regular p a b M F ∧ ∀ j : ℕ, 1 ≤ j → j ≤ p+1 → ∀ x ∈ Icc a b, |F j x| ≤ M

def LeyBorde : Prop :=
  ∀ {p n : ℕ} {a b M : ℝ} {F : Campos}, Acotado p a b M F → 0 < n →
    ∀ j : ℕ, j ≤ p → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |y-x| ≤ 1/(n:ℝ) →
      |F j y - poli F j (p-j) x y| ≤ M / (n:ℝ)^(p-j+1)

def evalExt (F : Campos) (p n : ℕ) (w : ℕ → ℝ) (x y : ℝ) : ℝ :=
  aplica p n w (fun j => poli F j (p-j) x y)

def LeyEvalExt : Prop :=
  ∀ {p n : ℕ} {a b M : ℝ} {F : Campos}, Acotado p a b M F → 0 < n →
    ∀ (w : ℕ → ℝ) (x : ℝ), x ∈ Icc a b → ∀ y ∈ Icc a b, |y-x| ≤ 1/(n:ℝ) →
      |aplica p n w (fun j => F j y) - evalExt F p n w x y| ≤
        carga p w * M / (n:ℝ)^(p+1)

end
end ReinasTaylor
