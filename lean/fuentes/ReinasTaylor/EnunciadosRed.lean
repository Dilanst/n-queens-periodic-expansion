import ReinasTaylor.EnunciadosBorde

namespace ReinasTaylor
open ReinasExistencia Finset Set
noncomputable section

/-- Coeficiente del extremo en grado s, con desplazamiento firmado z/n. -/
def extremo (F : Campos) (w : ℕ → ℝ) (x z : ℝ) (s : ℕ) : ℝ :=
  (∑ j ∈ range (s+1), w j * z^(s-j) / (Nat.factorial (s-j):ℝ)) * F s x

def LeyReagrupar : Prop :=
  ∀ (p n : ℕ) (F : Campos) (w : ℕ → ℝ) (x z : ℝ), 0 < n →
    evalExt F p n w x (x+z/(n:ℝ)) =
      ∑ s ∈ range (p+1), extremo F w x z s / (n:ℝ)^s

def agrega (w : ℕ → ℝ) (j : ℕ) : ℝ := w j + if j = 1 then 1 else 0

def LeyUltimo : Prop :=
  ∀ (p n : ℕ) (w Z : ℕ → ℝ), 1 ≤ p →
    aplica p n (agrega w) Z = aplica p n w Z + Z 1 / n

def LeyCierreExtremos : Prop :=
  ∀ {p n m : ℕ} {a b M : ℝ} {F : Campos} {w : ℕ → ℝ},
    Acotado p a b M F → PesosEuler p w → 1 ≤ p → 0 < n →
    ∀ t : ℝ, a ≤ t → t+(m:ℝ)/n ≤ b → |t-a| ≤ 1/(n:ℝ) → |t+(m:ℝ)/n-b| ≤ 1/(n:ℝ) →
    |(∑ i ∈ range (m+1), F 1 (t+(i:ℝ)/n)) / (n:ℝ) -
      (evalExt F p n (agrega w) b (t+(m:ℝ)/n) - evalExt F p n w a t)| ≤
      (((m:ℝ)/n + 1)*carga p w + carga p (agrega w))*M / (n:ℝ)^(p+1)

end
end ReinasTaylor
