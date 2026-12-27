import ReinasNewton

namespace ReinasMomentos
open ReinasAnaliticas ReinasExistencia ReinasEstabilidad Filter
noncomputable section

/-- Coordenadas en las tres direcciones de la fórmula. -/
def mediaSeis (e : ℕ → ℝ) : ℝ := (e 0 + e 1 + e 2 + e 3 + e 4 + e 5) / 6
def alternaSeis (e : ℕ → ℝ) : ℝ := (e 0 - e 1 + e 2 - e 3 + e 4 - e 5) / 6
def terciosSeis (e : ℕ → ℝ) : ℝ := (2*e 0 - e 1 - e 2 + 2*e 3 - e 4 - e 5) / 4

/-- Condiciones directamente sobre la tabla periódica entregada por el catálogo. -/
def CompatibleSeis (e : ℕ → ℝ) : Prop :=
  Periodo e 6 ∧ e 1 = e 5 ∧ e 2 = e 4 ∧ e 0 - e 2 = e 3 - e 1

def LeyLecturaSeis : Prop :=
  (∀ K B b, CompatibleSeis (c3 K B b) ∧
    mediaSeis (c3 K B b) = K ∧ alternaSeis (c3 K B b) = B ∧ terciosSeis (c3 K B b) = b) ∧
  (∀ e, CompatibleSeis e →
    e = c3 (mediaSeis e) (alternaSeis e) (terciosSeis e) ∧ terciosSeis e = e 0 - e 2)

/-- La no anulación del tercio basta, sin separación numérica de las clases. -/
def LeyPeriodoExacto : Prop :=
  ∀ K B b, b ≠ 0 →
    (∀ q, Periodo (c3 K B b) q ↔ 3 ∣ q ∧ (B = 0 ∨ 2 ∣ q)) ∧
    (B = 0 → Minimo (c3 K B b) 3) ∧ (B ≠ 0 → Minimo (c3 K B b) 6)

def residualTres (R : ℕ → ℝ) (x y : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^3 * (R n - (x / n + y / (n:ℝ)^2))

/-- El límite por clase se obtiene con un único par (C,N) para las seis clases. -/
def ClasesDelResto (R : ℕ → ℝ) (x y K B b : ℝ) : Prop :=
  (∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
    |residualTres R x y n - c3 K B b (n % 6)| ≤ C / (n:ℝ)) ∧
  ∀ r : ℕ, Tendsto (fun m : ℕ => residualTres R x y (6*m + r))
    atTop (nhds (c3 K B b r))

def LeyRecobraTres : Prop :=
  ∀ (R : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (x y K B b : ℝ),
  Desarrollo R a → (∀ n, a 1 n = x) → (∀ n, a 2 n = y) →
  a 3 = c3 K B b → ClasesDelResto R x y K B b

/-- Ensamblaje desde las hipótesis separadas del artículo. No se presupone
la fórmula del coeficiente de orden tres ni el signo de la alternancia. -/
def LeyPuenteTercero : Prop :=
  ∀ {R u} {a : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {x y d₂ τ₄ JR JD : ℝ},
    TrianguloZ R u → Plano (u 1) x → Plano (u 2) y → Plano (u 3) τ₄ →
    Corte (u 1) a 2 → (∀ n, a 2 n = d₂ + e n) →
    CompatibleSeis e → 0 < JR → 0 < JD → e 0 - e 2 = (8*JR + 4*JD)/3 →
    let K := d₂ + τ₄ + mediaSeis e
    let B := alternaSeis e
    let b := (8*JR + 4*JD)/3
    0 < b ∧
    (∀ c, SerieZ R c → (fun n : ℕ => c 3 n) = c3 K B b) ∧
    ClasesDelResto R x y K B b ∧
    (B = 0 → Minimo (c3 K B b) 3) ∧ (B ≠ 0 → Minimo (c3 K B b) 6)

end
end ReinasMomentos
