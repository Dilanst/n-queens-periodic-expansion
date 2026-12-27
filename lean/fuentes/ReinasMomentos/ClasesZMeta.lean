import ReinasMomentos.Clases

namespace ReinasMomentos
open ReinasAnaliticas ReinasExistencia ReinasEstabilidad Filter
noncomputable section

def c3Z (K B b : ℝ) (z : ℤ) : ℝ :=
  K + B * (if z%2 = 0 then 1 else -1) + b * ((if z%3 = 0 then 1 else 0) - 1/3)

def LeyClasesEnteras : Prop :=
  ∀ {R c} {K B b : ℝ}, SerieZ R c → b ≠ 0 →
    (fun n : ℕ => c 3 n) = c3 K B b →
    c 3 = c3Z K B b ∧ ∀ q, PeriodoZ (c 3) q ↔ 3 ∣ q ∧ (B = 0 ∨ 2 ∣ q)

/-- Recuperación de cualquier orden fijo en una clase entera, positiva o negativa,
para cualquier período positivo válido de ese orden. -/
def LeyRecuperacionEntera : Prop :=
  ∀ {R c}, SerieZ R c → ∀ k : ℕ, 1 ≤ k →
    ∀ p : ℕ, 0 < p → PeriodoZ (c k) p →
    ∀ z : ℤ,
    Tendsto (fun m : ℕ =>
      let n := (z % p).toNat + m*p
      (n:ℝ)^k * (R n - parcial (fun j i => c j i) (k-1) n))
      atTop (nhds (c k z))

end
end ReinasMomentos
