import ReinasRamas.Caminos
import ReinasRamas.Desorden
import ReinasRamas.Graficos
import ReinasRamas.Polinomio

namespace ReinasRamas.Prefijo
open Finset Filter ReinasFibras.Hoja ReinasDiscos.Ancla
open scoped Classical
noncomputable section

variable {C ρ X Y δ U a : ℝ} {r : ℕ}

/-- La constante se puede calcular con cualquier elección de los parámetros
que satisfaga estas desigualdades. La cota es simultánea para las matrices
de la clase y no depende del orden de la matriz. -/
theorem explicita (hC : 0 ≤ C) (hx : 0 < X) (hy : X < Y) (hg : Y*ρ < 1)
    (hδ : 0 < δ) (hρ : ρ ≤ δ) (hu : 1 ≤ U) (hc : (C/δ)^2 ≤ U) (hr : U ≤ (r:ℝ)+1)
    (ha : 1 < a) (hp : a*(X*δ) < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ, Clase D C ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      prefijo D C ρ Y X ≤ Polinomio.precio (r+1) (a*(X*δ)) := by
  have hU := lt_of_lt_of_le zero_lt_one hu
  filter_upwards [Polinomio.uniforme hC hx hy hg ha hU (mul_pos hx hδ) hp (r+1)] with s hs
  intro D hD hf hk
  refine hs D (Color.H ((s:ℝ)/U^3)) hf hk (Color.sucesionH _) ?_
  intro j _ _
  refine Color.gastoColores hD.tam hx.le hδ.le hU ?_
  intro σ τ hσ hτ
  exact Camino.grafoAcotado hD hδ hρ hu hc hr hσ hτ

/-- Basta la separación estricta de los radios. Se elige δ entre
max(0,ρ) y 1/Y y se reserva el factor Y/X para el mayorante. -/
theorem uniforme (hC : 0 ≤ C) (hx : 0 < X) (hy : X < Y) (hg : Y*ρ < 1) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ, Clase D C ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      prefijo D C ρ Y X ≤ T := by
  have hY := hx.trans hy
  have h₀ : max 0 ρ < 1/Y :=
    max_lt (one_div_pos.mpr hY) ((lt_div_iff₀ hY).mpr (by rw [mul_comm]; exact hg))
  obtain ⟨δ,h₁,h₂⟩ := exists_between h₀
  have hδ : 0 < δ := (le_max_left _ _).trans_lt h₁
  have hρ : ρ ≤ δ := (le_max_right _ _).trans h₁.le
  let U := max 1 ((C/δ)^2)
  obtain ⟨r,hr⟩ := exists_nat_gt U
  have hc : U ≤ (r:ℝ)+1 := by linarith
  have ha := (one_lt_div hx).mpr hy
  have hp : (Y/X)*(X*δ) < 1 := by
    rw [← mul_assoc,div_mul_cancel₀ _ hx.ne',mul_comm]
    exact (lt_div_iff₀ hY).mp h₂
  refine ⟨_,?_,explicita hC hx hy hg hδ hρ (le_max_left _ _) (le_max_right _ _) hc ha hp⟩
  exact sq_nonneg _

end
end ReinasRamas.Prefijo
