import ReinasEstabilidad.RedNewton
import ReinasOperador.Enlace

namespace ReinasEstabilidad
open ReinasOperador ReinasExistencia Finset
noncomputable section

/-- Un factor puede venir de una cota directa, como en las casillas de Newton,
o de la representación de una entrada de la inversa por una lista finita. -/
def FactorMixto (n q : ℕ) (D B C u v : ℝ) : Prop :=
  (|u| ≤ D ∧ |v| ≤ D ∧ |u-v| ≤ C/(n:ℝ)^(q+1)) ∨ Nonempty (Enlace n q B C u v)

/-- El tipo de factor puede variar con el tamaño, la configuración y el
índice del producto. El corte conserva la misma familia de coeficientes. -/
def LeyRedMixta : Prop :=
  ∀ (F : ReinasTaylor.Perfil) {ι : ℕ → Type} {β : Type}
    {S : ∀ n, Finset (ι n)} {s : Finset β} {w : ∀ n, ι n → ℝ}
    {f g : ∀ n, ι n → β → ℝ} {d q N : ℕ} {L A D B C : ℝ},
    0 ≤ L → 0 ≤ A → 0 ≤ B → 0 ≤ C →
    (∀ n ≥ N, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n ≥ N, 0 < n → ∀ i ∈ S n, |w n i| ≤ A ∧
      ∀ k ∈ s, FactorMixto n q D B C (f n i k) (g n i k)) →
    let U := normalizada S d (red s w f)
    let V := normalizada S d (red s w g)
    RedAcotada S s w f g d q N L A (max D (techo q B C)) C ∧
    ErrorO (q+1) (fun n => U n - V n) ∧
    (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q

end
end ReinasEstabilidad
