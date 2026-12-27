import ReinasEstabilidad.TrayectoMeta
import ReinasOperador.EnunciadosCierre

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section

/-- Cada factor lee una casilla. Las lecturas pueden coincidir entre sí.
Para dar índices en todos los tamaños se puede tomar ι 0 vacío. -/
def leeCasillas {ι : ℕ → Type} {β : Type}
    (e : ∀ n, ι n → β → Fin n × Fin n) (v : ∀ n, Fin n → Fin n → ℝ)
    (n : ℕ) (i : ι n) (b : β) := v n (e n i b).1 (e n i b).2

/-- Tras k pasos, sustituir simultáneamente todos los factores de la red
conserva las ramas y los cortes hasta el orden k+1. La cota del error
precede a cualquier hipótesis sobre la existencia de una expansión. -/
def LeyRedNewton : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∀ (k : ℕ) {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} (s : Finset β)
    {w : ∀ n, ι n → ℝ} (e : ∀ n, ι n → β → Fin n × Fin n)
    {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ}
    {d M : ℕ} {L A : ℝ}, 0 ≤ L → 0 ≤ A →
    (∀ n ≥ M, 0 < n → Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    (∀ n ≥ M, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n ≥ M, 0 < n → ∀ i ∈ S n, |w n i| ≤ A) →
    let f := leeCasillas e (fun n => p (X n))
    let g := leeCasillas e (fun n => aprox (Y n) k)
    let U := normalizada S d (red s w f)
    let V := normalizada S d (red s w g)
    (∃ (N : ℕ) (B C : ℝ), RedAcotada S s w f g d (k+1) N L A B C) ∧
    ErrorO (k+2) (fun n => U n - V n) ∧
    ∀ q : ℕ, q ≤ k+1 → (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q

end
end ReinasEstabilidad
