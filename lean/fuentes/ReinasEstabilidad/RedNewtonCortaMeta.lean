import ReinasEstabilidad.RedNewtonMeta
import ReinasEstabilidad.PulsoMeta

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section

/-- El umbral N se fija antes de elegir la profundidad k y la red.
El mismo mayorante de entrada E sirve para todas las redes y órdenes
hasta 2^k, incluidos los productos vacíos. -/
def LeyRedNewtonCorta : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∃ N : ℕ, 128 ≤ N ∧ ∀ k : ℕ, ∃ E : ℝ, 0 < E ∧
  ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} (s : Finset β)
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
    ∀ q : ℕ, q ≤ 2^k →
      RedAcotada S s w f g d q (max M N) L A (max 1 (alto+E)) E ∧
      ErrorO (q+1) (fun n => U n - V n) ∧
      (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q

end
end ReinasEstabilidad
