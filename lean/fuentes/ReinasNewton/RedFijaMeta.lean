import ReinasNewton.SerieMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section

def pesoFijo {n : ℕ} (Y : ℕ → Indice n → ℝ) (r : ℕ) (i j : Fin n) :=
  Real.exp (Y 0 (.inl (i,j)) + ramaFija Y r (.inl (i,j)))

/-- Un único umbral y una cota por entrada sirven para todas las redes
y todos los órdenes hasta m. La normalización y los pesos no cambian. -/
def TransfiereProductos (F : ReinasTaylor.Perfil) (m : ℕ)
    (v : ∀ n, (ℕ → Indice n → ℝ) → Fin n → Fin n → ℝ) : Prop :=
  ∃ (N : ℕ) (E : ℝ), 128 ≤ N ∧ 0 < E ∧
  ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} (s : Finset β)
    {w : ∀ n, ι n → ℝ} (e : ∀ n, ι n → β → Fin n × Fin n)
    {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ}
    {d M : ℕ} {L A : ℝ}, 0 ≤ L → 0 ≤ A →
    (∀ n ≥ M, 0 < n → Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    (∀ n ≥ M, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n ≥ M, 0 < n → ∀ i ∈ S n, |w n i| ≤ A) →
    let f := leeCasillas e (fun n => p (X n))
    let g := leeCasillas e (fun n => v n (Y n))
    let U := normalizada S d (red s w f)
    let V := normalizada S d (red s w g)
    ∀ q : ℕ, q ≤ m →
      RedAcotada S s w f g d q (max M N) L A (max 1 (alto+E)) E ∧
      ErrorO (q+1) (fun n => U n - V n) ∧
      (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q

def LeyRedFija : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F → ∀ r : ℕ,
    TransfiereProductos F (2*r+1) (fun _ Y => pesoFijo Y r)

def LeyRedPrimerPaso : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
    TransfiereProductos F 3 (fun _ Y => aprox Y 1)

end
end ReinasNewton
