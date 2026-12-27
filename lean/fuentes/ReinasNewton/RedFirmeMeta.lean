import ReinasNewton.FirmeTasa
import ReinasNewton.Producto
import Mathlib.Data.Nat.Log

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section

/-- El umbral N se elige antes de fijar la profundidad o el producto. -/
def LeyRedFirme : Prop :=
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
    ∀ q : ℕ, q < 2^(k+1) →
      RedAcotada S s w f g d q (max M N) L A (max 1 (alto+E)) E ∧
      ErrorO (q+1) (fun n => U n - V n) ∧
      (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q

/-- Los momentos de la trayectoria finita dan directamente el desarrollo
de la tabla exacta. Para el resto no se requieren cortes de los momentos. -/
def LeyMomentosFirmes : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∀ {ι : ℕ → Type} {β : Type} {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ}
    {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ},
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) → DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n) (k q : ℕ), q < 2^(k+1) →
    let U := normalizada S d (red s w (leeCasillas e (fun n => p (X n))))
    let V := momentoProducto S d s w e Y (fun _ => k)
    ErrorO (q+1) (fun n => U n - sumaMalla (enPares V) q n) ∧
    ((∀ j, 2*j ≤ q → Rama F (q-2*j) (V j)) → Rama F q U) ∧
    ∀ a : ℕ → ℕ → ℕ → ℝ, (∀ j, 2*j ≤ q → Corte (V j) (a j) (q-2*j)) →
      Corte U (pliegue (enPares a)) q

/-- En orden q bastan log₂(q) pasos redondeados hacia abajo, con cero
pasos en orden cero. Las familias a q pueden depender del orden solicitado.
Los coeficientes plegados de la tabla exacta son compatibles entre órdenes. -/
def LeyCortesFirmes : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∀ {ι : ℕ → Type} {β : Type} {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ}
    {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ},
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) → DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
      (a : ℕ → ℕ → ℕ → ℕ → ℝ),
    (∀ q j : ℕ, 2*j ≤ q → Corte
      (momentoProducto S d s w e Y (fun _ => Nat.log 2 q) j) (a q j) (q-2*j)) →
    let U := normalizada S d (red s w (leeCasillas e (fun n => p (X n))))
    let b := fun q => pliegue (enPares (a q))
    ∀ q : ℕ, Corte U (fun i => b i i) q ∧ ∀ i ≤ q, b i i = b q i

end
end ReinasNewton
