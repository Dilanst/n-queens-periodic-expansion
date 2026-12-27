import ReinasEstabilidad

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section

variable {ι : ℕ → Type} {β : Type}

/-- El número de pasos puede depender del tamaño del tablero. -/
def incrementoRed (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (n : ℕ) (i : ι n) :=
  ∑ b ∈ s, (Y n (K n) (.inl (e n i b)) - Y n 0 (.inl (e n i b)))

def productoRed (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (n : ℕ) (i : ι n) :=
  ∏ b ∈ s, leeCasillas e (fun n => aprox (Y n) (K n)) n i b

def taylorExp (r : ℕ) (x : ℝ) := ∑ j ∈ range (r+1), x^j / (j.factorial:ℝ)

def productoTaylor (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (r n : ℕ) (i : ι n) :=
  productoRed s e Y 0 n i * taylorExp r (incrementoRed s e Y K n i)

/-- Momento de grado j del incremento total reescalado, con el peso inicial
de cada configuración y el denominador factorial de Taylor. -/
def momentoProducto (S : ∀ n, Finset (ι n)) (d : ℕ) (s : Finset β)
    (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (j : ℕ) :=
  normalizada S d (fun n i => w n i * (productoRed s e Y 0 n i *
    (((n:ℝ)^2 * incrementoRed s e Y K n i)^j / (j.factorial:ℝ))))

def enPares {α : Type} [Zero α] (V : ℕ → α) (i : ℕ) : α :=
  if i % 2 = 0 then V (i/2) else 0

def DatosProducto (F : ReinasTaylor.Perfil) (Y : ∀ n, ℕ → Indice n → ℝ)
    (S : ∀ n, Finset (ι n)) (d : ℕ) (w : ∀ n, ι n → ℝ) : Prop :=
  ∃ (M : ℕ) (L A : ℝ), 0 ≤ L ∧ 0 ≤ A ∧
    ∀ n ≥ M, 0 < n → Trayecto F n (Y n) ∧ ((S n).card:ℝ) ≤ L*(n:ℝ)^d ∧
      ∀ i ∈ S n, |w n i| ≤ A

/-- El resto es uniforme en la configuración y en la profundidad de Newton.
El umbral de tamaño sirve simultáneamente para todos los grados de Taylor. -/
def LeyProductoLocal : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∀ {β : Type} (s : Finset β), ∃ (N : ℕ) (D B : ℝ), 0 ≤ D ∧ 0 ≤ B ∧
    ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : ℕ → Type} (e : ∀ n, ι n → β → Fin n × Fin n)
      (Y : ∀ n, ℕ → Indice n → ℝ) (K : ℕ → ℕ) (n : ℕ), N ≤ n → 0 < n →
      Trayecto F n (Y n) → ∀ i : ι n,
      |incrementoRed s e Y K n i| ≤ D/(n:ℝ)^2 ∧
      |productoRed s e Y K n i| ≤ B ∧
      |productoRed s e Y K n i - productoTaylor s e Y K r n i| ≤ C/(n:ℝ)^(2*(r+1))

def LeyProducto : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∀ {ι : ℕ → Type} {β : Type} {Y : ∀ n, ℕ → Indice n → ℝ}
    {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ}, DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n) (K : ℕ → ℕ) (r : ℕ),
    let U := normalizada S d (red s w (leeCasillas e (fun n => aprox (Y n) (K n))))
    let V := normalizada S d (fun n i => w n i * productoTaylor s e Y K r n i)
    ErrorO (2*(r+1)) (fun n => U n - V n) ∧
    ∀ q : ℕ, q ≤ 2*r+1 → (Rama F q V ↔ Rama F q U) ∧ ∀ a, Corte V a q ↔ Corte U a q

/-- En orden q sólo intervienen los momentos con 2*j ≤ q. El coeficiente
de orden h se obtiene sumando las contribuciones de índice h-2*j. -/
def LeyMomentosProducto : Prop :=
  ∀ {F : ReinasTaylor.Perfil}, Fisico F → Normal F →
  ∀ {ι : ℕ → Type} {β : Type} {Y : ∀ n, ℕ → Indice n → ℝ}
    {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ}, DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n) (K : ℕ → ℕ) (q : ℕ),
    let U := normalizada S d (red s w (leeCasillas e (fun n => aprox (Y n) (K n))))
    let V := momentoProducto S d s w e Y K
    ErrorO (q+1) (fun n => U n - sumaMalla (enPares V) q n) ∧
    ((∀ j, 2*j ≤ q → Rama F (q-2*j) (V j)) → Rama F q U) ∧
    ∀ a : ℕ → ℕ → ℕ → ℝ, (∀ j, 2*j ≤ q → Corte (V j) (a j) (q-2*j)) →
      Corte U (pliegue (enPares a)) q

end
end ReinasNewton
