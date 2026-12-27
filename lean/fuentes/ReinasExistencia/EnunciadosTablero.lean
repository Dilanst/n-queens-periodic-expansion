import ReinasExistencia.Base
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Soluciones completas y terminaciones

La fila `r` lleva una reina en la columna `x r`. La permutación asegura
la condición de filas y columnas. La desigualdad de distancias excluye
los ataques en las dos direcciones diagonales.
-/
namespace ReinasExistencia
noncomputable section

/-- Adenda 03b. Falta el módulo compilado de Nat.dist en la biblioteca local.
Se escribe directamente su fórmula con resta truncada. -/
def distancia (a b : ℕ) : ℕ := a - b + (b - a)

def Legal {n : ℕ} (x : Equiv.Perm (Fin n)) : Prop :=
  ∀ r t : Fin n, r ≠ t → distancia r.val t.val ≠ distancia (x r).val (x t).val

open scoped Classical in
def soluciones (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter Legal

def Q (n : ℕ) : ℝ := (soluciones n).card

open scoped Classical in
def terminaciones {n : ℕ} {ι : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι) :=
  (soluciones n).filter fun x => π x = i

def masa {n : ℕ} {ι : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι) : ℝ :=
  (terminaciones π i).card

/-- Basta cubrir las historias de soluciones. Puede haber etiquetas sin terminaciones. -/
def Particion : Prop :=
  ∀ {n : ℕ} {ι : Type} (s : Finset ι) (π : Equiv.Perm (Fin n) → ι),
    (∀ x, Legal x → π x ∈ s) → Q n = ∑ i ∈ s, masa π i

def MasaNoNeg : Prop :=
  ∀ {n : ℕ} {ι : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι), 0 ≤ masa π i

def MasaCeroIff : Prop :=
  ∀ {n : ℕ} {ι : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι),
    masa π i = 0 ↔ ∀ x, Legal x → π x ≠ i

/-- La pertenencia a la familia de hijos identifica al padre entre las soluciones. -/
def MasaHijos : Prop :=
  ∀ {n : ℕ} {ι κ : Type} (π : Equiv.Perm (Fin n) → ι) (i : ι)
    (σ : Equiv.Perm (Fin n) → κ) (t : Finset κ),
    (∀ x, Legal x → (σ x ∈ t ↔ π x = i)) →
    masa π i = ∑ j ∈ t, masa σ j

/-- Se leen, en orden, las primeras k filas del tablero. -/
def prefijo {n k : ℕ} (hk : k ≤ n) (x : Equiv.Perm (Fin n)) : Fin k → Fin n :=
  fun r => x (Fin.castLE hk r)

def ParticionPrefijos : Prop :=
  ∀ {n k : ℕ} (hk : k ≤ n), Q n = ∑ h : Fin k → Fin n, masa (prefijo hk) h

/-- Cada columna es candidata. Una extensión imposible aporta cero. -/
def DivisionFila : Prop :=
  ∀ {n k : ℕ} (hk : k < n) (h : Fin k → Fin n),
    masa (prefijo hk.le) h =
      ∑ c : Fin n, masa (prefijo (Nat.succ_le_of_lt hk)) (Fin.snoc h c)

end
end ReinasExistencia
