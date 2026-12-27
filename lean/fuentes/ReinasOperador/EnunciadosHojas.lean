import ReinasOperador.EnunciadosCeldas
import Mathlib.Data.Fintype.Prod

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia
noncomputable section

/-- Fila, columna, diferencia par e impar, suma par e impar. -/
def origenHoja (j : Fin 6) : ℝ := if j = 2 ∨ j = 3 then -1 else 0
def anchoHoja (j : Fin 6) : ℝ := if j.val < 2 then 1 else 2
def bordeCelda (n : ℕ) (j : Fin 6) (k : ℕ) : ℝ :=
  origenHoja j + (k:ℝ) * (anchoHoja j / n)

/-- La hoja de la diferencia que contiene la etiqueta −n tiene la paridad
de n. La etiqueta ausente de la suma es el cero y cae en la hoja par. -/
def hojaD (n : ℕ) : Fin 6 := if n % 2 = 0 then 2 else 3
def huecoD (n : ℕ) (hn : 0 < n) : Fin 6 × Fin n := (hojaD n, ⟨0,hn⟩)
def huecoA (n : ℕ) (hn : 0 < n) : Fin 6 × Fin n := (4, ⟨0,hn⟩)
def ausentes (n : ℕ) (hn : 0 < n) : Finset (Fin 6 × Fin n) :=
  {huecoD n hn, huecoA n hn}
def presentes (n : ℕ) (hn : 0 < n) : Finset (Fin 6 × Fin n) :=
  (ausentes n hn)ᶜ

abbrev Etiqueta (n : ℕ) (hn : 0 < n) := ↥(presentes n hn)

variable {n : ℕ} {hn : 0 < n}

def hojaFis (i : Etiqueta n hn) : Fin 6 := i.val.1
def indiceFis (i : Etiqueta n hn) : ℕ := i.val.2.val
def izFis (i : Etiqueta n hn) : ℝ := bordeCelda n (hojaFis i) (indiceFis i)
def deFis (i : Etiqueta n hn) : ℝ := bordeCelda n (hojaFis i) (indiceFis i+1)

/-- En las dos hojas con omisión se muestrea el extremo izquierdo.
En las otras cuatro se muestrea el centro. -/
def nodoFis (i : Etiqueta n hn) : ℝ :=
  if hojaFis i = hojaD n ∨ hojaFis i = 4 then izFis i else (izFis i + deFis i)/2
def lineaFis (i : Etiqueta n hn) : Fin 6 × ℝ := (hojaFis i, nodoFis i)

def LeyParticionHojas : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ j : Fin 6,
    bordeCelda n j 0 = origenHoja j ∧
    bordeCelda n j n = origenHoja j + anchoHoja j ∧
    (∀ k : ℕ, bordeCelda n j (k+1) - bordeCelda n j k = anchoHoja j / n) ∧
    (∀ i k : ℕ, i < k → bordeCelda n j (i+1) ≤ bordeCelda n j k) ∧
    ∀ x ∈ Icc (origenHoja j) (origenHoja j + anchoHoja j), ∃ k : Fin n,
      x ∈ Icc (bordeCelda n j k.val) (bordeCelda n j (k.val+1))

def LeyCardFisico : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), (ausentes n hn).card = 2 ∧ Fintype.card (Etiqueta n hn) = 6*n-2

def LeyTamFisico : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), (Fintype.card (Etiqueta n hn):ℝ) * (1/(n:ℝ)) ≤ 6

def LeyGeometriaFisica : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    Geometria (hojaFis (hn := hn)) izFis deFis nodoFis (1/(n:ℝ))

/-- Hipótesis de integración sobre la partición completa. Se incluye la
media de cada una de las dos celdas que carecen de etiqueta de muestra. -/
def IntegracionHojas (n : ℕ) (F : Fin 6 → ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ u : Fin 6 × Fin n → ℝ, q = (1/(n:ℝ)) * ∑ i, u i ∧
    ∀ i, Media (F i.1) (bordeCelda n i.1 i.2.val) (bordeCelda n i.1 (i.2.val+1)) (u i)

def LeyMediasFisicas : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) {F : Fin 6 → ℝ → ℝ} {q B : ℝ},
    (∀ j x, |F j x| ≤ B) → IntegracionHojas n F q →
    Medias (hojaFis (hn := hn)) izFis deFis F q (1/(n:ℝ)) B

def LeyCeldasFisicas : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) {F : Fin 6 → ℝ → ℝ} {q B L : ℝ} {c : Fin 6 → Finset ℝ},
    (∀ j, (c j).card ≤ 4) → PorTramos c F L → (∀ j x, |F j x| ≤ B) →
    0 ≤ L → IntegracionHojas n F q →
    CeldasInv (fun i : Etiqueta n hn => F (hojaFis i) (nodoFis i)) q (1/(n:ℝ)) L B 50

end
end ReinasOperador
