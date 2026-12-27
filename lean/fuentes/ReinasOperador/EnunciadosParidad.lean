import ReinasOperador.EnunciadosHojas
import ReinasOperador.EnunciadosCruces

namespace ReinasOperador
noncomputable section

/-- Etiquetas discretas admisibles en las coordenadas físicas.
En D se toma −n < k < n y en A se toma 0 < k < 2n. -/
def LineaDiscreta (n : ℕ) (x : Linea) : Prop :=
  if x.1.val < 2 then
    ∃ k : Fin n, x.2 = ((k.val:ℝ) + 1/2) / n
  else
    ∃ k : ℤ, (if x.1.val < 4 then -(n:ℤ) < k ∧ k < n else 0 < k ∧ k < 2*n) ∧
      k % 2 = (x.1.val:ℤ) % 2 ∧ x.2 = (k:ℝ) / n

def desfase (n : ℕ) (j : Fin 6) : ℤ := if j = hojaD n ∨ j = 4 then 0 else 1
def traslado (n : ℕ) (j : Fin 6) : ℤ := if j.val < 4 then n else 0
def numeroOblicuo (n : ℕ) (j : Fin 6) (i : ℕ) : ℤ :=
  2*(i:ℤ) + desfase n j - traslado n j

def LeyPresentes : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (j : Fin 6) (i : Fin n),
    (j,i) ∈ presentes n hn ↔ i.val ≠ 0 ∨ desfase n j = 1

def LeyDesfase : Prop :=
  ∀ (n : ℕ) (j : Fin 6), 2 ≤ j.val →
    0 ≤ desfase n j ∧ desfase n j ≤ 1 ∧
    (desfase n j - traslado n j) % 2 = (j.val:ℤ) % 2

def LeyFormulaNodos : Prop :=
  ∀ {n : ℕ} {hn : 0 < n} (i : Etiqueta n hn),
    nodoFis i = if (hojaFis i).val < 2 then ((indiceFis i:ℝ) + 1/2) / n
      else (numeroOblicuo n (hojaFis i) (indiceFis i):ℝ) / n

def LeyLineasExactas : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), Function.Injective (lineaFis (hn := hn)) ∧
    ∀ x : Linea, (∃ i : Etiqueta n hn, lineaFis i = x) ↔ LineaDiscreta n x

end
end ReinasOperador
