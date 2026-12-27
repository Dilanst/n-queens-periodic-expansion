import ReinasL2
import ReinasOperador

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def medio (i : Fin n) := ((i.val : ℝ) + 1/2) / n

def peso (P : Perfil) (i j : Fin n) :=
  (P.fila (medio i) * P.columna (medio j)) *
  (P.resta (medio i - medio j) * P.suma (medio i + medio j))

def idD (i j : Fin n) : Fin (2*n) := ⟨n + i.val - j.val, by omega⟩
def idA (i j : Fin n) : Fin (2*n) := ⟨i.val + j.val + 1, by omega⟩
def linD (n : ℕ) (k : Fin (2*n)) : Linea :=
  (if ((k.val:ℤ) - n) % 2 = 0 then 2 else 3, (k.val:ℝ)/n - 1)
def linA (n : ℕ) (k : Fin (2*n)) : Linea :=
  (if k.val % 2 = 0 then 4 else 5, (k.val:ℝ)/n)

def caras (i j : Fin n) : Fin 4 → Linea
  | 0 => (0, medio i)
  | 1 => (1, medio j)
  | 2 => linD n (idD i j)
  | 3 => linA n (idA i j)

def cruzados (f : Linea → ℝ) (i j : Fin n) :=
  ∑ a : Fin 4, ∑ b : Fin 4, if a = b then (0:ℝ) else f (caras i j a) * f (caras i j b)

def masaM (hn : 0 < n) (f : Linea → ℝ) :=
  (1/(n:ℝ)) * ∑ i : Etiqueta n hn, f (lineaFis i)^2

def dobleM (hn : 0 < n) (P : Perfil) (f : Linea → ℝ) :=
  (1/(n:ℝ)) * ∑ i : Etiqueta n hn, ((1/(n:ℝ)) *
    ∑ j : Etiqueta n hn, Hfis P (lineaFis j) (lineaFis i) * f (lineaFis j)) * f (lineaFis i)

def Margenes (n : ℕ) (P : Perfil) (ε : ℝ) : Prop :=
  (∀ i : Fin n, |(1/(n:ℝ)) * (∑ j : Fin n, peso P i j) - 1| ≤ ε) ∧
  (∀ j : Fin n, |(1/(n:ℝ)) * (∑ i : Fin n, peso P i j) - 1| ≤ ε) ∧
  (∀ k : Fin (2*n), |(1/(n:ℝ)) * (∑ i : Fin n, ∑ j : Fin n,
    if idD i j = k then peso P i j else 0) - (1 - P.resta ((k.val:ℝ)/n-1))| ≤ ε) ∧
  (∀ k : Fin (2*n), |(1/(n:ℝ)) * (∑ i : Fin n, ∑ j : Fin n,
    if idA i j = k then peso P i j else 0) - (1 - P.suma ((k.val:ℝ)/n))| ≤ ε)

def LeyMargenes : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n → Margenes n P ε

def LeyCuadratura : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {M}, ControlH P M → ∀ {f}, Regular M f →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ hn : 0 < n,
    |masaM hn f - (∫ x, f x * f x ∂tab)| ≤ ε ∧ |masaM hn f + dobleM hn P f - forma P f| ≤ ε

def LeyGeo : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (P : Perfil) (f : Linea → ℝ),
    (∑ i : Etiqueta n hn, ∑ j : Etiqueta n hn,
     (Hfis P (lineaFis j) (lineaFis i) - proy (hojaFis j) (hojaFis i)) * f (lineaFis j) * f (lineaFis i)) =
    ∑ i : Fin n, ∑ j : Fin n, peso P i j * cruzados f i j

end
end ReinasEnergia
