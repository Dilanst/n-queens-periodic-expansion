import ReinasEnergia.Base
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

variable {n : ℕ}

def vf (f : Linea → ℝ) (i : Fin n) := f (0, medio i)
def vc (f : Linea → ℝ) (i : Fin n) := f (1, medio i)
def vd (n : ℕ) (f : Linea → ℝ) (k : Fin (2*n)) :=
  if k.val ≠ 0 then f (linD n k) else 0
def va (n : ℕ) (f : Linea → ℝ) (k : Fin (2*n)) :=
  if k.val ≠ 0 then f (linA n k) else 0

def hD (n : ℕ) (P : Perfil) (k : Fin (2*n)) := P.resta ((k.val:ℝ)/n-1)
def hA (n : ℕ) (P : Perfil) (k : Fin (2*n)) := P.suma ((k.val:ℝ)/n)

def axialM (n : ℕ) (f : Linea → ℝ) :=
  (mediaLinea (1/(n:ℝ)) (vf (n:=n) f) - mediaLinea (1/(n:ℝ)) (vc (n:=n) f))^2/2

def energiaM (n : ℕ) (P : Perfil) (f : Linea → ℝ) :=
  mediaCelda (1/(n:ℝ)) (fun i j : Fin n =>
    peso P i j * (vf f i + vc f j + vd n f (idD i j) + va n f (idA i j))^2) +
  (mediaLinea (1/(n:ℝ)) (fun k => hD n P k * vd n f k ^2) +
   mediaLinea (1/(n:ℝ)) (fun k => hA n P k * va n f k ^2)) + axialM n f

def LeyMinimos : Prop :=
  ∀ {P : Perfil}, Fisico P → ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
  ∀ n : ℕ, 0 < n → (∀ i j : Fin n, α ≤ peso P i j) ∧
    (∀ k, β ≤ hD n P k) ∧ ∀ k, β ≤ hA n P k

def LeyMasaM : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : Linea → ℝ), masaM hn f =
    mediaLinea (1/(n:ℝ)) (fun i : Fin n => vf f i ^2) +
    mediaLinea (1/(n:ℝ)) (fun j : Fin n => vc f j ^2) +
    (mediaLinea (1/(n:ℝ)) (fun k => vd n f k ^2) +
     mediaLinea (1/(n:ℝ)) (fun k => va n f k ^2))

def LeyDiagonal : Prop :=
  LeyGeo → ∀ {n : ℕ} (hn : 0 < n) (P : Perfil) (f : Linea → ℝ)
    {ε : ℝ}, 0 ≤ ε → Margenes n P ε →
    |energiaM n P f - (masaM hn f + dobleM hn P f)| ≤ ε * masaM hn f

def LeyPruebaFisica : Prop :=
  ∀ {P : Perfil}, Fisico P → ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    ∀ {M}, ControlH P M → EnsayoFinito P M α β

def LeyDatosFisicos : Prop :=
  ∀ {P : Perfil} (hp : Fisico P), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    DatosL2 P (columnas P) (operador hp) Representa δ

end
end ReinasEnergia
