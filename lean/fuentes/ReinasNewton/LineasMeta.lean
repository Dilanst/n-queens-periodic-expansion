import ReinasEstabilidad

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
variable {n : ℕ}

/-- Peso de una casilla tras linealizar la exponencial en el incremento u. -/
def lineal (y : Tabla n) (u : Indice n → ℝ) (i j : Fin n) :=
  p y i j * (1 + u (.inl (i,j)))

def fibraLineal (y : Tabla n) (u : Indice n → ℝ)
    (F : Fin n → Fin n → Fin (2*n)) (k : Fin (2*n)) :=
  ∑ i, ∑ j, if F i j = k then lineal y u i j else 0

def vacanteD (y : Tabla n) (u : Indice n → ℝ) (k : Fin (2*n)) :=
  Real.exp (y.d k) * (1 + u (.inr (.inl k)))

def vacanteA (y : Tabla n) (u : Indice n → ℝ) (k : Fin (2*n)) :=
  Real.exp (y.a k) * (1 + u (.inr (.inr k)))

/-- Las dos familias oblicuas conservan las 2n etiquetas, aun las vacías. -/
structure Lineas (y : Tabla n) (u : Indice n → ℝ) : Prop where
  r : ∀ i, ∑ j, lineal y u i j = (n:ℝ)
  c : ∀ j, ∑ i, lineal y u i j = (n:ℝ)
  d : ∀ k, fibraLineal y u idD k + (n:ℝ)*vacanteD y u k = (n:ℝ)
  a : ∀ k, fibraLineal y u idA k + (n:ℝ)*vacanteA y u k = (n:ℝ)

def LeyPasoLineas : Prop :=
  ∀ {n : ℕ} (y : Tabla n) (s : Indice n → ℝ),
    PasoNewton (espacioNewton n) (masas n) (blancoNewton n) (levanta y) s ↔
      s ∈ espacioNewton n ∧ Lineas y (s - levanta y)

def LeyIncremento : Prop :=
  ∀ {n : ℕ} (y : Tabla n) (u : Indice n → ℝ),
    PasoNewton (espacioNewton n) (masas n) (blancoNewton n) (levanta y) (levanta y + u) ↔
      u ∈ espacioNewton n ∧ Lineas y u

/-- Cualquier representante del punto actual da las mismas ecuaciones. -/
def LeyLineas : Prop :=
  ∀ {n : ℕ} {F : Perfil} {Y : ℕ → Indice n → ℝ}, Trayecto F n Y → ∀ k : ℕ,
    (∃ y : Tabla n, levanta y = Y k) ∧ (Y (k+1) - Y k) ∈ espacioNewton n ∧
    ∀ y : Tabla n, levanta y = Y k → Lineas y (Y (k+1) - Y k)

def LeyPrimerPaso : Prop :=
  ∀ {n : ℕ} {F : Perfil} {Y : ℕ → Indice n → ℝ}, Trayecto F n Y →
    Lineas (muestraLog F n) (Y 1 - Y 0)

end
end ReinasNewton
