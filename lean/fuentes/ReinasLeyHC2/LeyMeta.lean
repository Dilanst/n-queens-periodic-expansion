import ReinasDiscrepancia
import PrefijosDeUnaMismaTrayectoria




namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {Ω X : Type}

/-- La etiqueta oculta puede contener una permutación completa. Sólo la lectura
visible del padre se usa para desintegrar. -/
structure Niveles (Ω X : Type) where
  nivel : ℕ → Finset Ω
  peso : Ω → ℝ≥0
  leer : Ω → X
  padre : ℕ → Ω → Ω
  raiz : X

def Coherente (D : Niveles Ω X) (T : ℕ) : Prop :=
  (∀ f : X → ℝ≥0, (∑ y ∈ D.nivel 0, D.peso y * f (D.leer y)) = f D.raiz) ∧
  ∀ t < T, ∀ f : X → ℝ≥0,
    (∑ y ∈ D.nivel (t+1), D.peso y * f (D.leer (D.padre t y))) =
      ∑ y ∈ D.nivel t, D.peso y * f (D.leer y)

def fibraHC (D : Niveles Ω X) (t : ℕ) (x : X) :=
  (D.nivel (t+1)).filter fun y => D.leer (D.padre t y) = x

def tablaHC (S : Finset Ω) (w : Ω → ℝ≥0) (p : Ω → X) : Atoms ℝ≥0 X :=
  (S.filter fun y => w y ≠ 0).toList.map fun y => (w y,p y)

def nucleo (D : Niveles Ω X) (t : ℕ) (x : X) : Atoms ℝ≥0 X :=
  let s := fibraHC D t x
  let m := ∑ y ∈ s, D.peso y
  if m = 0 then point masas x else tablaHC s (fun y => D.peso y / m) D.leer

def ultimoHC (x : X) (l : List X) : X := l.foldl (fun _ y => y) x

def futuroHC (D : Niveles Ω X) (t k : ℕ) (x : X) (f : X → ℝ≥0) :=
  avg masas (rutas (nucleo D) t k x) (fun l => f (ultimoHC x l))

def LeyNucleo : Prop := ∀ {Ω X : Type} (D : Niveles Ω X) t x,
  total masas (nucleo D t x) = 1

def LeyFibra : Prop := ∀ {Ω X : Type} (D : Niveles Ω X) t x (f : X → ℝ≥0),
  (∑ y ∈ fibraHC D t x, D.peso y) * avg masas (nucleo D t x) f =
    ∑ y ∈ fibraHC D t x, D.peso y * f (D.leer y)

def LeyNiveles : Prop := ∀ {Ω X : Type} (D : Niveles Ω X) {T : ℕ},
  Coherente D T → ∀ t ≤ T, ∀ f : X → ℝ≥0,
    futuroHC D 0 t D.raiz f = ∑ y ∈ D.nivel t, D.peso y * f (D.leer y)

def LeySoporte : Prop := ∀ {Ω X : Type} (D : Niveles Ω X) t x,
  (∑ y ∈ fibraHC D t x, D.peso y) ≠ 0 → ∀ a ∈ nucleo D t x,
    ∃ y ∈ D.nivel (t+1), D.peso y ≠ 0 ∧ D.leer (D.padre t y) = x ∧ D.leer y = a.2

end
end ReinasLeyHC2
