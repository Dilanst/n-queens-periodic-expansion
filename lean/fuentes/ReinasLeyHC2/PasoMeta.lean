import ReinasLeyHC2.FisicaMeta
import SoporteDeLasHistoriasDelProcesoGuiado
import TelescopadoHastaElPrimerIndiceDeSalida

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset ArticuloA.Historias
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {Ω X ι : Type} {D : Niveles Ω X} {T t : ℕ} {x : X}

/-- Sólo etiquetas que contribuyen a la ley. -/
def llegaHC (D : Niveles Ω X) (t : ℕ) (x : X) :=
  ∃ y ∈ D.nivel t, D.peso y ≠ 0 ∧ D.leer y = x

def caudalHC (D : Niveles Ω X) (t : ℕ) (x : X) :=
  ∑ y ∈ fibraHC D t x, D.peso y

def LeyRutaVisible : Prop :=
  ∀ {Ω X : Type} {D : Niveles Ω X} {T : ℕ}, Coherente D T →
    ∀ a ∈ rutas (nucleo D) 0 T D.raiz,
      estadoTrasPrefijo D.raiz a.2 T = ultimoHC D.raiz a.2 ∧
      ∀ t ≤ T, llegaHC D t (estadoTrasPrefijo D.raiz a.2 t)

def LeyMediaReal : Prop :=
  ∀ {Ω X : Type} (D : Niveles Ω X) t x (f : X → ℝ),
    (caudalHC D t x : ℝ) * media (nucleo D t x) f =
      ∑ y ∈ fibraHC D t x, (D.peso y : ℝ) * f (D.leer y)

/-- Datos locales sin cuantificar sobre listas de estados. El radio sólo se exige
a la llegada mala. El salto bruto se controla antes de centrar la innovación. -/
structure ControlHC (D : Niveles Ω X) (n T : ℕ) (malo : X → Prop)
    (F : ι → X → ℝ) (Δ : X → ℝ) (A B α ρ : ℝ) : Prop where
  inicio : ∀ i, |F i D.raiz| ≤ α
  detecta : ∀ x, llegaHC D T x → malo x → ρ ≤ Δ x
  domina : ∀ t ≤ T, ∀ x, llegaHC D t x → ∃ i, Δ x ≤ |F i x|
  salto : ∀ i t, t < T → ∀ y ∈ D.nivel (t+1), D.peso y ≠ 0 →
    |n * (F i (D.leer y) - F i (D.leer (D.padre t y)))| ≤ B
  deriva : ∀ i t, t < T → ∀ x, llegaHC D t x →
    |∑ y ∈ fibraHC D t x, (D.peso y : ℝ) * (n * (F i (D.leer y) - F i x))| ≤
      (caudalHC D t x : ℝ) * (A * Δ x)

def LeyDeriva : Prop :=
  ∀ {Ω X ι : Type} {D : Niveles Ω X} {n T : ℕ} {malo : X → Prop}
    {F : ι → X → ℝ} {Δ : X → ℝ} {A B α ρ : ℝ},
    Coherente D T → ControlHC D n T malo F Δ A B α ρ →
    ∀ i t, t < T → ∀ x, llegaHC D t x →
      let f := fun y => (n : ℝ) * (F i y - F i x)
      |media (nucleo D t x) f| ≤ A * Δ x ∧
      ∀ a ∈ nucleo D t x, |f a.2 - media (nucleo D t x) f| ≤ 2 * B

end
end ReinasLeyHC2
