import ReinasLeyHC2.PasoMeta
import ReinasLeyHC2.InicialMeta

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
open ReinasTrayecto ReinasEstabilidad ReinasPaso ReinasDiscrepancia
variable {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

variable {ι : Type}

/-- Se prolonga por cero en vistas imposibles. En las demás cualquier
representante da el mismo valor, sin fijar las filas futuras. -/
def radioVista (D : DatosTC n) (v : Vista n) : ℝ :=
  if h : ∃ π, vista π v.1 = v then totalTC D h.choose v.1.1 v.1.2 else 0

def LeyRadioVista : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (a : Historia n),
    radioVista D (vista π a) = totalTC D π a.1 a.2

def LeyDetecta : Prop :=
  ∀ {n : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ : ℝ}, X.desvio = totalTC D →
    ∀ v, llegaHC (tablero X b ρ) (parada b n) v → malaVista X b ρ v → ρ ≤ radioVista D v

def LeyDetenido : Prop :=
  ∀ {n : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ : ℝ}, X.desvio = totalTC D →
    ∀ (t : ℕ) (v : Vista n), ρ ≤ radioVista D v →
    ∀ y ∈ fibraHC (tablero X b ρ) t v, (tablero X b ρ).leer y = v

/-- Sólo se exigen estimaciones sobre los hijos de padres activos.
La detección al llegar y la deriva después de la salida se deducen. -/
structure ActivoTC (D : DatosTC n) (X : Proceso n) (b ρ : ℝ)
    (F : ι → Vista n → ℝ) (A B : ℝ) : Prop where
  arranque : ∀ i, |F i (tablero X b ρ).raiz| ≤ totalTC D 1 0 id
  domina : ∀ t ≤ parada b n, ∀ x, llegaHC (tablero X b ρ) t x →
    ∃ i, radioVista D x ≤ |F i x|
  salto : ∀ i t, t < parada b n → ∀ x, radioVista D x < ρ →
    ∀ y ∈ fibraHC (tablero X b ρ) t x, (tablero X b ρ).peso y ≠ 0 →
    |n * (F i ((tablero X b ρ).leer y) - F i x)| ≤ B
  deriva : ∀ i t, t < parada b n → ∀ x, llegaHC (tablero X b ρ) t x → radioVista D x < ρ →
    |∑ y ∈ fibraHC (tablero X b ρ) t x, ((tablero X b ρ).peso y : ℝ) *
        (n * (F i ((tablero X b ρ).leer y) - F i x))| ≤
      (caudalHC (tablero X b ρ) t x : ℝ) * (A * radioVista D x)

def LeyDesdeActivos : Prop :=
  ∀ {n : ℕ} {ι : Type} {D : DatosTC n} {X : Proceso n} {b ρ A B α : ℝ}
    {F : ι → Vista n → ℝ} {L : Fin D.p → ℝ}, 0 < n → 0 < ρ → 0 ≤ A → 0 ≤ B →
    X.desvio = totalTC D → MallaInicial D 1 id L →
    (6*(D.p:ℝ) + 128*(D.p:ℝ)^4 + 64) / n ≤ α →
    ActivoTC D X b ρ F A B →
    ControlHC (tablero X b ρ) n (parada b n) (malaVista X b ρ) F (radioVista D) A B α ρ

end
end ReinasLeyHC2
