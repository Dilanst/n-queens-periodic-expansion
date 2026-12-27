import ReinasLeyHC2.PasoMeta
import ReinasLeyHC2.ColaLocalMeta
import ReinasLeyHC2.DirectaMeta

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset ArticuloA.Historias
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
open ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasOperador ReinasEstabilidad
open ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia
variable {Ω X ι : Type} {D : Niveles Ω X} {T t : ℕ} {x : X}

def LeyControlLocal : Prop :=
  ∀ {Ω X ι : Type} {D : Niveles Ω X} {n T : ℕ} {malo : X → Prop}
    {F : ι → X → ℝ} {Δ : X → ℝ} {A B α ρ : ℝ},
    Coherente D T → ControlHC D n T malo F Δ A B α ρ →
    LocalHC n (nucleo D) D.raiz (fun t x => t < T ∧ llegaHC D t x)
      (fun i _ => F i) (fun l => malo (ultimoHC D.raiz l)) T A α ρ

/-- No contiene ninguna hipótesis de cola, momentos o probabilidad de salida.
Una única elección de las constantes sirve para todos los tamaños tardíos. -/
def DatosLocales (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A B α K : ℝ) (N : ℕ), 0 ≤ A ∧ 0 < B ∧ 0 < α ∧ α * Real.exp (2 * A) ≤ ρ / 4 ∧
    0 ≤ K ∧ ∀ n ≥ N, 0 < n → ∃ (p : ℕ) (F : Fin p → Vista n → ℝ) (Δ : Vista n → ℝ),
      (p : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) ∧
      ControlHC (tablero (X n) b ρ) n (parada b n) (malaVista (X n) b ρ) F Δ A B α ρ

def LeyColaTablero : Prop :=
  ∀ {X : ∀ n, Proceso n} {J : ℕ} {b ρ lam cara fuera σ : ℝ},
    BaseTC X J b ρ lam cara fuera σ → DatosLocales X b ρ → ColaDirecta X b ρ

def LeyCierreHC : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ → DatosLocales X a ρ →
    InicioNeto (fun n => (X n).origen) P det B T J → InicioTC det M₂ B T E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ => (n:ℝ) * (junta (estacionarios E L b) B 1 n - 𝔠) +
        junta (estacionarios E L b) B 2 n) Filter.atTop (nhds c₂))

end
end ReinasLeyHC2
