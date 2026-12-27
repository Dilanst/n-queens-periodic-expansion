import ReinasLeyHC2.UnionMeta
import ReinasLeyHC2.ParadaMeta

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

/-- La partición tiene complejidad acotada independientemente de n. No se
postulan un error inicial, un exponente de concentración ni un testigo. -/
def MallasActivas (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A B K : ℝ) (P N : ℕ), 0 ≤ A ∧ 0 < B ∧ 0 ≤ K ∧
    ∀ n ≥ N, 0 < n → ∃ (D : DatosTC n) (L : Fin D.p → ℝ) (p : ℕ)
      (F : Fin p → Vista n → ℝ),
      (X n).desvio = totalTC D ∧ D.p ≤ P ∧ MallaInicial D 1 id L ∧
      (p : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) ∧ ActivoTC D (X n) b ρ F A B

def LeyParticionFija : Prop :=
  ∀ {X : ∀ n, Proceso n} {b ρ : ℝ}, 0 < ρ →
    MallasActivas X b ρ → DatosLocales X b ρ

def LeyCierreActivo : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ → MallasActivas X a ρ →
    InicioNeto (fun n => (X n).origen) P det B T J → InicioTC det M₂ B T E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ => (n:ℝ) * (junta (estacionarios E L b) B 1 n - 𝔠) +
        junta (estacionarios E L b) B 2 n) Filter.atTop (nhds c₂))

end
end ReinasLeyHC2
