import ReinasEnergia.CompactoMeta
import ReinasEnergia.Margenes

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia ReinasOperador Set MeasureTheory
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

/-- Integrales de campoM, sin añadir las holguras de D ni de A. Se
conservan los dos extremos aun cuando la longitud de la fibra sea cero. -/
structure MapaMargen (P : Perfil) (R C D A : ℝ → ℝ) : Prop where
  fila : ∀ x ∈ Icc (0:ℝ) 1, Area 0 1 (campoM P x) (R x)
  columna : ∀ y ∈ Icc (0:ℝ) 1, Area 0 1 (fun x => campoM P x y) (C y)
  resta : ∀ d ∈ Icc (-1:ℝ) 1, Area (max 0 (-d)) (min 1 (1-d))
    (fun y => campoM P (d+y) y) (D d)
  suma : ∀ q ∈ Icc (0:ℝ) 2, Area (max 0 (q-1)) (min 1 q)
    (fun y => campoM P (q-y) y) (A q)
  r : ContinuousOn R (Icc 0 1)
  c : ContinuousOn C (Icc 0 1)
  d : ContinuousOn D (Icc (-1) 1)
  s : ContinuousOn A (Icc 0 2)

def LeyMapa : Prop :=
  ∀ {B : ℝ} {P : Perfil}, ControlPerfil B P → ∃ R C D A, MapaMargen P R C D A

def LeyMapaCota : Prop :=
  ∀ {B : ℝ} {P : Perfil}, ControlPerfil B P → ∃ K, 0 ≤ K ∧ CotaM P K

end
end ReinasEnergia
