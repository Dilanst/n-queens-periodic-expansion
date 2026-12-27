import ReinasLimites.TensorMetaV2
import ReinasLimites.IndicesMeta
import ReinasLimites.TramosCuboMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open ReinasRedes

def valores (P : Perfil) (n : ℕ) : Fin n → Fin n → ℝ := peso P

def siete (V : ∀ n, Fin n → Fin n → ℝ) : Prop :=
  plano2 (redUna V) ∧ (∀ i, plano2 (redDoble i V)) ∧
    plano2 (redCuadrado V) ∧ plano2 (redRombo V)

def LeyContinuo : Prop := ∀ {P : Perfil}, Fisico P → siete (valores P)

def LeyPuente : Prop :=
  ∀ {P : Perfil} {X : ∀ n, Tabla n} {C : ℝ}, Fisico P → 0 ≤ C →
    (∀ n ≥ 128, Exacta (X n) ∧ ∀ i j, |p (X n) i j - peso P i j| ≤ C/(n:ℝ)^2) →
    siete (fun n => p (X n))

def LeyLimites : Prop :=
  ∃ (P : Perfil) (X : ∀ n, Tabla n) (C : ℝ), Fisico P ∧ Normal P ∧ 0 ≤ C ∧
    (∀ G, Fisico G → Normal G → Coinciden P G) ∧
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧
      ∀ i j, |p (X n) i j - peso P i j| ≤ C/(n:ℝ)^2) ∧
    siete (fun n => p (X n))

end
end ReinasLimites
