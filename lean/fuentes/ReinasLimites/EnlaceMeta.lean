import ReinasLimites.ArranqueMeta
import ReinasLimites.SieteMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open Filter ReinasRedes

def LeyFisicaSiete : Prop :=
  ∀ {X : ∀ n, Tabla n}, (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) →
    siete (fun n => p (X n))

def LeyMismoTablero : Prop :=
  ∃ (X : ∀ n, Tabla n) (V : ∀ n, ℂ → Indice n → ℂ),
    Familia X V ∧ siete (fun n => p (X n)) ∧
    ∀ n ≥ 128, ∃ u : Variacion n, u.p = p (X n) ∧
      (∀ i j, HasDerivAt (fun t => masaC (levanta (X n)) (V n t) (.inl (i,j)))
        (u.v i j : ℂ) 0) ∧
      let s := 1/(n:ℝ)
      segundoFisico s u = masaFisicaDos X n ∧
      accionPrima s u = (3/2)*masaFisicaDos X n ∧
      diagonalPrima s u = 6*masaFisicaDos X n ∧
      logLocalDos s u = 3*masaFisicaDos X n ∧
      -(accionPrima s u - diagonalPrima s u) - logLocalDos s u -
        (3/2)*masaFisicaDos X n = 0

def grupo (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :=
  ReinasRedes.redUna V n + (∑ i, ReinasRedes.redDoble i V n) +
    ReinasRedes.redCuadrado V n + ReinasRedes.redRombo V n

def LeyGrupo : Prop :=
  ∀ {V}, siete V → plano2 (grupo V) ∧ ∃ a, Corte (grupo V) (coefS a 0) 1

end
end ReinasLimites
