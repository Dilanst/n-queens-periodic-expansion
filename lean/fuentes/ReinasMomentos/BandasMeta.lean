import ReinasMomentos.MallaPlano
import ReinasMomentos.Cuadrado
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000

/-- Campos sucesivos por los dos cortes ordenados. Acepta u=v, que ocurre
en el centro de un tablero impar. No se prolonga ningún campo fuera de su tramo. -/
structure TresTramos (f : ℝ → ℝ) (u v M : ℝ) (L C R : Campos) : Prop where
  iz : Acotado 3 0 u M L
  cen : Acotado 3 u v M C
  de : Acotado 3 v 1 M R
  Li : ∀ x ∈ Set.Icc 0 u, L 1 x = f x
  Ci : ∀ x ∈ Set.Icc u v, C 1 x = f x
  Ri : ∀ x ∈ Set.Icc v 1, R 1 x = f x

def areaTres (u v : ℝ) (L C R : Campos) :=
  L 0 u - L 0 0 + (C 0 v - C 0 u) + (R 0 1 - R 0 v)
def bordeTres (u v : ℝ) (L C R : Campos) :=
  (L 2 0 - R 2 1)/24 + (L 2 u - C 2 u + C 2 v - R 2 v)/12

def LeyTresTramos : Prop :=
  ∀ {n : ℕ} (i j : Fin n), i ≤ j → ∀ {f M L C R},
    TresTramos f (medio i) (medio j) M L C R →
    |centroS f n - (areaTres (medio i) (medio j) L C R +
      bordeTres (medio i) (medio j) L C R / (n:ℝ)^2)| ≤ 12*M/(n:ℝ)^4

def doblePeso (F : Perfil) (y x : ℝ) : ℝ :=
  ((F.fila y * F.columna x) * (F.resta (y-x) * F.suma (y+x)))^2

def DosMitades (p : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ A, Suave 0 (1/2) p A f ∧ Suave (1/2) 1 p A f

structure CruzFisica (F : Perfil) (I J : ℝ → ℝ) (M : ℝ) : Prop where
  noNeg : 0 ≤ M
  filas : ∀ y ∈ Set.Ioo (0:ℝ) 1,
    let u := min y (1-y)
    let v := max y (1-y)
    ∃ L C R, TresTramos (doblePeso F y) u v M L C R ∧
      I y = areaTres u v L C R ∧ J y = bordeTres u v L C R

def LeyCruzFisica : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F →
    (∀ n ≥ 128, Trayecto F n (Y n)) → ∀ {I J M}, CruzFisica F I J M →
    (∀ n ≥ 128, |masaInicialDos Y n - (centroS I n + centroS J n / (n:ℝ)^2)| ≤
      12*M/(n:ℝ)^4) ∧
    (∀ a b, Corte (centroS I) a 3 → Corte (centroS J) b 1 →
      Corte (masaInicialDos Y) (dosTerminos a b) 3) ∧
    (DosMitades 4 I → DosMitades 2 J → ∃ c, Corte (masaInicialDos Y) c 3)

end
end ReinasMomentos
