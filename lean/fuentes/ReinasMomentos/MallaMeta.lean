import ReinasNewton
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

/-- Media en los centros de [0,1]. -/
def centroS (f : ℝ → ℝ) (n : ℕ) := (∑ i : Fin n, f (medio i)) / (n:ℝ)

/-- F 0 es una primitiva y F 2 la primera derivada del integrando. -/
def areaS (F : Campos) := F 0 1 - F 0 0
def bordeS (F : Campos) := (F 2 0 - F 2 1)/24

def coefS (a b : ℝ) (s _n : ℕ) : ℝ :=
  if s = 0 then a else if s = 2 then b else 0

def LeyCentroS : Prop :=
  ∀ {F : Campos} {M : ℝ}, Acotado 3 0 1 M F →
    (∀ n : ℕ, 0 < n →
      |centroS (F 1) n - (areaS F + bordeS F / (n:ℝ)^2)| ≤ 5*M/(n:ℝ)^4) ∧
    Corte (centroS (F 1)) (coefS (areaS F) (bordeS F)) 3

/-- A la izquierda se incluye el centro que yace en la pared, a la derecha se excluye.
No hay doble pago en el índice diagonal. Las primitivas no tienen por qué coincidir. -/
def areaPartida (y : ℝ) (L R : Campos) := L 0 y - L 0 0 + (R 0 1 - R 0 y)
def bordePartido (y : ℝ) (L R : Campos) :=
  (L 2 0 - R 2 1)/24 + (L 2 y - R 2 y)/12

structure PartidaS (f : ℝ → ℝ) (y M : ℝ) (L R : Campos) : Prop where
  iz : Acotado 3 0 y M L
  de : Acotado 3 y 1 M R
  pesoIz : ∀ x ∈ Set.Icc 0 y, L 1 x = f x
  pesoDe : ∀ x ∈ Set.Icc y 1, R 1 x = f x

def LeyFilaS : Prop :=
  ∀ {n : ℕ} (i : Fin n) {f : ℝ → ℝ} {M : ℝ} {L R : Campos},
    PartidaS f (medio i) M L R →
    |centroS f n - (areaPartida (medio i) L R +
      bordePartido (medio i) L R/(n:ℝ)^2)| ≤ 8*M/(n:ℝ)^4

def cuadradoS (f : ℝ → ℝ → ℝ) (n : ℕ) := centroS (fun y => centroS (f y) n) n

/-- Los datos de la segunda coordenada son cotas de regularidad. La integral de
la fibra requiere orden tres y su término de borde sólo orden uno. -/
structure BandasS (f : ℝ → ℝ → ℝ) (I J : Campos) (M A B : ℝ) : Prop where
  noNeg : 0 ≤ M
  filas : ∀ y ∈ Set.Ioo (0:ℝ) 1, ∃ L R, PartidaS (f y) y M L R ∧
    I 1 y = areaPartida y L R ∧ J 1 y = bordePartido y L R
  intFila : Acotado 3 0 1 A I
  intBorde : Acotado 1 0 1 B J

def LeyCuadradoS : Prop :=
  ∀ {f : ℝ → ℝ → ℝ} {I J : Campos} {M A B : ℝ}, BandasS f I J M A B →
    (∀ n : ℕ, 0 < n →
      |cuadradoS f n - (areaS I + (bordeS I + areaS J)/(n:ℝ)^2)| ≤
        (8*M+5*A+5*B)/(n:ℝ)^4) ∧
    Corte (cuadradoS f) (coefS (areaS I) (bordeS I + areaS J)) 3 ∧
    ∀ P : Perfil, ReinasOperador.Rama P 3 (cuadradoS f)

end
end ReinasMomentos

