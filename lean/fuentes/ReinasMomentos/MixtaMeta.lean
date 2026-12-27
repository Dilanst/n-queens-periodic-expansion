import ReinasMomentos.Adjunta
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


def campoEscalado (Y : Caminos) (n : ℕ) (i : Indice n) :=
  (n:ℝ)^2 * (Y n 1 i - Y n 0 i)

def fuenteEscalada (Y : Caminos) (n : ℕ) (i : Indice n) :=
  (n:ℝ)^2 * fuente (inicial Y n) i

/-- El segundo término corrige la aproximación primal con la prueba dual.
Los tres sumandos deben compartir las mismas medidas. -/
def mixta (w f c a b : Indice n → ℝ) :=
  (parFisico c a + parFisico f b - parFisico (fun i => w i * a i) b) / (n:ℝ)^2

/-- Basta que el residuo tenga este representante sobre las cuatro familias. -/
def RepresentaError (w f a e : Indice n → ℝ) : Prop :=
  a ∈ espacioNewton n ∧ ∀ t ∈ espacioNewton n,
    parFisico f t - parFisico (fun i => w i * a i) t = parFisico e t

def leyMixta : Prop :=
  ∀ {n : ℕ} {w f c u a b e h : Indice n → ℝ},
    GramFirme w f u → RepresentaError w f a e → RepresentaError w c b h →
      parFisico c u / (n:ℝ)^2 - mixta w f c a b = parFisico h (u-a) / (n:ℝ)^2

/-- Un defecto de orden 1/n en ambas pruebas produce orden 1/n².
En la prueba dual se admite un residuo concentrado. -/
def leyCotaMixta : Prop :=
  ∀ {n : ℕ} {w f c u a b e h : Indice n → ℝ} {L U A B : ℝ},
    0 < n → 0 < L → 0 < U → 0 ≤ A → 0 ≤ B →
    (∀ i, w i ∈ Set.Icc L U) →
    GramFirme w f u → RepresentaError w f a e → RepresentaError w c b h →
    (∀ i, |e i| ≤ A / n) → (∑ i, masas n i * |h i|) ≤ B * n →
    |parFisico c u / (n:ℝ)^2 - mixta w f c a b| ≤ (8 * tasa L U * A * B) / (n:ℝ)^2

end
end ReinasMomentos
