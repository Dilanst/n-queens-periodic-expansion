import ReinasLimites.Base

namespace ReinasLimites
open ReinasRedes ReinasExistencia ReinasOperador Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- La escala y la constante de cada red quedan fuera del bloque. -/
def factorCuadrado (V : ∀ n, Fin n → Fin n → ℝ) (n h a x : ℕ) :=
  muestra V n a x * muestra V n a (x+h) *
    muestra V n (a+h) x * muestra V n (a+h) (x+h)

def factorRombo (V : ∀ n, Fin n → Fin n → ℝ) (n h a x : ℕ) :=
  muestra V n a (x+h) * muestra V n (a+2*h) (x+h) *
    muestra V n (a+h) x * muestra V n (a+h) (x+2*h)

def factorDiferencia (V : ∀ n, Fin n → Fin n → ℝ) (n h a x : ℕ) :=
  muestra V n a x ^ 2 * muestra V n (a+h) (x+h) ^ 2

def factorSuma (V : ∀ n, Fin n → Fin n → ℝ) (n h a x : ℕ) :=
  muestra V n a (x+h) ^ 2 * muestra V n (a+h) x ^ 2

def LeyIndicesCuadrado : Prop := ∀ (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ),
  redCuadrado V n = (1/2:ℝ) * bloque 1 (factorCuadrado V n) n

def LeyIndicesRombo : Prop := ∀ (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ),
  redRombo V n = (1/2:ℝ) * bloque 2 (factorRombo V n) n

def LeyIndicesDiferencia : Prop := ∀ (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ),
  redDoble 2 V n = (-9/2:ℝ) * bloque 1 (factorDiferencia V n) n

def LeyIndicesSuma : Prop := ∀ (V : ∀ n, Fin n → Fin n → ℝ) (n : ℕ),
  redDoble 3 V n = (-9/2:ℝ) * bloque 1 (factorSuma V n) n

end
end ReinasLimites
