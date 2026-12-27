import ReinasTrayecto
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

/-- Una mezcla positiva de monomios. Basta la suma de sus coeficientes.
Las masas de los intervalos son de grado 1, las axiales de grado 3 y las
de un rectángulo de grado a lo sumo 12. -/
structure Mezcla (ι : Type) [Fintype ι] (d : ℕ) (A : ℝ) where
  w : ι → Fin (d+1) → ℝ
  positiva : ∀ i k, 0 ≤ w i k
  total : (∑ i, ∑ k, w i k) ≤ A

def referencia {ι : Type} [Fintype ι] {d : ℕ} {A : ℝ}
    (W : Mezcla ι d A) (x : ℝ) (i : ι) := ∑ k, W.w i k * x^k.val

def LeyMezcla : Prop :=
  ∀ {ι : Type} [Fintype ι] {d n t : ℕ} {A : ℝ} (W : Mezcla ι d A), t < n →
  (∑ i, |referencia W (fraccion n t) i - referencia W (fraccion n (t+1)) i|) ≤
    A * (d:ℝ) / n

def errorPart {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (I : ι → κ) (N : ℕ) (F : κ → ℝ) :=
  ∑ k, |observaOblicua S I N k - F k|

def LeyErrorPart : Prop :=
  ∀ {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {S T : Finset ι} (I : ι → κ) {N : ℕ} (F G : κ → ℝ), 0 < N → T ⊆ S →
    errorPart T I N G ≤ errorPart S I N F + ((S \ T).card:ℝ)/N + ∑ k, |F k - G k|

end
end ReinasDiscrepancia
