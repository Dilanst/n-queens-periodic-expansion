import ReinasLimites.Base
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {X : ∀ n, Tabla n} {V : ∀ n, ℂ → Indice n → ℂ}


/-- Derivada de la masa de una coordenada física, con la respuesta
del potencial de Gram y la carga local, que sólo actúa en casillas. -/
def masaPrima (X : ∀ n, Tabla n) (n : ℕ) (i : Indice n) : ℝ :=
  Real.exp (levanta (X n) i) * (tangenteAux (levanta (X n)) i + respuestaDos X n i)

def LeyMasaPrima : Prop :=
  ∀ {X : ∀ n, Tabla n} {V}, Familia X V → ∀ {n : ℕ}, 128 ≤ n →
    ∀ i, HasDerivAt (fun t => masaC (levanta (X n)) (V n t) i) (masaPrima X n i : ℂ) 0

def LeyMargenPrima : Prop :=
  ∀ (X : ∀ n, Tabla n) {n : ℕ}, 0 < n → ∀ a ∈ espacioNewton n, parFisico (masaPrima X n) a = 0

def LeyArranqueFisico : Prop :=
  ∀ {X : ∀ n, Tabla n} {V}, Familia X V → ∀ {n : ℕ}, 128 ≤ n →
    ∃ u : Variacion n,
      u.p = p (X n) ∧ u.r = (X n).r ∧ u.c = (X n).c ∧ u.d = (X n).d ∧ u.a = (X n).a ∧
      segundoFisico (1/(n:ℝ)) u = masaFisicaDos X n ∧
      ∀ i j, HasDerivAt (fun t => masaC (levanta (X n)) (V n t) (.inl (i,j)))
        (u.v i j : ℂ) 0

end
end ReinasLimites
