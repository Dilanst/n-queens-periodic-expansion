import ReinasFila.MarginalMeta
import ReinasFila.RestoMeta
import ReinasFila.CierreMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}


/-- Las parcelas de rectángulos y el máximo de líneas congeladas. Para
la deriva del resto se permite toda la discrepancia como mayorante. -/
structure SinEjes {ι : Type} (D : DatosTC n) (X : Proceso n) (b ρ : ℝ)
    (F : ι → Vista n → ℝ) (A B : ℝ) : Prop where
  arranque : ∀ i, |F i (tablero X b ρ).raiz| ≤ sinMargen D 1 0 id
  domina : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z →
    ∃ i, sinMargen D π t z ≤ F i (vista π (t,z))
  salto : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
    ∀ r ∈ (filasRuta π t)ᶜ, ∀ k ∈ columnasDe π t z r,
      |cambio (F i) (vista π (t,z)) (inserta π t z r k)| ≤ B
  deriva : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
      |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (F i) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * (A * totalTC D π t z)

def LeyInjerto : Prop :=
  ∀ {n J p : ℕ} {X : Proceso n} {D : DatosTC n} {b ρ C c γ U A B : ℝ}
    {F : Fin p → Vista n → ℝ},
    X.desvio = totalTC D → 0 < b → 0 < ρ → Zona X J b ρ C c γ U →
    (∀ i, D.N.w i 0 = 0) → SinEjes D X b ρ F A B →
    ∃ G : Fin (2 ^ (2 * D.p) * p) → Vista n → ℝ,
      PorCasillas D X b ρ G (1/b + A) (4 + B)

def MallasResto (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A B K : ℝ) (P N : ℕ), 0 ≤ A ∧ 0 < B ∧ 0 ≤ K ∧
    ∀ n ≥ N, 0 < n → ∃ (D : DatosTC n) (L : Fin D.p → ℝ) (p : ℕ)
      (F : Fin p → Vista n → ℝ),
      (X n).desvio = totalTC D ∧ D.p ≤ P ∧ MallaInicial D 1 id L ∧
      (p : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) ∧ Previsible (X n) ∧
      (∀ i, D.N.w i 0 = 0) ∧ SinEjes D (X n) b ρ F A B

def LeySinMargen : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ},
    BaseTC X J a ρ lam cara fuera σ → MallasResto X a ρ → MallasFila X a ρ

end
end ReinasFila
