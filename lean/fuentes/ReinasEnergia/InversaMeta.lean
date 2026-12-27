import ReinasEnergia.Objetivo
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

def LeyInversaFisica : Prop :=
  ∀ {P : Perfil} (hp : Fisico P), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∃ (N : Nucleo Linea Espacio) (M : ℝ), N.H = Hfis P ∧ N.c = columnas P ∧ N.q = innerₗ Espacio ∧
      N.K = (operador hp).toLinearMap ∧ ControlH P M ∧
      let T := costeHilbert δ M (3*M)
      let C := costeHJ M T
      (∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ hn : 0 < n,
        Muestreo (muestraInv (lineaFis (hn:=hn)) (Hfis P)) (muestraInv (lineaFis (hn:=hn)) N.J)
          (1/(n:ℝ)) T C) ∧
      ∀ a e : ℝ, 0 ≤ a → 0 ≤ e → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ hn : 0 < n,
        let H := muestraInv (lineaFis (hn:=hn)) (Hfis P)
        let J := muestraInv (lineaFis (hn:=hn)) N.J
        let h := 1/(n:ℝ)
        ∀ (F G : Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ) (p : ℕ),
          Entradas (F-H) (a*h^2) → Entradas (F-G) (e*h^(p+1)) → (1 ≤ p ∨ G = H) →
          Conclusion J F G h T C a e p

end
end ReinasEnergia
