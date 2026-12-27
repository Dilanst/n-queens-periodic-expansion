import ReinasL2.EnunciadosSecciones
import ReinasOperador.EnunciadosTablero

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

/-- La desigualdad ya está expresada en funciones reales del tablero. -/
def Piso (P : Perfil) (δ : ℝ) : Prop :=
  ∀ f : Linea → ℝ, MemLp f 2 tab → δ * (∫ x, f x * f x ∂tab) ≤ forma P f

def LeyEquivalencia : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) (δ : ℝ), Piso P δ ↔
    ∀ u : Espacio, δ * ‖u‖^2 ≤ innerₗ Espacio (u + operador hp u) u

def LeyDatos : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) (δ : ℝ), DatosL2 P (columnas P) (operador hp) Representa δ ↔
    0 < δ ∧ Piso P δ

/-- Dos certificados suficientes. No se exigen a la vez. -/
def LeyIntegral : Prop :=
  ∀ {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {P : Perfil}
    (hp : Fisico P) (μ : Measure Ω) (ν : Measure Λ)
    {p : Ω → ℝ} {h : Λ → ℝ} {α β : ℝ},
    0 < α → 0 < β → (∀ᵐ y ∂μ, α ≤ p y) → (∀ᵐ z ∂ν, β ≤ h z) →
    (∀ f : Linea → ℝ, MemLp f 2 tab →
      Nonempty (CorteEnergia μ ν p h (∫ x, f x * f x ∂tab) (forma P f))) →
    DatosL2 P (columnas P) (operador hp) Representa (brechaEnergia α β)

def LeyFinitaTableros : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {α β : ℝ}, 0 < α → 0 < β →
    (∀ f : Linea → ℝ, MemLp f 2 tab → ∀ ε : ℝ, 0 < ε →
      Nonempty (AproximaEnergia α β (∫ x, f x * f x ∂tab) (forma P f) ε)) →
    DatosL2 P (columnas P) (operador hp) Representa (brechaEnergia α β)

def LeyPasoReal : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {δ : ℝ}, 0 < δ → Piso P δ →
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
end ReinasL2
