import ReinasMomentos.MallaPerfil
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

open ReinasGanancia ReinasEstabilidad Set

/-- El perfil puede ser sólo continuo en un conjunto finito de paredes. -/
def TrozosS (f : ℝ → ℝ) : Prop :=
  ∃ (B C : ℝ) (U : Finset ℝ), Cero 0 1 B f ∧ 0 ≤ C ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    (∀ x ∈ U, ¬ (u < x ∧ x < v)) → Suave u v 1 C f

def LeyPlanoS : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {β : Type} (s : Finset β) (L : β → Seccion)
    (a : ℝ → ℝ) (A : ℝ),
    (∀ j ∈ s, EnTablero centrosClase (L j)) →
    Suave 0 1 1 A a →
    let f := fun x => a x * ∏ j ∈ s, densidad P (L j) x
    ∃ t, Area 0 1 f t ∧ ErrorO 2 (fun n => centroS f n - t) ∧ Plano (centroS f) t

end
end ReinasMomentos

