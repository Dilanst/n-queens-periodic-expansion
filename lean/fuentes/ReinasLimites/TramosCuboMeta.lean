import ReinasLimites.TramosMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def regular (f : ℝ → ℝ → ℝ → ℝ) := ∃ B : ℝ, 0 ≤ B ∧ cubo B f

def punto (P : Perfil) (a b z u v : ℝ) :=
  pesoR P ((1-z)*u+a*z) ((1-z)*v+b*z)

def LeyPuntoRegular : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {a b : ℝ}, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
    regular (punto P a b)

def LeyRegularMul : Prop :=
  ∀ {f g : ℝ → ℝ → ℝ → ℝ}, regular f → regular g →
    regular (fun z u v => f z u v * g z u v)

def LeyAxialRegular : Prop :=
  ∀ {P : Perfil}, Fisico P →
    regular (fun z u _ => pesoR P z u) ∧
    regular (fun z _ v => pesoR P z v) ∧
    regular (fun _ u v => pesoR P v u)

end
end ReinasLimites
