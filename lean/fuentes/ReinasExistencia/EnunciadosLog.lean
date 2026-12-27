import ReinasExistencia.Base

/-!
# Del error logarítmico al error relativo

La cota sobre el valor absoluto implica que δ es no negativo.
Las tres versiones incluyen el extremo δ = 1/2.
-/
namespace ReinasExistencia

def Deslog : Prop :=
  ∀ {x δ : ℝ}, 0 < x → δ ≤ 1/2 → |Real.log x| ≤ δ → |x - 1| ≤ 2*δ

def DeslogPeso : Prop :=
  ∀ {x P δ : ℝ}, 0 < x → δ ≤ 1/2 → |Real.log x - P| ≤ δ →
    |x * Real.exp (-P) - 1| ≤ 2*δ

def DeslogTrayecto : Prop :=
  ∀ {x y δ : ℝ}, 0 < x → δ ≤ 1/2 → |Real.log x - y| ≤ δ →
    |x / Real.exp y - 1| ≤ 2*δ

end ReinasExistencia
