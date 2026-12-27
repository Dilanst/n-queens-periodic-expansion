import ReinasOperador.EnunciadosCruces
namespace ReinasOperador
open ReinasTaylor ReinasGanancia Set
noncomputable section

def Dom (i : Fin 6) (s : ℝ) : Prop :=
  if i.val < 2 then s ∈ Icc (0:ℝ) 1 else
    if i.val < 4 then s ∈ Icc (-1:ℝ) 1 else s ∈ Icc (0:ℝ) 2

def ControlH (P : Perfil) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ x y, |Hfis P x y| ≤ M) ∧
  ∀ x j a b, a ≤ b → (∀ z ∈ Icc a b, z ∈ activo x j ↔ a ∈ activo x j) →
    Cero a b M (fun z => Hfis P x (j,z))

def LeyControlH : Prop := ∀ {P : Perfil}, Fisico P → ∃ M, ControlH P M

/-- Cuatro intersecciones posibles con los bordes del cuadrado, vistas
en la coordenada de la otra hoja. Se admiten repeticiones. -/
def esquinas (i j : Fin 6) (s : ℝ) : Finset ℝ :=
  {ay j*(s/ay i), ax j + ay j*((s-ax i)/ay i),
   ax j*(s/ax i), ay j + ax j*((s-ay i)/ax i)}

def LeyBanda : Prop :=
  ∀ (i j : Fin 6) (s t z : ℝ), Dom i s → Dom i t →
    z ∈ activo (i,s) j → z ∉ activo (i,t) j →
    ∃ u ∈ esquinas i j s, |z-u| ≤ 2*|t-s|

def LeySalto : Prop :=
  ∀ {P M}, ControlH P M → ∀ (i j : Fin 6) (s t z : ℝ), Dom i s → Dom i t →
    |Hfis P (i,t) (j,z) - Hfis P (i,s) (j,z)| ≤
      M*|t-s| + 2*M*(∑ u ∈ esquinas i j s ∪ esquinas i j t,
        if |z-u| ≤ 2*|t-s| then (1:ℝ) else 0)

end
end ReinasOperador
