import ReinasTrayecto.Base

namespace ReinasTrayecto
open Finset

def LeyEnumIny : Prop :=
  ∀ {α : Type} [DecidableEq α] (S : Finset α), Function.Injective (enumera S)

def LeyEnumMem : Prop :=
  ∀ {α : Type} [DecidableEq α] (S : Finset α) (i : Fin S.card), enumera S i ∈ S

def LeyEnumEx : Prop :=
  ∀ {α : Type} [DecidableEq α] {S : Finset α} {x : α}, x ∈ S → ∃ i, enumera S i = x

def LeyEnumIm : Prop :=
  ∀ {α : Type} [DecidableEq α] (S : Finset α), univ.image (enumera S) = S

def LeyEnumFiltro : Prop :=
  ∀ {α : Type} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p],
    (univ.filter (fun i => p (enumera S i))).image (enumera S) = S.filter p

/-- Los índices de un subconjunto se inyectan en los del conjunto sin cambiar el elemento. -/
def LeySubenum : Prop :=
  ∀ {α : Type} [DecidableEq α] {S T : Finset α}, T ⊆ S →
    ∃ f : Fin T.card → Fin S.card, Function.Injective f ∧ ∀ i, enumera S (f i) = enumera T i

end ReinasTrayecto
