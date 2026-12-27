import ReinasTrayecto.Base

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara
noncomputable section
open scoped Classical

/-- Renumerar los átomos y las líneas de una submáscara conserva su acción equilibrada. -/
def LeyTransporte : Prop :=
  ∀ {r s R S : ℕ} {a : Fin s → Finset (Fin r)} {b : Fin S → Finset (Fin R)}
    {I : Finset (Fin s)} {J : Finset (Fin r)} {f : Fin S → Fin s} {g : Fin R → Fin r},
    Function.Injective f → Function.Injective g →
    univ.image f = I → univ.image g = J →
    (∀ i, (b i).image g = a (f i)) → esAccion a I J (elegida a I J) →
    elegida b univ univ = elegida a I J

end
end ReinasTrayecto
