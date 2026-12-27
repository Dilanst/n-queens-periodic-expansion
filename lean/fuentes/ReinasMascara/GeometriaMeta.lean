import ReinasMascara.Base
namespace ReinasMascara
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def cuatro {n : ℕ} (i j : Fin n) : Finset ℕ :=
  {i.val, n+j.val, 2*n + (ReinasEnergia.idD i j).val, 4*n + (ReinasEnergia.idA i j).val}

def LeyCuatro : Prop := ∀ {n : ℕ} (i j : Fin n), (cuatro i j).card = 4

def LeyEncuentro : Prop :=
  ∀ {n : ℕ} (i j k l : Fin n), (i,j) ≠ (k,l) →
    ((cuatro i j) ∩ (cuatro k l)).card ≤ 1

/-- Las etiquetas locales de una máscara se inyectan en las líneas originales.
Sólo se exige identificar y separar los átomos que no son unarios. -/
def LeyChoques : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {L : Fin r → ℕ}, Function.Injective L →
    (∀ t, (a t).card ≤ 1 ∨ ∃ i j : Fin n, (a t).image L = cuatro i j) →
    (∀ t u, ∀ i j : Fin n, (a t).image L = cuatro i j → (a u).image L = cuatro i j → t = u) →
    ∀ t u, t ≠ u → ((a t) ∩ (a u)).card ≤ 1

end
end ReinasMascara
