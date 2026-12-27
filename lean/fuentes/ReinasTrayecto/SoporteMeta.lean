import ReinasTrayecto.Base
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ} {L : Finset ℕ}
abbrev Ind (n : ℕ) (L : Finset ℕ) := Fin (atomos n L).card

def oblicuas (n : ℕ) (L : Finset ℕ) := univ.filter (fun j => 2*n ≤ enumera L j)
def polar (n : ℕ) (L : Finset ℕ) (j : Fin L.card) : ℝ :=
  if enumera L j < n then 1 else if enumera L j < 2*n then -1 else 0

def LeySoporte : Prop :=
  ∀ (n : ℕ) (L : Finset ℕ) (i : Ind n L),
    (inc n L i).image (enumera L) = enumera (atomos n L) i ∧
    ((inc n L i).card = 1 ∨ (inc n L i).card = 4) ∧
    ((inc n L i).card = 4 ↔ ∃ u v : Fin n, enumera (atomos n L) i = cuatro u v)

def LeyCara : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ} {e : Ind n L},
    let I := (retirados (inc n L) e)ᶜ
    let J := (inc n L e)ᶜ
    esAccion (inc n L) I J (elegida (inc n L) I J) →
    ReinasTrayecto.valor n (L \ enumera (atomos n L) e) = elegida (inc n L) I J

def LeyPermiteViva : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (h : t < n) (z : Posicion n) (c : Fin n),
    c ∈ columnas π t h z ↔ cuatro (π ⟨t,h⟩) c ∈ atomos n (vivas π t z)

def LeyRama : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (h : t < n) (z : Posicion n),
    let L := vivas π t z
    Nonempty (Ind n L) →
    ∃ (j : Fin L.card) (e : Fin n → Ind n L),
      Set.InjOn e ↑(columnas π t h z) ∧
      (columnas π t h z).image e = univ.filter (fun i => j ∈ inc n L i) ∧
      ∀ k ∈ columnas π t h z, (inc n L (e k)).card = 4 ∧
        enumera (atomos n L) (e k) = cuatro (π ⟨t,h⟩) k ∧
        vivas π (t+1) (coloca π t h z k) = L \ enumera (atomos n L) (e k)
end
end ReinasTrayecto
