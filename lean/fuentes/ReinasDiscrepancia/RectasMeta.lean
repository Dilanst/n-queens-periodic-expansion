import ReinasTrayecto
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

/-- Las dos filas, las dos columnas y cualquiera de los 16 subconjuntos de esquinas. -/
abbrev Cuadro (n : ℕ) := (Bool → Fin n) × (Bool → Fin n)
abbrev Esquina := Bool × Bool
abbrev Patron := Finset Esquina
abbrev Toque := Bool ⊕ Bool ⊕ (Esquina × Bool)

def visto (x : Cuadro n) (b : Esquina) := cuatro (x.1 b.1) (x.2 b.2)

def ordinario (x : Cuadro n) :=
  Function.Injective x.1 ∧ Function.Injective x.2 ∧
  Function.Injective (fun b : Esquina => idD (x.1 b.1) (x.2 b.2)) ∧
  Function.Injective (fun b : Esquina => idA (x.1 b.1) (x.2 b.2))

def cuadros (n : ℕ) (L : Finset ℕ) (T : Patron) :=
  (univ : Finset (Cuadro n)).filter fun x =>
    ordinario x ∧ (∀ a, (x.1 a).val ∈ L) ∧ (∀ b, n+(x.2 b).val ∈ L) ∧
    ∀ p ∈ T, visto x p ⊆ L

def toca (i j : Fin n) (x : Cuadro n) : Toque → Prop
  | .inl a => x.1 a = i
  | .inr (.inl b) => x.2 b = j
  | .inr (.inr ((a,b),false)) => idD (x.1 a) (x.2 b) = idD i j
  | .inr (.inr ((a,b),true)) => idA (x.1 a) (x.2 b) = idA i j

def LeyToque : Prop :=
  ∀ {n : ℕ} (i j : Fin n) (e : Toque),
    ((univ : Finset (Cuadro n)).filter (fun x => toca i j x e)).card ≤ n^3

def LeyRectas : Prop :=
  ∀ {n : ℕ} (L : Finset ℕ) (T : Patron) (i j : Fin n),
    cuadros n (L \ cuatro i j) T ⊆ cuadros n L T ∧
    (cuadros n L T \ cuadros n (L \ cuatro i j) T).card ≤ 12*n^3

def LeyReduccion : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} (h : t < n), ParcialLegal π (t+1) z →
    vivas π (t+1) z = vivas π t (restringe π t z) \ cuatro (π ⟨t,h⟩) (z (π ⟨t,h⟩))

end
end ReinasDiscrepancia
