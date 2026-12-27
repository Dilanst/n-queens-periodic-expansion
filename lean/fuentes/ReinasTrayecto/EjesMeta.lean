import ReinasTrayecto.SoporteMeta
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t m : ℕ}
abbrev Peso := Finset ℕ → ℝ

def axialReal (L : Finset ℕ) (q : Peso) (R G : Fin m → Fin n) (i j : Fin m) :=
  if cuatro (R i) (G j) ⊆ L then q (cuatro (R i) (G j)) else 0

def numerados (π : OrdenFila n) (t : ℕ) (z : Posicion n) (R G : Fin (n-t) → Fin n) :=
  Function.Injective R ∧ Function.Injective G ∧
  univ.image R = (filasRuta π t)ᶜ ∧ univ.image G = ((filasRuta π t).image z)ᶜ

/-- Datos de Bethe en las líneas originales, antes de pasar a etiquetas locales. -/
structure Perfil (π : OrdenFila n) (t : ℕ) (z : Posicion n) (q : Peso) (C c γ : ℝ) : Prop where
  pos : ∀ S ∈ atomos n (vivas π t z), 0 < q S
  eq : ∀ j ∈ vivas π t z, ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S), q S = 1
  dif : ∀ i j : Fin n, cuatro i j ⊆ vivas π t z → q (cuatro i j) ≤ C/((n-t:ℕ):ℝ)
  vac : ∀ j ∈ vivas π t z, 2*n ≤ j → c ≤ q {j}
  bethe : ∃ w : ℕ → ℝ, ∀ S ∈ atomos n (vivas π t z),
    (if S.card = 4 then q S * (1 - q S)^3 else q S) = Real.exp (∑ j ∈ S, w j)
  gap : ∀ R G, numerados π t z R G → segunda (axialReal (vivas π t z) q R G) γ

def etiquetaReal (n : ℕ) (L : Finset ℕ) (q : Peso) : Ind n L → ℝ :=
  q ∘ enumera (atomos n L)

def LeyNumerados : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n}, t ≤ n →
    ParcialLegal π t z → ∃ R G, numerados π t z R G

def LeyPadreReal : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C b c γ : ℝ},
    t ≤ n → ParcialLegal π t z → b*(n:ℝ) ≤ ((n-t : ℕ):ℝ) → Perfil π t z q C c γ →
    let L := vivas π t z
    Padre (n-t) n (inc n L) (etiquetaReal n L q) (polar n L) (oblicuas n L) C b c γ

def LeyAxialReal : Prop :=
  ∀ {n m : ℕ} {L : Finset ℕ} {R G : Fin m → Fin n}
    {ρ : Ind n L → Option (Fin m × Fin m)},
    (∀ u i j, ρ u = some (i,j) ↔ enumera (atomos n L) u = cuatro (R i) (G j)) →
    ∀ q, axialDe (etiquetaReal n L q) ρ = axialReal L q R G
end
end ReinasTrayecto
