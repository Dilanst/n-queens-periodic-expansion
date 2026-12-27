import ReinasPaso.Base

namespace ReinasPaso
open ReinasEstabilidad ReinasExistencia Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

/-- Las filas fijadas no repiten columna ni se atacan. Fuera de I se ignora z. -/
def LegalEn (I : Finset (Fin n)) (z : Posicion n) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    z i ≠ z j ∧ distancia i.val j.val ≠ distancia (z i).val (z j).val

abbrev FilaLibre (I : Finset (Fin n)) := ↥(Iᶜ)
abbrev ColumnaLibre (I : Finset (Fin n)) (z : Posicion n) := ↥((I.image z)ᶜ)
abbrev Relleno (I : Finset (Fin n)) (z : Posicion n) := FilaLibre I ≃ ColumnaLibre I z

/-- Casillas libres de ataques diagonales de las reinas ya fijadas. -/
def mascara (I : Finset (Fin n)) (z : Posicion n)
    (i : FilaLibre I) (c : ColumnaLibre I z) : Prop :=
  ∀ j ∈ I, distancia i.val.val j.val ≠ distancia c.val.val (z j).val

/-- Los dos filtros se calculan en las coordenadas originales del tablero. -/
def SinAtaques (I : Finset (Fin n)) (z : Posicion n) (f : Relleno I z) : Prop :=
  (∀ i, mascara I z i (f i)) ∧
    ∀ i j, i ≠ j → distancia i.val.val j.val.val ≠ distancia (f i).val.val (f j).val.val

def residuales (I : Finset (Fin n)) (z : Posicion n) :=
  univ.filter (SinAtaques I z)

def cuentaResidual (I : Finset (Fin n)) (z : Posicion n) : ℝ :=
  (residuales I z).card

def LeyMascara : Prop :=
  ∀ {n : ℕ} {I : Finset (Fin n)} {z : Posicion n}, LegalEn I z →
    terminan I z = cuentaResidual I z

def LeyFactorialResidual : Prop :=
  ∀ {n : ℕ} {I : Finset (Fin n)} {z : Posicion n}, LegalEn I z →
    Fintype.card (Relleno I z) = Nat.factorial (n - I.card) ∧
    terminan I z ≤ (Nat.factorial (n - I.card) : ℝ)

def LeyPositivaResidual : Prop :=
  ∀ {n : ℕ} {I : Finset (Fin n)} {z : Posicion n}, LegalEn I z →
    (0 < terminan I z ↔ ∃ f : Relleno I z, SinAtaques I z f)

end
end ReinasPaso
