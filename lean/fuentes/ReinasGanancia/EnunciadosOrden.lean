import ReinasExistencia.EnunciadosRuta

namespace ReinasGanancia
open ReinasExistencia ReinasAnaliticas Finset
noncomputable section

/-- Cada orden tiene su propio recorrido y, por tanto, su propia partición
de las soluciones. El potencial de raíz es común a la colección. -/
structure Ordenes (n : ℕ) where
  ι : Type
  s : Finset ι
  peso : ι → ℝ
  ruta : ι → Recorrido n
  p : ℝ
  noNeg : ∀ i ∈ s, 0 ≤ peso i
  unidad : (∑ i ∈ s, peso i) = 1
  raiz : ∀ i ∈ s, (ruta i).p = p

def OrdenMedia {n : ℕ} (D : Ordenes n) : ℝ :=
  ∑ i ∈ D.s, D.peso i * excepcion (D.ruta i)

def LeyOrdenParticion : Prop :=
  ∀ {n : ℕ} (D : Ordenes n),
    Q n = ∑ i ∈ D.s, D.peso i * (∑ j ∈ (D.ruta i).s (D.ruta i).T, masa (D.ruta i).π j)

def LeyOrdenSeleccion : Prop :=
  ∀ {n : ℕ} (D : Ordenes n) {η : ℝ}, OrdenMedia D ≤ η →
    ∃ i ∈ D.s, 0 < D.peso i ∧ excepcion (D.ruta i) ≤ η

/-- El tamaño del conjunto de órdenes puede depender de J y de n. -/
abbrev OrdenMotor := (J n : ℕ) → Ordenes n

def OrdenRaiz (D : OrdenMotor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ErrorO (J+1) (fun n => (D J n).p - ℓ n - parcial u J n)

/-- En cada precisión K se conserva J ≥ K. Se exige uniformidad en los
órdenes de peso positivo salvo para la masa excepcional, que se promedia. -/
def OrdenRutas (D : OrdenMotor) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (J : ℕ) (C A c : ℝ) (b : ℕ → ℝ) (N : ℕ),
    K ≤ J ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 < c ∧
    (∀ ε : ℝ, 0 < ε → ∃ N' : ℕ, ∀ n ≥ N', b n ≤ ε * (n:ℝ)) ∧
    ∀ n : ℕ, N ≤ n → 0 < n →
      OrdenMedia (D J n) ≤ A * Real.exp (-c*(n:ℝ)) ∧
      ∀ i ∈ (D J n).s, 0 < (D J n).peso i →
        let r := (D J n).ruta i
        1 ≤ r.T ∧ r.T < n ∧
        (∀ t < r.T, ∀ j ∈ r.s t, 0 < fila r t j ∧
          |Real.log (fila r t j)| ≤ C/(n:ℝ)^(K+2)) ∧
        PrefijosBuenos r (C/(n:ℝ)^(K+1)) ∧
        ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp (b n)

/-- Se elige un orden por cada par (J,n) antes de retirar los términos
sobrantes en la raíz. Esta elección no depende de K. -/
def LeyOrdenReduce : Prop :=
  ∀ (D : OrdenMotor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    OrdenRaiz D ℓ u → OrdenRutas D →
    ∃ M : Motor, Raiz M ℓ u ∧ Rutas M ∧
      ∀ J n, (M J n).p = (D J n).p ∧ excepcion (M J n) ≤ OrdenMedia (D J n) ∧
        ∃ i ∈ (D J n).s, 0 < (D J n).peso i ∧ M J n = (D J n).ruta i

def LeyOrdenTransferencia : Prop :=
  ∀ (D : OrdenMotor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    OrdenRaiz D ℓ u → OrdenRutas D → Mallas u →
    Local ℓ u ∧ (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ Transferencia (residuoLog Q ℓ) u

end
end ReinasGanancia
