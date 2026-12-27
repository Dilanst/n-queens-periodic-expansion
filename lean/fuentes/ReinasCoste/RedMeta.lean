import ReinasCoste.GrafosMeta
import ReinasExistencia.EnunciadosFibras
import ReinasOperador.EnunciadosRed

/-!
# Enunciados: cada diagrama como red normalizada (primer paso de L3b)

El formato es el de la entrada `tabla` de `EntradaNewton` de la parte del predictor,
`normalizada S d (red s w f)`, con `f` la lectura de la tabla en las casillas `e`. Es su `leeCasillas`, escrita
aquí en línea porque el módulo que la define no se importa.

El tablero de lado n tiene masas x = P/n, las líneas `L n`, el campo `dd n` con |n·d| ≤ K y la escala σ n con
n ≤ K·σ n. Las aristas del campo quedan dentro de los pesos acotados. Desarrollarlas en casillas, con los
enlaces vestidos de B.6, es un paso posterior de L3b.
-/

namespace ReinasCoste

open Finset ReinasExistencia ReinasOperador

/-- El tablero de lado n con masas P/n. -/
noncomputable def tableroDe (n : ℕ) (L : Fam → Finset ℤ) (P : Fin n → Fin n → ℝ)
    (dd : Fam × ℤ → Fam × ℤ → ℝ) (σ : ℝ) : Tablero :=
  ⟨n, L, fun i j => P i j / n, dd, σ⟩

/-- Familias de tableros con constante K: líneas de cada familia ≤ K·n, |n·d| ≤ K y n ≤ K·σ. -/
def FamiliaAcotada (K : ℝ) (L : ℕ → Fam → Finset ℤ) (dd : ℕ → Fam × ℤ → Fam × ℤ → ℝ)
    (σ : ℕ → ℝ) : Prop :=
  1 ≤ K ∧ ∀ n : ℕ, 0 < n → (n : ℝ) ≤ K * σ n ∧ (∀ F, ((L n F).card : ℝ) ≤ K * n) ∧
    ∀ l l', |dd n l l'| ≤ K / n

/-- Una red normalizada en el formato de la entrada `tabla`, con sus dos cotas: pesos acotados y a lo sumo
C·n^d índices. -/
def EsRed {β : Type} (s : Finset β) (P : ∀ n, Fin n → Fin n → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ (ι : ℕ → Type) (S : ∀ n, Finset (ι n)) (d : ℕ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (w : ∀ n, ι n → ℝ) (A C : ℝ),
    (∀ n, 0 < n → g n = normalizada S d (red s w (fun n i k => P n (e n i k).1 (e n i k).2)) n) ∧
    (∀ n, 0 < n → ∀ i ∈ S n, |w n i| ≤ A) ∧ ∀ n, 0 < n → ((S n).card : ℝ) ≤ C * (n : ℝ) ^ d

/-- Cada diagrama válido y conexo de coste j, multiplicado por n^j, es una red normalizada sobre las casillas
de sus sitios. -/
def LeyRed : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo →
  ∀ (K : ℝ) (L : ℕ → Fam → Finset ℤ) (P : ∀ n, Fin n → Fin n → ℝ) (dd : ℕ → Fam × ℤ → Fam × ℤ → ℝ)
    (σ : ℕ → ℝ), FamiliaAcotada K L dd σ →
    EsRed (univ : Finset (Fin D.q)) P
      (fun n => (n : ℝ) ^ D.coste.toNat * valor (tableroDe n (L n) (P n) (dd n) (σ n)) D)

/-- Para j ≥ 1, n^j 𝓑_j es una suma finita de redes normalizadas. -/
def LeyRedB : Prop :=
  ∀ j : ℕ, 1 ≤ j →
  ∀ (K : ℝ) (L : ℕ → Fam → Finset ℤ) (P : ∀ n, Fin n → Fin n → ℝ) (dd : ℕ → Fam × ℤ → Fam × ℤ → ℝ)
    (σ : ℕ → ℝ), FamiliaAcotada K L dd σ →
    ∃ (N : ℕ) (g : ℕ → ℕ → ℝ) (β : ℕ → Type) (s : ∀ t, Finset (β t)),
      (∀ n : ℕ, 0 < n → (n : ℝ) ^ j * ReinasCoste.B j (tableroDe n (L n) (P n) (dd n) (σ n)) =
        ∑ t ∈ range N, g t n) ∧
      ∀ t < N, EsRed (s t) P (g t)

end ReinasCoste
