import ReinasCoste.GrafosMeta

/-!
# Enunciados: 𝓑_j = O(s^{−j}), la última afirmación de lem:cost

El artículo supone s ≍ n, masas de los sitios y entradas del campo de orden
s^{−1} y un tablero de lado n. Para la cota superior basta la mitad de s ≍ n: el lado y el número de líneas de
cada familia son a lo sumo K·s.
-/

namespace ReinasCoste

open Finset

/-- Tablero acotado con constante K: s ≥ 1, lado y líneas de cada familia ≤ K·s, masas y campo ≤ K/s. -/
def Acotado (K : ℝ) (T : Tablero) : Prop :=
  1 ≤ T.s ∧ (T.n : ℝ) ≤ K * T.s ∧ (∀ F, ((T.lineas F).card : ℝ) ≤ K * T.s) ∧
    (∀ i j, |T.x i j| ≤ K / T.s) ∧ ∀ l l', |T.d l l'| ≤ K / T.s

open Classical in
/-- El recuento de lem:cost: las posiciones de los sitios que cumplen las identidades son a lo sumo
n^{2q−𝔯}. -/
def LeyConteo : Prop :=
  ∀ (D : Diagrama) (n : ℕ),
    ((univ.filter fun pos : Fin D.q → Fin n × Fin n =>
        ∀ (F : Fam) (i i' : Fin D.q), D.Unido F i i' →
          idx F ((pos i).1 : ℤ) ((pos i).2 : ℤ) = idx F ((pos i').1 : ℤ) ((pos i').2 : ℤ)).card : ℝ) ≤
      (n : ℝ) ^ (2 * D.q - D.rango)

/-- Cada diagrama válido y conexo vale O(s^{−j}), con j su coste. -/
def LeyCotaValor : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → ∀ K : ℝ, 1 ≤ K →
    ∃ C : ℝ, ∀ T : Tablero, Acotado K T → |valor T D| ≤ C * T.s ^ (-D.coste)

/-- lem:cost: 𝓑_j = O(s^{−j}). -/
def LeyCotaB : Prop :=
  ∀ (j : ℕ) (K : ℝ), 1 ≤ K → ∃ C : ℝ, ∀ T : Tablero, Acotado K T → |B j T| ≤ C * T.s ^ (-(j : ℤ))

end ReinasCoste
