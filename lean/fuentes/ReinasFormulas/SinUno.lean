import ReinasFormulas.Cierre

/-! # Ninguna fila tiene término en 1/n

Es la segunda mitad de (E2): 𝒜_(j,0) es la constante d_(j−1) + τ̄_(j+1), más la diferencia de los dos fondos, y
𝒜_(j,1) = 0, para todo j. Por eso c_s sólo depende de la clase de n por los coeficientes de 1/n² en adelante de las
filas 1, …, s − 2. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasConjunto ReinasFila ReinasFila.Fisico ReinasExistencia ReinasMalla ReinasPuente
open ReinasEnergia (estacionarios)
noncomputable section
open scoped Classical

/-- Los coeficientes de todas las filas, con el primero constante y el segundo nulo. -/
def SinUno : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℝ, (∀ j, 1 ≤ j → ∀ p, Corte (filaN j) (A j) p) ∧
    (∀ j, 1 ≤ j → ∃ d τ, Plano (estacionarios Efis Lfis bfis j) d ∧ Plano (filaLazos j) τ ∧
      (∀ n, A j 0 n = d + τ + salto j) ∧ ∀ n, A j 1 n = 0) ∧
    ∀ c, RevisionMallas.EsSerie c → ∀ s, 1 ≤ s → ∀ n : ℕ,
      c s n = A s 0 n + ∑ i ∈ range (s-2), A (i+1) (s-1-i) n

theorem su_diagonal {A : ℕ → ℕ → ℕ → ℝ} (h : ∀ j, 1 ≤ j → ∀ n, A j 1 n = 0) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Diagonal A s n = A s 0 n + ∑ i ∈ range (s-2), A (i+1) (s-1-i) n := by
  unfold Diagonal
  obtain ⟨m,rfl⟩ : ∃ m, s = m+1 := ⟨s-1,by omega⟩
  rw [sum_range_succ,show m+1-1-m = 0 by omega,add_comm]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ,show m+1+1-1-m = 1 by omega,h (m+1) (by omega),add_zero]
    rfl

theorem sinUno (h : LeyFilasPlanas) : SinUno := by
  obtain ⟨A,hA,_,hd⟩ := todoOrden.2.2.2
  have k (j : ℕ) (hj : 1 ≤ j) : ∃ d τ, Plano (estacionarios Efis Lfis bfis j) d ∧ Plano (filaLazos j) τ ∧
      (∀ n, A j 0 n = d + τ + salto j) ∧ ∀ n, A j 1 n = 0 := by
    obtain ⟨d,τ,h1,h2,h3⟩ := fz_plano h hj
    obtain ⟨a,b⟩ := fz_coeficientes (hA j hj 1) h3
    exact ⟨d,τ,h1,h2,a,b le_rfl⟩
  refine ⟨A,hA,k,fun c hc s hs n => ?_⟩
  have hz := (RevisionMallas.esSerieIff c).mp hc
  rw [((hd c hz).1 s hs).1 n]
  exact su_diagonal (fun j hj => (k j hj).choose_spec.choose_spec.2.2.2) hs n

end
end ReinasTercero
#print axioms ReinasTercero.sinUno
