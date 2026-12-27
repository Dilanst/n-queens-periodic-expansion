import Puente
import ReinasMalla.UnionMalla

/-!
# El teorema del desarrollo periódico, con un enunciado elemental

`Elemental.lean` sólo importa la biblioteca general y define con las palabras de los artículos el recuento, la
entropía, su maximizador y ℓ_n. Aquí se escribe con ellas el teorema `thm:periodic` y se demuestra
desde `ReinasMalla.todoOrden`. Quien lea `Elemental.lean` y `EnunciadoK` no necesita leer nada más del proyecto para
saber qué se ha demostrado.
-/
namespace Elemental
open Finset
noncomputable section

/-- Coeficientes periódicos en n con resto O(n^(-K-1)) para cada K fijo, con ℓ_n evaluado en el maximizador. El
índice 0 no se usa y se fija en cero. -/
def Serie (c : ℕ → ℤ → ℝ) : Prop :=
  (∀ z, c 0 z = 0) ∧ (∀ s : ℕ, 1 ≤ s → ∃ m : ℕ, 0 < m ∧ ∀ z : ℤ, c s (z+m) = c s z) ∧
  ∀ p : (n : ℕ) → Fin n → Fin n → ℝ, (∃ N, ∀ n ≥ N, Maximo (p n)) → ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ),
    ∀ n ≥ N, |Real.log (cuenta n) - (ell n (p n) + ∑ s ∈ Icc 1 K, c s n/(n:ℝ)^s)| ≤ C/(n:ℝ)^(K+1)

/-- Para los tamaños grandes hay colocaciones y un único maximizador; existe una serie de coeficientes periódicos
para todo K fijo, es única, y sus dos primeros coeficientes son constantes. -/
def EnunciadoK : Prop :=
  (∃ N, ∀ n ≥ N, 0 < cuenta n) ∧ (∃ N, ∀ n ≥ N, ∃! p : Fin n → Fin n → ℝ, Maximo p) ∧
  ∃ c, Serie c ∧ (∀ d, Serie d → d = c) ∧ (∃ u : ℝ, ∀ z, c 1 z = u) ∧ ∃ v : ℝ, ∀ z, c 2 z = v

end
end Elemental

namespace Puente
open Finset ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasPaso ReinasPuente
noncomputable section

theorem sumaIcc (K n : ℕ) (c : ℕ → ℤ → ℝ) :
    ∑ s ∈ Icc 1 K, c s n/(n:ℝ)^s = ∑ i ∈ range K, c (i+1) n/(n:ℝ)^(i+1) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega),ih,Finset.sum_range_succ]

/-- La serie elemental es la del proyecto. -/
theorem mismaSerie (c : ℕ → ℤ → ℝ) : Elemental.Serie c ↔ RevisionMallas.EsSerie c := by
  obtain ⟨N₀,hN₀⟩ := hayPunto
  have cambia (n : ℕ) (hn : N₀ ≤ n) (q : Fin n → Fin n → ℝ) (hq : Elemental.Maximo q) (K : ℕ) :
      Real.log (Elemental.cuenta n) - (Elemental.ell n q + ∑ s ∈ Icc 1 K, c s n/(n:ℝ)^s) =
      Real.log (ReinasExistencia.Q n) - predictorCanonico n - ∑ i ∈ range K, c (i+1) n/(n:ℝ)^(i+1) := by
    have a := hN₀ n hn
    rw [(maximoPi a.2).2 q hq,predictorPi a.2 a.1,mismaCuenta,sumaIcc,sub_add_eq_sub_sub]
  refine and_congr ⟨fun h => funext h,fun h z => congrFun h z⟩ (and_congr_right fun _ => ⟨fun h K hK => ?_,?_⟩)
  · obtain ⟨C,N,hC⟩ := h pi ⟨N₀,fun n hn => (maximoPi (hN₀ n hn).2).1⟩ K hK
    refine ⟨max C 0,max N N₀,le_max_right _ _,fun n hn hp => ?_⟩
    rw [← cambia n (le_of_max_le_right hn) (pi n) (maximoPi (hN₀ n (le_of_max_le_right hn)).2).1 K]
    exact (hC n (le_of_max_le_left hn)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · rintro h p ⟨M,hM⟩ K hK
    obtain ⟨C,N,_,hC⟩ := h K hK
    refine ⟨C,max N (max N₀ M),fun n hn => ?_⟩
    have b := (le_max_left N₀ M).trans (le_of_max_le_right hn)
    rw [cambia n b (p n) (hM n ((le_max_right N₀ M).trans (le_of_max_le_right hn))) K]
    exact hC n (le_of_max_le_left hn) (hN₀ n b).1

theorem finalK : Elemental.EnunciadoK := by
  obtain ⟨h1,⟨c,hc,hu⟩,u,v,_,h⟩ := RevisionMallas.articulo ReinasMalla.todoOrden
  obtain ⟨a,b,_⟩ := final
  exact ⟨a,b,c,(mismaSerie c).mpr hc,fun d hd => hu d ((mismaSerie d).mp hd),
    ⟨_,fun z => (h c hc z).1⟩,⟨_,fun z => (h c hc z).2⟩⟩

end
end Puente
#print axioms Puente.finalK
#print Elemental.EnunciadoK
#print Elemental.Serie
