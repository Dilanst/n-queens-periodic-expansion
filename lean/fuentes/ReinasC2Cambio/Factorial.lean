import ReinasC2Radios.Traslado
import Mathlib.Data.Fintype.Perm

/-! Evaluación por palabras del polinomio de ajuste. -/
namespace ReinasC2Cambio.Factorial
open Finset ReinasC2Radios.Traslado ReinasC2Campo.Potencial
open ReinasEmpareja.Local (Sitio)
open ReinasInserta (diferenciaActiva)
open ReinasRetorno.Menores (ajuste)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

variable {s r : ℕ}

section Ordenaciones
variable {α : Type*} [DecidableEq α] {U : Finset α} {i : Fin r → α}

theorem sinRepetir (hi : univ.image i = U) (hU : U.card = r) :
    Function.Injective i := by
  have h : (univ.image i).card = (univ : Finset (Fin r)).card := by
    rw [hi, hU, card_univ, Fintype.card_fin]
  exact fun a b hab => (card_image_iff.mp h) (mem_univ a) (mem_univ b) hab

/-- Las palabras de longitud igual al tamaño de su imagen corresponden
a las biyecciones de las posiciones con esa imagen. -/
theorem ordenaciones [Fintype α] (hU : U.card = r) :
    (univ.filter (fun i : Fin r → α => univ.image i = U)).card = r.factorial := by
  calc
    _ = (univ : Finset (Fin r ≃ U)).card := by
      symm
      refine card_bij (fun e _ j => (e j).val) ?_ ?_ ?_
      · intro e _
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        ext x
        constructor
        · intro hx
          obtain ⟨j, _, rfl⟩ := mem_image.mp hx
          exact (e j).property
        · intro hx
          exact mem_image.mpr ⟨e.symm ⟨x,hx⟩, mem_univ _,
            congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
      · intro e _ d _ h
        exact Equiv.ext fun j => Subtype.ext (congrFun h j)
      · intro f hf
        have hi := (mem_filter.mp hf).2
        let g (j : Fin r) : U := ⟨f j, by
          rw [← hi]
          exact mem_image_of_mem f (mem_univ j)⟩
        have hg : Function.Injective g :=
          fun _ _ h => sinRepetir hi hU (congrArg Subtype.val h)
        have hs : Function.Surjective g := by
          intro y
          have hy : y.val ∈ univ.image f := by rw [hi]; exact y.property
          obtain ⟨j, _, hj⟩ := mem_image.mp hy
          exact ⟨j, Subtype.ext hj⟩
        exact ⟨Equiv.ofBijective g ⟨hg,hs⟩, mem_univ _, rfl⟩
    _ = _ := by
      have e : Fin r ≃ U := (Fintype.equivFinOfCardEq (by simpa using hU) : U ≃ Fin r).symm
      rw [card_univ, Fintype.card_equiv e, Fintype.card_fin]

end Ordenaciones

/-- La suma con imagen prescrita cancela exactamente el divisor factorial. -/
theorem fibra (x : Punto s) (r : ℕ) (U : Finset (Sitio s)) :
    (∑ i : Fin r → Sitio s with univ.image i = U,
      factorial s r i * ∏ j, x (i j)) =
    if 8*U.card ≤ s then
      if r = U.card then diferenciaActiva (ajuste s) U * ∏ a ∈ U, x a else 0
    else 0 := by
  by_cases h : U.card = r ∧ 8*r ≤ s
  · have hc : 8*U.card ≤ s := by rw [h.1]; exact h.2
    rw [if_pos hc, if_pos h.1.symm]
    calc
      _ = ∑ i : Fin r → Sitio s with univ.image i = U,
          diferenciaActiva (ajuste s) U / r.factorial * ∏ a ∈ U, x a := by
        refine sum_congr rfl ?_
        intro i hi
        have he := (mem_filter.mp hi).2
        have hp : (∏ a ∈ U, x a) = ∏ j, x (i j) := by
          rw [← he, prod_image (sinRepetir he h.1).injOn]
        simp only [factorial, he, if_pos h, hp]
      _ = _ := by
        have hf : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
        rw [sum_const, ordenaciones h.1, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hf]
  · have hz : (∑ i : Fin r → Sitio s with univ.image i = U,
        factorial s r i * ∏ j, x (i j)) = 0 := by
      refine sum_eq_zero ?_
      intro i hi
      simp only [factorial, (mem_filter.mp hi).2, if_neg h, zero_mul]
    rw [hz]
    split_ifs with hc hr
    · exact False.elim (h ⟨hr.symm, by rw [hr]; exact hc⟩)
    · rfl
    · rfl

/-- Válido en todo punto, incluido el término de grado cero. -/
theorem palabras (x : Punto s) :
    HasSum (fun r : ℕ => ∑ i : Fin r → Sitio s,
      factorial s r i * ∏ j, x (i j)) (interpola x) := by
  let w (U : Finset (Sitio s)) := diferenciaActiva (ajuste s) U * ∏ a ∈ U, x a
  have hs := hasSum_sum (s := univ.filter (fun U : Finset (Sitio s) => 8*U.card ≤ s))
    (f := fun U r => if r = U.card then w U else 0) (a := w)
    (fun U _ => hasSum_ite_eq U.card (w U))
  refine hs.congr_fun ?_
  intro r
  rw [← Finset.sum_fiberwise univ (fun i : Fin r → Sitio s => univ.image i), sum_filter]
  exact sum_congr rfl fun U _ => fibra x r U

end
end ReinasC2Cambio.Factorial
