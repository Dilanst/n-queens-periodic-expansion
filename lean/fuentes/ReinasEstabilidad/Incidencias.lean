import ReinasEstabilidad.ComparacionMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

variable {α : Type} {m : ℕ}

theorem visita (s : Finset α) (f : α → Fin m) (v : Fin m → ℝ)
    (h : Set.InjOn f ↑s) : (∑ u ∈ s, |v (f u)|) ≤ ∑ k, |v k| := by
  have h' : (∑ k ∈ s.image f, |v k|) ≤ ∑ k, |v k| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [sum_image h] at h'
  exact h'

theorem visitaTres (s : Finset α) (f g h : α → ℝ) :
    (∑ u ∈ s, |f u + g u + h u|) ≤
      (∑ u ∈ s, |f u|) + (∑ u ∈ s, |g u|) + ∑ u ∈ s, |h u| := by
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun _ _ => (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem fueraFila (t : Tabla n) (i : Fin n) :
    (∑ j, |z t i j - t.r i|) ≤ norma t := by
  have h := visitaTres univ t.c (fun j => t.d (idD i j)) (fun j => t.a (idA i j))
  have he (j : Fin n) : z t i j - t.r i = t.c j + t.d (idD i j) + t.a (idA i j) := by
    unfold z;ring
  simp only [he]
  refine h.trans ?_
  unfold norma
  exact add_le_add (add_le_add (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => abs_nonneg _)) (visita univ _ _ (intInyD i).injOn))
    (visita univ _ _ (intInyA i).injOn)

theorem enFibra {F : Eti n} {k : Fin (2*n)} {u : Fin n × Fin n} (hu : u ∈ sitio F k) :
    F u.1 u.2 = k := (mem_filter.mp hu).2

theorem sinRepetir (F G : Eti n)
    (h : (F = idD ∧ G = idA) ∨ (F = idA ∧ G = idD)) (k : Fin (2*n)) :
    Set.InjOn (fun u : Fin n × Fin n => u.1) ↑(sitio F k) ∧ Set.InjOn (fun u : Fin n × Fin n => u.2) ↑(sitio F k) ∧
     Set.InjOn (fun u : Fin n × Fin n => G u.1 u.2) ↑(sitio F k) := by
  have h₁ : ∀ i, Function.Injective (F i) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact intInyD
    · exact intInyA
  have h₂ : ∀ j, Function.Injective (fun i => F i j) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact intInyDc
    · exact intInyAc
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy he
    change i = i' at he
    subst i'
    exact Prod.ext rfl (h₁ i ((enFibra hx).trans (enFibra hy).symm))
  · rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy he
    change j = j' at he
    subst j'
    exact Prod.ext (h₂ j ((enFibra hx).trans (enFibra hy).symm)) rfl
  · rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy he
    change G i j = G i' j' at he
    have hf : F i j = F i' j' := (enFibra hx).trans (enFibra hy).symm
    have hfv := congrArg Fin.val hf
    have hgv := congrArg Fin.val he
    apply Prod.ext
    · change i = i'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [idD,idA] at hfv hgv <;> exact Fin.ext (by omega)
    · change j = j'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp only [idD,idA] at hfv hgv <;> exact Fin.ext (by omega)

theorem fueraOblicua (t : Tabla n) (F G : Eti n) (v w : Fin (2*n) → ℝ)
    (h : (F = idD ∧ G = idA ∧ v = t.d ∧ w = t.a) ∨
         (F = idA ∧ G = idD ∧ v = t.a ∧ w = t.d)) (k : Fin (2*n)) :
    (∑ u ∈ sitio F k, |z t u.1 u.2 - v k|) ≤ norma t := by
  have h' : (F = idD ∧ G = idA) ∨ (F = idA ∧ G = idD) :=
    h.imp (fun b => ⟨b.1,b.2.1⟩) (fun b => ⟨b.1,b.2.1⟩)
  obtain ⟨hi,hj,hg⟩ := sinRepetir F G h' k
  have e : (∑ u ∈ sitio F k, |z t u.1 u.2 - v k|) =
      ∑ u ∈ sitio F k, |t.r u.1 + t.c u.2 + w (G u.1 u.2)| := by
    refine sum_congr rfl fun u hu => ?_
    have hk := enFibra hu
    rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> rw [z,hk] <;> congr 1 <;> ring
  rw [e]
  refine (visitaTres (sitio F k) (fun u => t.r u.1)
    (fun u => t.c u.2) (fun u => w (G u.1 u.2))).trans ?_
  refine (add_le_add (add_le_add (visita _ _ t.r hi)
    (visita _ _ t.c hj)) (visita _ _ w hg)).trans ?_
  unfold norma
  rcases h with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩
  · exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)) le_rfl
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem fibraSitio (x : Tabla n) (F : Eti n) (k : Fin (2*n)) :
    fibra x F k = ∑ u ∈ sitio F k, p x u.1 u.2 := by
  simp only [ReinasEquilibrio.fibra,sitio,sum_filter,Fintype.sum_prod_type]

end
end ReinasEstabilidad
