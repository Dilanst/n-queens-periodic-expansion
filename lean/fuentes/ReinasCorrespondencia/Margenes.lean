import ReinasCorrespondencia.Planos

namespace ReinasCorrespondencia
open Finset ReinasInserta ReinasExtraccion
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {U A : Atomos} {L R C : Finset ℕ} {s k : ℕ}

theorem precioEspejo (R C : Finset ℕ) (s : ℕ) (e : Finset ℕ) :
    precioOrigen R C s e = precioOrigen C R s e := by
  have hp : parOrigen R C e ↔ parOrigen C R e := by
    constructor <;> rintro ⟨i,hi,j,hj,h⟩ <;> exact ⟨j,hj,i,hi,h.trans (pair_comm _ _)⟩
  have hv : vacOrigen R C e ↔ vacOrigen C R e := by
    constructor <;> rintro ⟨i,hi,hj,h⟩ <;> exact ⟨i,hj,hi,h⟩
  simp only [precioOrigen,hp,hv]

theorem sumaDeEje (hd : Disjoint R C) (hk : k ∈ R) (s : ℕ)
    (ht : ∀ j ∈ C, ({k,j} : Finset ℕ) ∈ U) :
    (∑ e ∈ U.filter (fun e => k ∈ e), precioOrigen R C s e) = (C.card:ℝ) * (s:ℝ)⁻¹ := by
  let f := fun j => ({k,j} : Finset ℕ)
  have hn (j) (hj : j ∈ C) : j ≠ k := fun h => disjoint_left.mp hd hk (h ▸ hj)
  have hi : Set.InjOn f (↑C : Set ℕ) := by
    intro i hi j _ he
    have he' : i ∈ f j := he ▸ (show i ∈ f i from mem_insert_of_mem (mem_singleton_self i))
    exact mem_singleton.mp ((mem_insert.mp he').resolve_left (hn i hi))
  have hs : C.image f ⊆ U.filter (fun e => k ∈ e) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨ht j hj,mem_insert_self _ _⟩
  have hz (e) (he : e ∈ U.filter (fun e => k ∈ e)) (hm : e ∉ C.image f) :
      precioOrigen R C s e = 0 := by
    have hk' := (mem_filter.mp he).2
    by_contra h
    rcases precioNoCero h with ⟨i,_,j,hj,rfl⟩|⟨v,hv,_,rfl⟩
    · have hi' := (mem_insert.mp hk').resolve_right (fun h => hn j hj (mem_singleton.mp h).symm)
      exact hm (mem_image.mpr ⟨j,hj,by dsimp [f]; rw [hi']⟩)
    · exact hv ((mem_singleton.mp hk') ▸ hk)
  rw [← sum_subset hs hz,sum_image hi]
  calc
    _ = ∑ _j ∈ C, (s:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro j hj
      have hp : parOrigen R C (f j) := ⟨k,hk,j,hj,rfl⟩
      rw [precioOrigen, if_pos hp]
    _ = _ := by simp

theorem sumaDeOblicua (hk : k ∉ R) (hc : k ∉ C) (s : ℕ)
    (hv : ({k} : Finset ℕ) ∈ U) :
    (∑ e ∈ U.filter (fun e => k ∈ e), precioOrigen R C s e) = 1 := by
  have hn (e) (he : k ∈ e) : ¬ parOrigen R C e := by
    rintro ⟨i,hi,j,hj,rfl⟩
    rcases mem_insert.mp he with rfl|h
    · exact hk hi
    · exact hc ((mem_singleton.mp h).symm ▸ hj)
  have h₁ : ({k} : Finset ℕ) ∈ U.filter (fun e => k ∈ e) :=
    mem_filter.mpr ⟨hv,mem_singleton_self _⟩
  rw [sum_eq_single_of_mem {k} h₁]
  · have h₂ : vacOrigen R C {k} := ⟨k,hk,hc,rfl⟩
    rw [precioOrigen,if_neg (hn _ (mem_singleton_self _)),if_pos h₂]
  intro e he h
  have he' := (mem_filter.mp he).2
  by_contra h'
  obtain ⟨v,_,_,rfl⟩ := (precioNoCero h').resolve_left (hn e he')
  exact h (by rw [mem_singleton.mp he'])

theorem margenOrigen (H : FondoAxial U L R C s) (hk : k ∈ L) :
    (∑ e ∈ U.filter (fun e => k ∈ e), precioOrigen R C s e) = 1 := by
  by_cases hr : k ∈ R
  · have hs : 0 < s := H.nr ▸ card_pos.mpr (show R.Nonempty from ⟨k,hr⟩)
    rw [sumaDeEje H.separa hr s (H.pares k hr),H.nc,mul_inv_cancel₀ (by positivity)]
  by_cases hc : k ∈ C
  · have hs : 0 < s := H.nc ▸ card_pos.mpr (show C.Nonempty from ⟨k,hc⟩)
    have ht : ∀ i ∈ R, ({k,i} : Finset ℕ) ∈ U := by
      intro i hi
      rw [pair_comm]; exact H.pares i hi k hc
    rw [sum_congr rfl (fun e _ => precioEspejo R C s e),
      sumaDeEje H.separa.symm hc s ht,H.nr,mul_inv_cancel₀ (by positivity)]
  exact sumaDeOblicua hr hc s (H.vac k hk hr hc)

/-- El margen es exactamente uno en todo el plano complejo para el
segmento del padre, si la masa de destino tiene el mismo margen. -/
theorem margenSegmento (H : FondoAxial U L R C s) (hk : k ∈ L)
    (ha : A ⊆ U) (p : Finset ℕ → ℝ)
    (hp : (∑ e ∈ A.filter (fun e => k ∈ e), p e) = 1) (x : ℂ) :
    (∑ e ∈ U.filter (fun e => k ∈ e), ((1-x) * (precioOrigen R C s e : ℂ) +
      x * (if e ∈ A then (p e : ℂ) else 0))) = 1 := by
  have hx : (U.filter (fun e => k ∈ e)).filter (fun e => e ∈ A) =
      A.filter (fun e => k ∈ e) := by
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha h.1,h.2⟩,h.1⟩⟩
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,hx,← Complex.ofReal_sum,
    ← Complex.ofReal_sum,margenOrigen H hk,hp,Complex.ofReal_one]
  ring

/-- La misma geometría en la hija. Antes de equilibrar, la pérdida es
la suma con signo de las incidencias que tocan las líneas retiradas. -/
theorem perdidaEnHija (U : Atomos) (L d : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℂ) :
    (∑ e ∈ ramaFila U (L \ d) k, f e) +
      (∑ e ∈ (ramaFila U L k).filter (fun e => ¬ Disjoint e d), f e) =
      ∑ e ∈ ramaFila U L k, f e := by
  have he : ramaFila U (L \ d) k =
      (ramaFila U L k).filter (fun e => Disjoint e d) := by
    ext e
    simp only [ramaFila,fibrasFila,mem_filter,subset_sdiff]
    tauto
  rw [he]
  exact sum_filter_add_sum_filter_not _ _ _

end
end ReinasCorrespondencia
