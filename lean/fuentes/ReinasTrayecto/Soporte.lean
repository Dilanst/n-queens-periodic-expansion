import ReinasTrayecto.SoporteMeta
import ReinasTrayecto.Lista
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n m : ℕ} {L T : Finset ℕ} {S : Finset ℕ}
open ReinasEnergia

theorem filasOriginales (u v i : Fin n) : i.val ∈ cuatro u v ↔ i = u := by
  simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff]
  omega

theorem colOriginal (u v j : Fin n) : n+j.val ∈ cuatro u v ↔ j = v := by
  simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff]
  omega

theorem cuatroIgual {u v i j : Fin n} (h : cuatro u v = cuatro i j) : u = i ∧ v = j := by
  constructor
  · apply (filasOriginales _ _ _).mp
    rw [←h]; exact (filasOriginales _ _ _).mpr rfl
  · apply (colOriginal _ _ _).mp
    rw [←h]; exact (colOriginal _ _ _).mpr rfl

theorem memAtomo : S ∈ atomos n L ↔
    S ⊆ L ∧ ((∃ i j : Fin n, S = cuatro i j) ∨ (∃ k, 2*n ≤ k ∧ k < 6*n ∧ S = {k})) := by
  unfold atomos
  rw [mem_filter,mem_union,and_comm]
  apply and_congr_right
  intro _
  simp only [mem_image,mem_filter,mem_univ,true_and,mem_range,Prod.exists]
  exact or_congr
    ⟨fun ⟨i,j,h⟩ => ⟨i,j,h.symm⟩,fun ⟨i,j,h⟩ => ⟨i,j,h.symm⟩⟩
    ⟨fun ⟨k,⟨h,g⟩,e⟩ => ⟨k,g,h,e.symm⟩,fun ⟨k,g,h,e⟩ => ⟨k,⟨h,g⟩,e.symm⟩⟩

theorem celda (i j : Fin n) : cuatro i j ∈ atomos n L ↔ cuatro i j ⊆ L :=
  ⟨fun h => (memAtomo.mp h).1, fun h => memAtomo.mpr ⟨h,.inl ⟨i,j,rfl⟩⟩⟩

theorem original (n : ℕ) (L : Finset ℕ) (t : Ind n L) :
    (inc n L t).image (enumera L) = enumera (atomos n L) t := by
  rw [inc,reduce,enum_filtro L (fun i => i ∈ enumera (atomos n L) t)]
  have h := (memAtomo.mp (enum_mem (atomos n L) t)).1
  ext k; simp only [mem_filter]; exact ⟨And.right,fun hk => ⟨h hk,hk⟩⟩

theorem soporte : LeySoporte := by
  intro n L t
  have he := original n L t
  have hc := congrArg card he
  rw [card_image_of_injective _ (enum_iny L)] at hc
  refine ⟨he,?_⟩
  rw [hc]
  rcases (memAtomo.mp (enum_mem (atomos n L) t)).2 with ⟨i,j,e⟩ | ⟨k,_,_,e⟩
  · rw [e,cardCuatro]
    exact ⟨.inr rfl,⟨fun _ => ⟨i,j,rfl⟩,fun _ => rfl⟩⟩
  · rw [e,card_singleton]
    refine ⟨.inl rfl,⟨fun h => by omega,?_⟩⟩
    rintro ⟨i,j,h⟩
    rw [←card_singleton k,h,cardCuatro]

theorem reduce_mem {i : Ind n L} {j : Fin L.card} :
    j ∈ inc n L i ↔ enumera L j ∈ enumera (atomos n L) i := by simp [inc,reduce]

theorem igualPorImagen {α β : Type} [DecidableEq α] [DecidableEq β]
    {S T : Finset α} {f : α → β} (hf : Function.Injective f)
    (he : S.image f = T.image f) : S = T := by
  ext i
  constructor
  · intro hi
    have he' := mem_image_of_mem f hi
    rw [he] at he'
    obtain ⟨u,hu,hu'⟩ := mem_image.mp he'
    exact hf hu' ▸ hu
  · intro hi
    have he' := mem_image_of_mem f hi
    rw [←he] at he'
    obtain ⟨u,hu,hu'⟩ := mem_image.mp he'
    exact hf hu' ▸ hu

theorem disjImagen {α β : Type} [DecidableEq α] [DecidableEq β]
    {S T : Finset α} {f : α → β} (hf : Function.Injective f) :
    Disjoint (S.image f) (T.image f) ↔ Disjoint S T := by
  simp only [disjoint_left]
  constructor
  · exact fun h i hi hj => h (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
  · intro h i hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    exact h hu (hf he ▸ hv)

theorem conservadas (i e : Ind n L) :
    i ∈ (retirados (inc n L) e)ᶜ ↔
      enumera (atomos n L) i ∈ atomos n (L \ enumera (atomos n L) e) := by
  have h := memAtomo.mp (enum_mem (atomos n L) i)
  rw [memAtomo,and_iff_left h.2]
  have hd : Disjoint (inc n L i) (inc n L e) ↔
      Disjoint (enumera (atomos n L) i) (enumera (atomos n L) e) := by
    rw [←disjImagen (enum_iny L),original,original]
  simp only [retirados,mem_compl,mem_filter,mem_univ,true_and,not_not,hd]
  rw [disjoint_left]
  exact ⟨fun h' _ hx => mem_sdiff.mpr ⟨h.1 hx,h' hx⟩,fun h' _ hx => (mem_sdiff.mp (h' hx)).2⟩

theorem conservaSub {n : ℕ} (h : T ⊆ L) : atomos n T ⊆ atomos n L := by
  intro i hi
  exact memAtomo.mpr ⟨(memAtomo.mp hi).1.trans h,(memAtomo.mp hi).2⟩

end
end ReinasTrayecto
