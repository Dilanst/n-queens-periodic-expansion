import ReinasTrayecto.Soporte
import ReinasTrayecto.Ruta
import ReinasTrayecto.Transporte
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t : ℕ} {L : Finset ℕ}

theorem cara : LeyCara := by
  intro n L e I J he
  let T := L \ enumera (atomos n L) e
  have hT : T ⊆ L := sdiff_subset
  obtain ⟨g,hg,eg⟩ := subenum hT
  obtain ⟨f,hf,ef⟩ := subenum (conservaSub (n:=n) hT)
  have hI : univ.image f = I := by
    ext i
    change i ∈ univ.image f ↔ i ∈ (retirados (inc n L) e)ᶜ
    rw [conservadas]
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [ef]
      exact enum_mem _ _
    · intro hi
      obtain ⟨j,hj⟩ := enum_ex hi
      exact mem_image.mpr ⟨j,mem_univ _,enum_iny _ ((ef j).trans hj)⟩
  have hJ : univ.image g = J := by
    ext j
    change j ∈ univ.image g ↔ j ∈ (inc n L e)ᶜ
    rw [mem_compl,reduce_mem]
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      rw [eg]
      exact (mem_sdiff.mp (enum_mem T i)).2
    · intro hne
      obtain ⟨i,hi⟩ := enum_ex (show enumera L j ∈ T from mem_sdiff.mpr ⟨enum_mem L j,hne⟩)
      exact mem_image.mpr ⟨i,mem_univ _,enum_iny _ ((eg i).trans hi)⟩
  apply transporte (b:=inc n T) hf hg hI hJ _ he
  intro i
  apply igualPorImagen (enum_iny L)
  have ec : enumera L ∘ g = enumera T := funext eg
  rw [image_image,ec,original,original,ef]

theorem caben (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    vivas π t z ⊆ range (6*n) := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1

theorem seis (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    (vivas π t z).card ≤ 6*n := (card_le_card (caben π t z)).trans (card_range _).le

theorem restaCero (u v : Fin n) {j : ℕ} (hj : j ∈ cuatro u v) :
    j ∉ ({2*n,4*n} : Finset ℕ) := by
  simp only [cuatro,ReinasEnergia.idD,ReinasEnergia.idA,mem_insert,mem_singleton] at *
  omega

theorem permiteViva : LeyPermiteViva := by
  intro n t π h z c
  rw [permite π h z c,celda]
  exact ⟨fun H j hj => mem_sdiff.mpr ⟨H hj,restaCero _ _ hj⟩,fun H _ hj => (mem_sdiff.mp (H hj)).1⟩

theorem activa (π : OrdenFila n) (h : t < n) (z : Posicion n) :
    (π ⟨t,h⟩).val ∈ vivas π t z := by
  refine mem_sdiff.mpr ⟨filaViva π h z,?_⟩
  simp only [mem_insert,mem_singleton]; omega

theorem atomoFila {i : Fin n} {S : Finset ℕ} (hS : S ∈ atomos n L)
    (hi : i.val ∈ S) : ∃ j, S = cuatro i j := by
  rcases (memAtomo.mp hS).2 with ⟨r,c,hr⟩|⟨k,hk,_,hk'⟩
  · rw [hr,filasOriginales] at hi
    exact ⟨c,by rw [hi,hr]⟩
  · rw [hk',mem_singleton] at hi; omega

theorem rama : LeyRama := by
  intro n t π h z L hne
  obtain ⟨j,hj⟩ := enum_ex (activa π h z)
  have sel (k : Fin n) : ∃ i : Ind n L, k ∈ columnas π t h z →
      enumera (atomos n L) i = cuatro (π ⟨t,h⟩) k := by
    by_cases hk : k ∈ columnas π t h z
    · obtain ⟨i,hi⟩ := enum_ex ((permiteViva π h z k).mp hk)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨Classical.choice hne,fun hk' => (hk hk').elim⟩
  choose e he using sel
  refine ⟨j,e,?_,?_,?_⟩
  · intro k hk u hu hku
    exact (cuatroIgual (((he k hk).symm.trans (congrArg (enumera (atomos n L)) hku)).trans (he u hu))).2
  · ext i
    simp only [mem_filter,mem_univ,true_and,reduce_mem]
    change enumera L j = _ at hj
    rw [hj]
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      rw [he k hk,filasOriginales]
      <;> rfl
    · intro hi
      obtain ⟨k,hk⟩ := atomoFila (enum_mem (atomos n L) i) hi
      have hc : k ∈ columnas π t h z := by
        rw [permiteViva,←hk]
        exact enum_mem _ i
      exact mem_image.mpr ⟨k,hc,enum_iny _ ((he k hc).trans hk.symm)⟩
  · intro k hk
    refine ⟨(soporte n L _).2.2.mpr ⟨_,_,he k hk⟩,he k hk,?_⟩
    rw [he k hk]
    dsimp only [L,vivas]
    rw [inserta]
    ext i; simp only [mem_sdiff]; tauto

end
end ReinasTrayecto
