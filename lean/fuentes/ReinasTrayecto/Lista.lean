import ReinasTrayecto.ListaMeta

namespace ReinasTrayecto
open Finset

theorem enum_iny : LeyEnumIny := by
  intro α _ S i j hij
  exact S.equivFin.symm.injective (Subtype.ext hij)

theorem enum_mem : LeyEnumMem := by
  intro α _ S i
  exact (S.equivFin.symm i).property

theorem enum_ex : LeyEnumEx := by
  intro α _ S x hx
  refine ⟨S.equivFin ⟨x, hx⟩, ?_⟩
  exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x, hx⟩)

theorem enum_im : LeyEnumIm := by
  intro α _ S
  apply Finset.ext
  intro x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact enum_mem S i
  · intro hx
    obtain ⟨i, hi⟩ := enum_ex hx
    exact ⟨i, mem_univ i, hi⟩

theorem enum_filtro : LeyEnumFiltro := by
  intro α _ S p _
  rw [← Finset.filter_image, enum_im S]

theorem subenum : LeySubenum := by
  intro α _ S T h
  let f : Fin T.card → Fin S.card := fun i => S.equivFin ⟨enumera T i, h (enum_mem T i)⟩
  have hf (i : Fin T.card) : enumera S (f i) = enumera T i :=
    congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨enumera T i, h (enum_mem T i)⟩)
  refine ⟨f, ?_, hf⟩
  intro i j hij
  exact enum_iny T ((hf i).symm.trans ((congrArg (enumera S) hij).trans (hf j)))

end ReinasTrayecto
