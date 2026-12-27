import ReinasTrayecto.RutaMeta

namespace ReinasTrayecto
open ReinasPaso ReinasEstabilidad ReinasExistencia Finset ReinasMascara ReinasEnergia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem permite : LeyPermite := by
  intro n t π h z c
  have diagonal (i j k l : Fin n) :
      distancia i.val k.val = distancia j.val l.val ↔
        (idD i j).val = (idD k l).val ∨ (idA i j).val = (idA k l).val := by
    simp only [distancia,idD,idA]
    omega
  constructor
  · intro hc b hb
    refine mem_sdiff.mpr ⟨mem_range.mpr ?_,?_⟩
    · simp only [cuatro,mem_insert,mem_singleton] at hb
      omega
    intro hu
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hu
    obtain ⟨hne,hd⟩ := (mem_filter.mp hc).2 i hi
    rcases tipoComun (mem_inter.mpr ⟨hb,hi'⟩) with ⟨_,he⟩|⟨_,he⟩|⟨_,he⟩|⟨_,he⟩
    · exact filaDistinta h hi (Fin.ext he.symm)
    · exact hne (Fin.ext he)
    · exact hd ((diagonal _ _ _ _).mpr (Or.inl he))
    · exact hd ((diagonal _ _ _ _).mpr (Or.inr he))
  · intro hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    have separa (b : ℕ) (hb : b ∈ cuatro (π ⟨t,h⟩) c) (hi' : b ∈ cuatro i (z i)) :
        False := (mem_sdiff.mp (hs hb)).2 (mem_biUnion.mpr ⟨i,hi,hi'⟩)
    constructor
    · intro he
      exact separa (n+c.val) (by simp [cuatro]) (by rw [he]; simp [cuatro])
    · intro hd
      rcases (diagonal _ _ _ _).mp hd with he|he
      · exact separa (2*n + (idD (π ⟨t,h⟩) c).val)
          (by simp [cuatro]) (by rw [he]; simp [cuatro])
      · exact separa (4*n + (idA (π ⟨t,h⟩) c).val)
          (by simp [cuatro]) (by rw [he]; simp [cuatro])

theorem inserta : LeyInserta := by
  intro n t π h z c
  have filas : filasRuta π (t+1) = insert (π ⟨t,h⟩) (filasRuta π t) := by
    ext i
    rw [filaSiguiente π h,mem_insert]
  have copia : (filasRuta π t).biUnion (fun i => cuatro i (coloca π t h z c i)) =
      (filasRuta π t).biUnion (fun i => cuatro i (z i)) := by
    refine biUnion_congr rfl ?_
    intro i hi
    rw [coloca,Function.update_of_ne (filaDistinta h hi)]
  unfold libres
  rw [filas,biUnion_insert,colocaLee,copia,Finset.sdiff_union_distrib,
    Finset.sdiff_sdiff_left',Finset.inter_comm]

theorem ejesLibres : LeyEjesLibres := by
  intro n π t z
  have fila (i : Fin n) : i.val ∈ libres π t z ↔ i ∉ filasRuta π t := by
    constructor
    · intro hl hi
      exact (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨i,hi,by simp [cuatro]⟩)
    · intro hi
      refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
      intro hu
      obtain ⟨k,hk,hb⟩ := mem_biUnion.mp hu
      simp only [cuatro,mem_insert,mem_singleton] at hb
      have he : i = k := Fin.ext (by omega)
      exact hi (he.symm ▸ hk)
  have columna (c : Fin n) : n+c.val ∈ libres π t z ↔ c ∉ (filasRuta π t).image z := by
    constructor
    · intro hl hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨i,hi,by simp [cuatro]⟩)
    · intro hc
      refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
      intro hu
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hu
      simp only [cuatro,mem_insert,mem_singleton] at hb
      exact hc (mem_image.mpr ⟨i,hi,Fin.ext (by omega)⟩)
  ext j
  rw [mem_filter,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨hl,hj⟩
    by_cases h : j < n
    · exact Or.inl ⟨⟨j,h⟩,mem_compl.mpr ((fila ⟨j,h⟩).mp hl),rfl⟩
    let c : Fin n := ⟨j-n,by omega⟩
    have he : n+c.val = j := by dsimp [c]; omega
    exact Or.inr ⟨c,mem_compl.mpr ((columna c).mp (he.symm ▸ hl)),he⟩
  · rintro (⟨i,hi,rfl⟩|⟨c,hc,rfl⟩)
    · exact ⟨(fila i).mpr (mem_compl.mp hi),by omega⟩
    · exact ⟨(columna c).mpr (mem_compl.mp hc),by omega⟩

theorem filaViva : LeyFilaViva := by
  intro n t π h z
  have hi : π ⟨t,h⟩ ∉ filasRuta π t := fun hi => filaDistinta h hi rfl
  have hl : (π ⟨t,h⟩).val ∈ (libres π t z).filter (fun j => j < 2*n) := by
    rw [ejesLibres]
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,mem_compl.mpr hi,rfl⟩))
  exact (mem_filter.mp hl).1

end
end ReinasTrayecto
