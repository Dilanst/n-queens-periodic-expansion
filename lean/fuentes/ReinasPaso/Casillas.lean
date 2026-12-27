import ReinasPaso.CasillasMeta
import ReinasPaso.Historia

namespace ReinasPaso
open ReinasEstabilidad ReinasExistencia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n t : ℕ} {π : OrdenFila n} {z y : Posicion n} {c : Fin n}

theorem colocaLee : LeyColocaLee := by
  intro n π t h z c
  simp [coloca]

theorem filaDistinta (h : t < n) {i : Fin n} (hi : i ∈ filasRuta π t) :
    i ≠ π ⟨t,h⟩ := by
  rintro rfl
  simp [filasRuta] at hi

theorem filaSiguiente (π : OrdenFila n) (h : t < n) (i : Fin n) :
    i ∈ filasRuta π (t+1) ↔ i = π ⟨t,h⟩ ∨ i ∈ filasRuta π t := by
  constructor
  · intro hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (mem_filter.mp hi).2) with hj|hj
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,hj⟩)
    · have he : π.symm i = ⟨t,h⟩ := Fin.ext hj
      exact Or.inl ((π.apply_symm_apply i).symm.trans (congrArg π he))
  · rintro (rfl|hi)
    · simp [filasRuta]
    · exact filasIncluidas π (Nat.le_succ t) hi

/-- La nueva columna se comprueba sólo contra las filas antiguas. -/
theorem colocaHijo (h : t < n) (hz : ParcialLegal π t z) (hc : c ∈ columnas π t h z) :
    coloca π t h z c ∈ sigueHijos π t z := by
  have copia (i : Fin n) (hi : i ∈ filasRuta π t) : coloca π t h z c i = z i :=
    by rw [coloca,Function.update_of_ne (filaDistinta h hi)]
  have hp : restringe π t (coloca π t h z c) = z := by
    refine Eq.trans ?_ hz.1
    funext i
    by_cases hi : i ∈ filasRuta π t
    · simp only [restringe,if_pos hi,copia i hi]
    · simp only [restringe,if_neg hi]
  refine mem_filter.mpr ⟨memPleno.mpr ⟨?_,?_⟩,hp⟩
  · funext i
    by_cases hi : i ∈ filasRuta π (t+1)
    · simp only [restringe,if_pos hi]
    have hne : i ≠ π ⟨t,h⟩ := fun he => hi ((filaSiguiente π h i).mpr (Or.inl he))
    have hno : i ∉ filasRuta π t := fun hi' => hi (filasIncluidas π (Nat.le_succ t) hi')
    rw [restringe,if_neg hi,coloca,Function.update_of_ne hne]
    simpa only [restringe,if_neg hno] using congrFun hz.1 i
  · intro i hi j hj hij
    have libre := (mem_filter.mp hc).2
    rcases (filaSiguiente π h i).mp hi with rfl|hi
    · have ha := ((filaSiguiente π h j).mp hj).resolve_left hij.symm
      rw [colocaLee,copia j ha]
      exact libre j ha
    rcases (filaSiguiente π h j).mp hj with rfl|hj
    · rw [copia i hi,colocaLee]
      have hs (a b : ℕ) : distancia a b = distancia b a := Nat.add_comm _ _
      rw [hs i.val,hs (z i).val]
      exact ⟨(libre i hi).1.symm,(libre i hi).2⟩
    · rw [copia i hi,copia j hj]
      exact hz.2 i hi j hj hij

/-- El hijo determina la columna incluso cuando las posiciones usan un relleno canónico. -/
theorem leeHijo (h : t < n) (hy : y ∈ sigueHijos π t z) :
    y (π ⟨t,h⟩) ∈ columnas π t h z ∧ coloca π t h z (y (π ⟨t,h⟩)) = y := by
  obtain ⟨hl,he⟩ := mem_filter.mp hy
  have legal := memPleno.mp hl
  have copia (i : Fin n) (hi : i ≠ π ⟨t,h⟩) : y i = z i := by
    have e := congrFun he i
    by_cases ha : i ∈ filasRuta π t
    · simpa only [restringe,if_pos ha] using e
    have hb : i ∉ filasRuta π (t+1) := fun hb => ha (((filaSiguiente π h i).mp hb).resolve_left hi)
    have ee : restringe π (t+1) y i = restringe π t y i := by
      simp only [restringe,if_neg ha,if_neg hb]
    exact (congrFun legal.1 i).symm.trans (ee.trans e)
  constructor
  · refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi
    have hne := filaDistinta h hi
    rw [← copia i hne]
    exact legal.2 _ ((filaSiguiente π h _).mpr (Or.inl rfl)) i
      (filasIncluidas π (Nat.le_succ t) hi) hne.symm
  · funext i
    by_cases hi : i = π ⟨t,h⟩
    · rw [hi,colocaLee]
    · rw [coloca,Function.update_of_ne hi,copia i hi]

theorem casillasHijos : LeyCasillasHijos := by
  intro n π t h z hz
  ext y
  rw [mem_image]
  constructor
  · intro hy
    exact ⟨_,leeHijo h hy⟩
  · rintro ⟨c,hc,rfl⟩
    exact colocaHijo h hz hc

end
end ReinasPaso
