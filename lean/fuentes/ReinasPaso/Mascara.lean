import ReinasPaso.MascaraMeta

namespace ReinasPaso
open ReinasEstabilidad ReinasExistencia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I : Finset (Fin n)} {z : Posicion n}

/-- Al recortar una permutación se eliminan exactamente las columnas que ocupa I. -/
theorem complementoMascara (x : OrdenFila n) (hx : ∀ i ∈ I, x i = z i) (i : Fin n) :
    i ∈ Iᶜ ↔ x i ∈ (I.image z)ᶜ := by
  rw [mem_compl,mem_compl]
  apply not_congr
  constructor
  · exact fun hi => mem_image.mpr ⟨i,hi,(hx i hi).symm⟩
  · intro hi
    obtain ⟨j,hj,he⟩ := mem_image.mp hi
    exact x.injective ((hx j hj).trans he) ▸ hj

def recortaMascara (x : OrdenFila n) (hx : ∀ i ∈ I, x i = z i) : Relleno I z :=
  Equiv.subtypeEquiv x (complementoMascara x hx)

theorem recortaSinAtaques (x : OrdenFila n) (hx : ∀ i ∈ I, x i = z i) (hl : Legal x) :
    SinAtaques I z (recortaMascara x hx) := by
  constructor
  · intro i j hj
    rw [← hx j hj]
    exact hl i.val j (fun he => mem_compl.mp i.property (he.symm ▸ hj))
  · intro i j hij
    exact hl i.val j.val (fun he => hij (Subtype.ext he))

/-- La unión del prefijo y el relleno se hace antes de comprobar las diagonales. -/
def uneMascara (f : Relleno I z) : Posicion n :=
  fun i => if hi : i ∈ I then z i else (f ⟨i,mem_compl.mpr hi⟩).val

theorem uneInyectiva (hz : LegalEn I z) (f : Relleno I z) :
    Function.Injective (uneMascara f) := by
  intro i j he
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp only [uneMascara,dif_pos hi,dif_pos hj] at he
    exact Classical.byContradiction fun h => (hz i hi j hj h).1 he
  · simp only [uneMascara,dif_pos hi,dif_neg hj] at he
    exact False.elim (mem_compl.mp (f ⟨j,mem_compl.mpr hj⟩).property
      (mem_image.mpr ⟨i,hi,he⟩))
  · simp only [uneMascara,dif_neg hi,dif_pos hj] at he
    exact False.elim (mem_compl.mp (f ⟨i,mem_compl.mpr hi⟩).property
      (mem_image.mpr ⟨j,hj,he.symm⟩))
  · simp only [uneMascara,dif_neg hi,dif_neg hj] at he
    have e : (⟨i,mem_compl.mpr hi⟩ : FilaLibre I) = ⟨j,mem_compl.mpr hj⟩ :=
      f.injective (Subtype.ext he)
    exact congrArg Subtype.val e

def ampliaMascara (hz : LegalEn I z) (f : Relleno I z) : OrdenFila n :=
  Equiv.ofBijective (uneMascara f) (Finite.injective_iff_bijective.mp (uneInyectiva hz f))

theorem ampliaFija (hz : LegalEn I z) (f : Relleno I z) (i : Fin n) (hi : i ∈ I) :
    ampliaMascara hz f i = z i := by
  change uneMascara f i = _
  rw [uneMascara,dif_pos hi]

theorem ampliaLibre (hz : LegalEn I z) (f : Relleno I z) (i : Fin n) (hi : i ∉ I) :
    ampliaMascara hz f i = (f ⟨i,mem_compl.mpr hi⟩).val := by
  change uneMascara f i = _
  rw [uneMascara,dif_neg hi]

theorem ampliaLegal (hz : LegalEn I z) {f : Relleno I z} (hf : SinAtaques I z f) :
    Legal (ampliaMascara hz f) := by
  intro i j hij
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · rw [ampliaFija hz f i hi,ampliaFija hz f j hj]
    exact (hz i hi j hj hij).2
  · rw [ampliaFija hz f i hi,ampliaLibre hz f j hj]
    have hs (a b : ℕ) : distancia a b = distancia b a := Nat.add_comm _ _
    rw [hs i.val j.val, hs (z i).val]
    exact hf.1 ⟨j,mem_compl.mpr hj⟩ i hi
  · rw [ampliaLibre hz f i hi,ampliaFija hz f j hj]
    exact hf.1 ⟨i,mem_compl.mpr hi⟩ j hj
  · rw [ampliaLibre hz f i hi,ampliaLibre hz f j hj]
    exact hf.2 ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩
      (fun he => hij (congrArg Subtype.val he))

theorem ampliaRecorta (hz : LegalEn I z) (x : OrdenFila n) (hx : ∀ i ∈ I, x i = z i) :
    ampliaMascara hz (recortaMascara x hx) = x := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ I
  · exact (ampliaFija hz _ i hi).trans (hx i hi).symm
  · exact ampliaLibre hz _ i hi

theorem recortaAmplia (hz : LegalEn I z) (f : Relleno I z) :
    recortaMascara (ampliaMascara hz f) (ampliaFija hz f) = f := by
  apply Equiv.ext
  intro i
  exact Subtype.ext (ampliaLibre hz f i.val (mem_compl.mp i.property))

theorem terminanMascara : LeyMascara := by
  intro n I z hz
  unfold terminan cuentaResidual
  refine congrArg (Nat.cast : ℕ → ℝ) ?_
  refine card_bij' (fun x hx => recortaMascara (I := I) (z := z) x (mem_filter.mp hx).2)
    (fun f _ => ampliaMascara hz f) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,recortaSinAtaques x _ (mem_filter.mp (mem_filter.mp hx).1).2⟩
  · intro f hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ampliaLegal hz (mem_filter.mp hf).2⟩,
      ampliaFija hz f⟩
  · intro x hx
    exact ampliaRecorta hz x (mem_filter.mp hx).2
  · intro f _
    exact recortaAmplia hz f

theorem factorialResidual : LeyFactorialResidual := by
  intro n I z hz
  have hi : Set.InjOn z (↑I : Set (Fin n)) := by
    intro i hi j hj he
    exact Classical.byContradiction fun h => (hz i hi j hj h).1 he
  have ht : Fintype.card (FilaLibre I) = n - I.card := by
    rw [Fintype.card_coe (Iᶜ),card_compl,Fintype.card_fin]
  have he : Fintype.card (FilaLibre I) = Fintype.card (ColumnaLibre I z) := by
    rw [ht,Fintype.card_coe ((I.image z)ᶜ),card_compl,Fintype.card_fin,card_image_of_injOn hi]
  have eq : Fintype.card (Relleno I z) = Nat.factorial (n - I.card) :=
    (Fintype.card_equiv (Fintype.equivOfCardEq he)).trans (congrArg Nat.factorial ht)
  refine ⟨eq,?_⟩
  rw [terminanMascara hz,cuentaResidual,← eq]
  exact_mod_cast card_le_univ (residuales I z)

theorem positivaResidual : LeyPositivaResidual := by
  intro n I z hz
  rw [terminanMascara hz,cuentaResidual,Nat.cast_pos,card_pos]
  simp [Finset.Nonempty,residuales]

end
end ReinasPaso
