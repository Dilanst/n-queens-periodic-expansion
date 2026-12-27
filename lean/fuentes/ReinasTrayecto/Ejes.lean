import ReinasTrayecto.EjesMeta
import ReinasTrayecto.Rama
namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t m : ℕ} {L : Finset ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n}

theorem numera {S : Finset (Fin n)} (h : S.card = m) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧ univ.image f = S := by
  subst m
  exact ⟨enumera S,enum_iny S,enum_im S⟩

theorem dosEjes : LeyNumerados := by
  intro n t π z ht hz
  have hi : Set.InjOn z ↑(filasRuta π t) := by
    intro i h j g e
    exact Classical.byContradiction fun hne => (hz.2 i h j g hne).1 e
  obtain ⟨R,hR,eR⟩ := numera (show ((filasRuta π t)ᶜ).card = n-t by
    rw [card_compl,Fintype.card_fin,tarjetaRuta π ht])
  obtain ⟨G,hG,eG⟩ := numera (show (((filasRuta π t).image z)ᶜ).card = n-t by
    rw [card_compl,Fintype.card_fin,card_image_of_injOn hi,tarjetaRuta π ht])
  exact ⟨R,G,hR,hG,eR,eG⟩

theorem dosFamilias (h : numerados π t z R G) (x : ℕ) :
    (x ∈ vivas π t z ∧ x < 2*n) ↔
      (∃ i, (R i).val = x) ∨ (∃ j, n+(G j).val = x) := by
  have he := ejesLibres π t z
  rw [←h.2.2.1,←h.2.2.2,image_image,image_image] at he
  have hv : (x ∈ vivas π t z ∧ x < 2*n) ↔ x ∈ (libres π t z).filter (fun j => j < 2*n) := by
    simp only [vivas,mem_sdiff,mem_insert,mem_singleton,mem_filter]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,by have := e.2; omega⟩,e.2⟩⟩
  rw [hv,he]
  simp [Function.comp]

theorem clasifica (h : numerados π t z R G) (u : Ind n (vivas π t z)) :
    (∃ i j, enumera (atomos n (vivas π t z)) u = cuatro (R i) (G j)) ∨
    (∃ k, 2*n ≤ k ∧ enumera (atomos n (vivas π t z)) u = {k}) := by
  obtain ⟨hL,hS⟩ := memAtomo.mp (enum_mem (atomos n (vivas π t z)) u)
  rcases hS with ⟨r,g,e⟩|⟨k,hk,_,e⟩
  · left
    rw [e] at hL
    obtain ⟨i,hi⟩|⟨i,hi⟩ := (dosFamilias h r.val).mp
      ⟨hL ((filasOriginales _ _ _).mpr rfl),by omega⟩
    · obtain ⟨j,hj⟩|⟨j,hj⟩ := (dosFamilias h (n+g.val)).mp
        ⟨hL ((colOriginal _ _ _).mpr rfl),by omega⟩
      · omega
      · exact ⟨i,j,by rw [Fin.ext hi,Fin.ext (Nat.add_left_cancel hj),e]⟩
    · omega
  · exact .inr ⟨k,hk,e⟩

theorem axial : LeyAxialReal := by
  intro n m L R G ρ h q
  funext i j
  unfold axialReal axialDe
  split
  next hc =>
    obtain ⟨u,hu⟩ := enum_ex ((celda _ _).mpr hc)
    rw [sum_eq_single u]
    · rw [if_pos ((h u i j).mpr hu)]
      exact congrArg q hu
    · intro v _ hv
      exact if_neg fun e => hv (enum_iny _ (((h v i j).mp e).trans hu.symm))
    · exact fun hn => (hn (mem_univ _)).elim
  next hc =>
    apply sum_eq_zero
    intro u _
    apply if_neg
    intro he
    exact hc ((celda _ _).mp (((h u i j).mp he) ▸ enum_mem _ u))

theorem nombra (h : numerados π t z R G) :
    ∃ ρ : Ind n (vivas π t z) → Option (Fin (n-t) × Fin (n-t)),
      (∀ u i j, ρ u = some (i,j) ↔ enumera (atomos n (vivas π t z)) u = cuatro (R i) (G j)) ∧
      ∀ u, ρ u = none → ∃ k, 2*n ≤ k ∧ enumera (atomos n (vivas π t z)) u = {k} := by
  let S := enumera (atomos n (vivas π t z))
  have hp (u : Ind n (vivas π t z)) :
      ∃ v : Option (Fin (n-t) × Fin (n-t)),
        (∀ i j, v = some (i,j) ↔ S u = cuatro (R i) (G j)) ∧
        (v = none → ∃ k, 2*n ≤ k ∧ S u = {k}) := by
    rcases clasifica h u with ⟨x,y,e⟩|⟨k,hk,e⟩
    · refine ⟨some (x,y),?_,by simp⟩
      intro i j
      change S u = _ at e
      rw [e]
      exact ⟨fun he => by cases he; rfl,fun he => by
        obtain ⟨hi,hj⟩ := cuatroIgual he
        rw [h.1 hi,h.2.1 hj]⟩
    · refine ⟨none,?_,fun _ => ⟨k,hk,e⟩⟩
      intro i j
      refine ⟨by simp,fun ht => ?_⟩
      have hh := congrArg card (e.symm.trans ht)
      rw [card_singleton,cardCuatro] at hh
      omega
  choose ρ hρ using hp
  exact ⟨ρ,fun u => (hρ u).1,fun u => (hρ u).2⟩

theorem oblicua {j : Fin L.card} :
    j ∈ oblicuas n L ↔ 2*n ≤ enumera L j := by simp [oblicuas]

theorem soloEje {j : Fin L.card} :
    j ∈ (oblicuas n L)ᶜ ↔ enumera L j < 2*n := by rw [mem_compl,oblicua,not_le]

theorem formaEjes (h : numerados π t z R G) :
    let L := vivas π t z
    ∃ F H : Fin (n-t) → Fin L.card,
      (∀ i, enumera L (F i) = (R i).val) ∧ (∀ i, enumera L (H i) = n+(G i).val) := by
  intro L
  have h1 (i) : (R i).val ∈ L := ((dosFamilias h _).mpr (.inl ⟨i,rfl⟩)).1
  have h2 (i) : n+(G i).val ∈ L := ((dosFamilias h _).mpr (.inr ⟨i,rfl⟩)).1
  choose F hf using fun i => enum_ex (h1 i)
  choose H hh using fun i => enum_ex (h2 i)
  exact ⟨F,H,hf,hh⟩

theorem padreReal : LeyPadreReal := by
  intro n t π z q C b c γ ht hz hb h L
  refine ⟨hb,fun i => (soporte n L i).2.1,?_,fun i => h.pos _ (enum_mem _ i),?_,?_,?_,?_,?_⟩
  · refine ⟨enumera L,enum_iny _,?_,?_⟩
    · intro i
      rw [original]
      rcases (soporte n L i).2.1 with h1|h4
      · exact .inl (by omega)
      · exact .inr ((soporte n L i).2.2.mp h4)
    · intro t u i j et eu
      rw [original] at et eu
      exact enum_iny _ (et.trans eu.symm)
  · intro j _
    have hj := h.eq _ (enum_mem L j)
    change (∑ S ∈ (atomos n L).filter (fun S => enumera L j ∈ S), q S) = 1 at hj
    rw [←enum_filtro (atomos n L) (fun S => enumera L j ∈ S),
        sum_image (enum_iny _).injOn] at hj
    simpa only [reduce_mem,etiquetaReal,Function.comp_apply] using hj
  · intro u hu
    obtain ⟨i,j,he⟩ := (soporte n L u).2.2.mp hu
    change q (enumera (atomos n L) u) ≤ _
    rw [he]
    have hS := enum_mem (atomos n L) u
    rw [he] at hS
    exact h.dif i j ((celda i j).mp hS)
  · intro j hj
    have hge := oblicua.mp hj
    have hj' := enum_mem L j
    have hlt : enumera L j < 6*n := mem_range.mp (caben π t z hj')
    obtain ⟨i,hi⟩ := enum_ex (show {enumera L j} ∈ atomos n L from
      memAtomo.mpr ⟨singleton_subset_iff.mpr hj',.inr ⟨_,hge,hlt,rfl⟩⟩)
    refine ⟨i,?_,?_⟩
    · apply igualPorImagen (enum_iny L)
      rw [original,hi,image_singleton]
    · change c ≤ q (enumera (atomos n L) i)
      rw [hi]
      exact h.vac _ hj' hge
  · obtain ⟨w,hw⟩ := h.bethe
    refine ⟨w ∘ enumera L,?_⟩
    intro i
    have hh := hw _ (enum_mem (atomos n L) i)
    rw [←original n L i,card_image_of_injective _ (enum_iny L),
      sum_image (enum_iny _).injOn] at hh
    simp only [original] at hh
    exact hh
  · obtain ⟨R,G,hRG⟩ := dosEjes ht hz
    obtain ⟨F,H,hF,hH⟩ := formaEjes hRG
    obtain ⟨ρ,hρ,h0⟩ := nombra hRG
    change ∀ i, enumera L (F i) = _ at hF
    change ∀ i, enumera L (H i) = _ at hH
    refine ⟨F,H,ρ,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i j e
      apply hRG.1
      apply Fin.ext
      rw [←hF,←hF,e]
    · intro i j e
      apply hRG.2.1
      apply Fin.ext
      have hh := congrArg (enumera L) e
      rw [hH,hH] at hh
      exact Nat.add_left_cancel hh
    · rw [disjoint_left]
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,he⟩ := mem_image.mp hy
      have hh := congrArg (enumera L) he
      rw [hH,hF] at hh
      omega
    · ext j
      rw [soloEje,mem_union,mem_image,mem_image]
      have hj := dosFamilias hRG (enumera L j)
      rw [and_iff_right (enum_mem L j)] at hj
      rw [hj]
      exact or_congr
        ⟨fun ⟨i,e⟩ => ⟨i,mem_univ _,enum_iny L ((hF i).trans e)⟩,
         fun ⟨i,_,e⟩ => ⟨i,by rw [←hF,e]⟩⟩
        ⟨fun ⟨i,e⟩ => ⟨i,mem_univ _,enum_iny L ((hH i).trans e)⟩,
         fun ⟨i,_,e⟩ => ⟨i,by rw [←hH,e]⟩⟩
    · intro i; rw [polar,hF,if_pos (R i).isLt]
    · intro i; rw [polar,hH,if_neg (by omega),if_pos (by omega)]
    · intro i hi
      have hi' := oblicua.mp hi
      rw [polar,if_neg (by omega),if_neg (by omega)]
    · intro u
      change ∀ u i j, ρ u = some (i,j) ↔ enumera (atomos n L) u = _ at hρ
      change ∀ u, ρ u = none → ∃ k, 2*n ≤ k ∧ enumera (atomos n L) u = {k} at h0
      cases he : ρ u with
      | none =>
        obtain ⟨k,hk,ek⟩ := h0 u he
        ext i
        rw [mem_inter,reduce_mem,soloEje,ek,mem_singleton]
        exact ⟨fun hbad => by have hm := hbad.1; have hn := hbad.2; omega,
          fun hbad => by simp at hbad⟩
      | some p =>
        rcases p with ⟨i,j⟩
        have he' := (hρ u i j).mp he
        ext k
        rw [mem_inter,reduce_mem,soloEje,he',mem_insert,mem_singleton]
        have hf : k = F i ↔ enumera L k = (R i).val := by rw [←hF,(enum_iny L).eq_iff]
        have hg : k = H j ↔ enumera L k = n+(G j).val := by rw [←hH,(enum_iny L).eq_iff]
        rw [hf,hg]
        simp only [cuatro,mem_insert,mem_singleton]
        omega
    · rw [axial hρ]
      exact h.gap _ _ hRG

end
end ReinasTrayecto
