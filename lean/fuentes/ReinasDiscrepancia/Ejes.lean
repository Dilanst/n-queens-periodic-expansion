import ReinasDiscrepancia.EjesMeta

namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasEstabilidad ReinasMascara Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem cambioEje : LeyCambioEje := by
  intro n t π z z' k j h _ _ hz' hj hv
  subst z'
  let i := π ⟨t,h⟩
  have he : vivas π (t+1) (coloca π t h z k) = vivas π t z \ cuatro i k := by
    unfold vivas
    rw [inserta]
    ext x
    simp only [mem_sdiff,i]
    tauto
  rw [he] at hv
  have hjn := (mem_sdiff.mp hv).2
  constructor
  · intro S hS
    obtain ⟨ha,hb⟩ := mem_filter.mp hS
    rw [he] at ha
    exact mem_filter.mpr ⟨conservaSub sdiff_subset ha,hb⟩
  let perdidas := tramoD π t z j \ tramoD π (t+1) (coloca π t h z k) j
  change perdidas.card ≤ 3
  -- Se excluye la paralela a j entre las cuatro líneas de la nueva reina.
  let d := if j < n then i.val else n + k.val
  have hd : d ∈ cuatro i k := by
    unfold d
    split <;> simp [cuatro]
  have cel (S : Finset ℕ) (hS : S ∈ perdidas) : ∃ u v : Fin n, S = cuatro u v := by
    obtain ⟨ha,hc,_⟩ := mem_filter.mp (mem_sdiff.mp hS).1
    rcases (memAtomo.mp ha).2 with hs | ⟨x,_,_,hx⟩
    · exact hs
    · rw [hx,card_singleton] at hc
      omega
  have contiene (S : Finset ℕ) (hS : S ∈ perdidas) : j ∈ S :=
    (mem_filter.mp (mem_sdiff.mp hS).1).2.2
  have paralela (S : Finset ℕ) (hS : S ∈ perdidas) : d ∉ S := by
    have hjs := contiene S hS
    obtain ⟨u,v,hc⟩ := cel S hS
    rw [hc] at hjs ⊢
    simp only [cuatro,mem_insert,mem_singleton] at hjs hjn ⊢
    unfold d
    split <;> omega
  have test (S : Finset ℕ) (hS : S ∈ perdidas) :
      ∃ x, x ∈ (cuatro i k).erase d ∧ x ∈ S := by
    by_contra! hno
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_sdiff.mp hS).1
    apply (mem_sdiff.mp hS).2
    refine mem_filter.mpr ⟨memAtomo.mpr ⟨?_,(memAtomo.mp ha).2⟩,hb⟩
    rw [he]
    intro x hx
    refine mem_sdiff.mpr ⟨(memAtomo.mp ha).1 hx,?_⟩
    intro hx'
    exact hno x (mem_erase.mpr ⟨ne_of_mem_of_not_mem hx (paralela S hS),hx'⟩) hx
  choose! f hf using test
  have cota : ((cuatro i k).erase d).card = 3 := by
    rw [card_erase_of_mem hd,cardCuatro]
  -- Dos casillas distintas del eje no pueden compartir otra línea.
  refine le_trans (card_le_card_of_injOn f (fun S hS => (hf S hS).1) ?_) cota.le
  intro S hS T hT hst
  by_contra hne
  have comun : (S ∩ T).card ≤ 1 := by
    obtain ⟨u,v,hs⟩ := cel S hS
    obtain ⟨w,l,ht⟩ := cel T hT
    rw [hs,ht]
    apply encuentro
    intro e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact hne (by rw [hs,ht,e₁,e₂])
  have hft : f S ∈ T := by rw [hst]; exact (hf T hT).2
  have hfj : f S = j := card_le_one.mp comun (f S) (mem_inter.mpr ⟨(hf S hS).2,hft⟩)
    j (mem_inter.mpr ⟨contiene S hS,contiene T hT⟩)
  apply hjn
  rw [←hfj]
  exact (mem_erase.mp (hf S hS).1).2

theorem pasoEje : LeyPasoEje := by
  intro n t l π z j K I F G ht hz hj hv hFG
  have hp := borraLegal hz
  have hs : z ∈ sigueHijos π t (restringe π t z) :=
    mem_filter.mpr ⟨memPleno.mpr hz,rfl⟩
  obtain ⟨hk,he⟩ := leeHijo ht hs
  obtain ⟨hsub,hcard⟩ := cambioEje ht hp hk he.symm hj hv
  constructor
  · rw [←he,vivas,inserta] at hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩
  · have hn : 0 < n := by omega
    apply (variacion I F G hn hsub hcard).trans
    rw [add_comm K, add_div, ← add_assoc]
    exact add_le_add le_rfl hFG

end
end ReinasDiscrepancia
