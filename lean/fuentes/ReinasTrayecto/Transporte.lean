import ReinasTrayecto.TransporteMeta

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara
noncomputable section
open scoped Classical

theorem transporte {r s R S : ℕ} {a : Fin s → Finset (Fin r)} {b : Fin S → Finset (Fin R)}
    {I : Finset (Fin s)} {J : Finset (Fin r)} {f : Fin S → Fin s} {g : Fin R → Fin r}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hi : univ.image f = I) (hj : univ.image g = J)
    (ha : ∀ i, (b i).image g = a (f i)) (he : esAccion a I J (elegida a I J)) :
    elegida b univ univ = elegida a I J := by
  have hb : esAccion b univ univ (elegida a I J) := by
    obtain ⟨w, hw, hc⟩ := he
    have hl (i : Fin S) : lectura a w (f i) = lectura b (fun j => w (g j)) i := by
      unfold lectura
      rw [← ha i, sum_image hg.injOn]
    refine ⟨fun j => w (g j), ?_, hc.trans ?_⟩
    · intro j hju
      have hfil : I.filter (fun i => g j ∈ a i) =
          (univ.filter (fun i => j ∈ b i)).image f := by
        rw [← hi, filter_image]
        apply congrArg (Finset.image f)
        ext i
        rw [mem_filter, mem_filter, ← ha i, hg.mem_finset_image]
      have h := hw (g j) (by rw [← hj]; exact mem_image_of_mem g hju)
      rw [hfil, sum_image hf.injOn] at h
      simpa only [hl] using h
    · unfold canon
      rw [← hi, ← hj, sum_image hf.injOn, card_image_of_injective _ hg, sum_image hg.injOn]
      simp only [hl]
  exact unicaAccion (fun _ _ => subset_univ _) (realiza hb) hb

end
end ReinasTrayecto
