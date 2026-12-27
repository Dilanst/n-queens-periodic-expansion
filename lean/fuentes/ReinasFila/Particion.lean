import ReinasFila.ParticionMeta

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
variable {n t : ℕ}

theorem particionEjes : LeyParticionEjes := by
  intro n D π t z σ
  let L := ejes n (vivas π t z)
  have hv : L = (libres π t z).filter (fun j => j < 2*n) := by
    ext j
    simp only [L,ejes,vivas,mem_filter,mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,by have := e.2; omega⟩,e.2⟩⟩
  have hd : Disjoint ((filasRuta π t)ᶜ.image (fun i : Fin n => i.val))
      (((filasRuta π t).image z)ᶜ.image (fun i : Fin n => n+i.val)) := by
    rw [disjoint_left]
    intro j hj hk
    obtain ⟨r,_,hr⟩ := mem_image.mp hj
    obtain ⟨k,_,he⟩ := mem_image.mp hk
    omega
  calc
    _ = ∑ i, ∑ j ∈ L, if D.eje j = i then σ i/n else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      change σ i * (↑(L.filter fun j => D.eje j = i).card / n) = _
      ring
    _ = (∑ j ∈ L, σ (D.eje j)) / (n:ℝ) := by
      rw [sum_comm,Finset.sum_div]
      exact sum_congr rfl fun j _ => by simp
    _ = _ := by
      have hi : Function.Injective (fun i : Fin n => i.val) := fun _ _ h => Fin.ext h
      have hk : Function.Injective (fun i : Fin n => n+i.val) :=
        fun _ _ h => Fin.ext (Nat.add_left_cancel h)
      rw [hv,ejesLibres,sum_union hd,sum_image hi.injOn,sum_image hk.injOn]

theorem particionBlanco : LeyParticionBlanco := by
  intro n D x σ
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [referencia,Fin.sum_univ_two]
  ring

theorem signoMarginal (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    ∃ σ : Bool × Fin D.p → ℝ, (∀ i, |σ i| = 1) ∧
      marginal D π t z = (∑ i, σ i *
        (observaOblicua (ejes n (vivas π t z)) D.eje n i - referencia D.N (fraccion n t) i)) := by
  let f := fun i => observaOblicua (ejes n (vivas π t z)) D.eje n i -
    referencia D.N (fraccion n t) i
  refine ⟨fun i => if 0 ≤ f i then 1 else -1,?_,?_⟩
  · intro i
    by_cases h : 0 ≤ f i <;> simp [h]
  · unfold marginal errorPart
    refine sum_congr rfl fun i _ => ?_
    change |f i| = (if 0 ≤ f i then 1 else -1) * f i
    split
    next h => rw [abs_of_nonneg h,one_mul]
    next h => rw [abs_of_neg (not_le.mp h),neg_one_mul]

theorem soporteMarginal : LeySoporteMarginal := by
  intro n D π t z
  obtain ⟨σ,hs,he⟩ := signoMarginal D π t z
  exact ⟨σ,fun i => (hs i).le,he⟩

end
end ReinasFila
