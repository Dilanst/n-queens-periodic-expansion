import ReinasFila.AtomosMeta
import ReinasFila.Base

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
open ReinasEnergia
variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}

theorem atomoCelda (r k : Fin n) :
    cuatro r k ∈ atomos n (vivas π t z) ↔ r ∈ (filasRuta π t)ᶜ ∧ k ∈ columnasDe π t z r := by
  rw [ReinasTrayecto.celda,mem_compl]
  have diag (i : Fin n) : distancia r.val i.val = distancia k.val (z i).val ↔
      (idD r k).val = (idD i (z i)).val ∨ (idA r k).val = (idA i (z i)).val := by
    simp only [distancia,idD,idA]; omega
  constructor
  · intro hs
    have ban (i : Fin n) (hi : i ∈ filasRuta π t) (j : ℕ) (h : j ∈ cuatro r k)
        (h' : j ∈ cuatro i (z i)) : False :=
      (mem_sdiff.mp (mem_sdiff.mp (hs h)).1).2 (mem_biUnion.mpr ⟨i,hi,h'⟩)
    refine ⟨fun hr => ban r hr r.val (by simp [cuatro]) (by simp [cuatro]),
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i hi
    refine ⟨fun e => ban i hi (n+k.val) (by simp [cuatro]) (by rw [e]; simp [cuatro]),?_⟩
    intro hd
    rcases (diag i).mp hd with e | e
    · exact ban i hi (2*n+(idD r k).val) (by simp [cuatro]) (by rw [e];simp [cuatro])
    · exact ban i hi (4*n+(idA r k).val) (by simp [cuatro]) (by rw [e];simp [cuatro])
  rintro ⟨hr,hk⟩ j hj
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr ?_,?_⟩,restaCero _ _ hj⟩
  · simp only [cuatro,mem_insert,mem_singleton] at hj; omega
  intro hu
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hu
  obtain ⟨hne,hd⟩ := (mem_filter.mp hk).2 i hi
  rcases tipoComun (mem_inter.mpr ⟨hj,hi'⟩) with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact hr (by rw [show r = i from Fin.ext e];exact hi)
  · exact hne (Fin.ext e)
  · exact hd ((diag i).mpr (Or.inl e))
  · exact hd ((diag i).mpr (Or.inr e))

theorem ejeVivo {j : ℕ} (hj : j ∈ (libres π t z).filter (fun l => l < 2*n)) :
    j ∈ vivas π t z := by
  obtain ⟨h,h'⟩ := mem_filter.mp hj
  exact mem_sdiff.mpr ⟨h,by simp only [mem_insert,mem_singleton]; omega⟩

theorem margenFila : LeyMargenFila := by
  intro n t π z q C c γ h φ
  refine sum_congr rfl ?_
  intro r hr
  have hv : r.val ∈ vivas π t z := by
    apply ejeVivo
    rw [ejesLibres]
    exact mem_union.mpr (.inl (mem_image.mpr ⟨r,hr,rfl⟩))
  have eq := h.eq _ hv
  have img : (atomos n (vivas π t z)).filter (fun S => r.val ∈ S) =
      (columnasDe π t z r).image (cuatro r) := by
    ext S
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hs,hi⟩
      obtain ⟨k,rfl⟩ := atomoFila hs hi
      exact ⟨k,((atomoCelda _ _).mp hs).2,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨(atomoCelda _ _).mpr ⟨hr,hk⟩,(filasOriginales _ _ _).mpr rfl⟩
  rw [img,sum_image (fun _ _ _ _ e => (cuatroIgual e).2)] at eq
  rw [← sum_mul,eq,one_mul]

theorem margenCol : LeyMargenCol := by
  intro n t π z q C c γ h φ
  let K := ((filasRuta π t).image z)ᶜ
  have sub (r : Fin n) : columnasDe π t z r ⊆ K := by
    intro k hk
    refine mem_compl.mpr ?_
    intro hi
    obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
    exact ((mem_filter.mp hk).2 i hii).1 rfl
  have eq' (r : Fin n) :
      (∑ k ∈ columnasDe π t z r, q (cuatro r k) * φ k) =
      ∑ k ∈ K, if k ∈ columnasDe π t z r then q (cuatro r k) * φ k else 0 := by
    rw [← sum_filter]
    have hf : K.filter (fun k => k ∈ columnasDe π t z r) = columnasDe π t z r :=
      Finset.ext fun k => mem_filter.trans ⟨fun g => g.2,fun g => ⟨sub r g,g⟩⟩
    rw [hf]
  simp_rw [eq']
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k hk
  rw [← sum_filter,← sum_mul]
  have hv : n+k.val ∈ vivas π t z := by
    apply ejeVivo
    rw [ejesLibres]
    exact mem_union.mpr (.inr (mem_image.mpr ⟨k,hk,rfl⟩))
  have eq := h.eq _ hv
  have img : (atomos n (vivas π t z)).filter (fun S => n+k.val ∈ S) =
      ((filasRuta π t)ᶜ.filter (fun r => k ∈ columnasDe π t z r)).image (fun r => cuatro r k) := by
    ext S
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hs,hi⟩
      rcases (memAtomo.mp hs).2 with ⟨r,j,rfl⟩|⟨l,hl,_,rfl⟩
      · have he := (colOriginal r j k).mp hi
        subst j
        exact ⟨r,mem_filter.mpr ((atomoCelda _ _).mp hs),rfl⟩
      rw [mem_singleton] at hi
      omega
    · rintro ⟨r,hr,rfl⟩
      exact ⟨(atomoCelda _ _).mpr (mem_filter.mp hr),(colOriginal _ _ _).mpr rfl⟩
  rw [img,sum_image (fun _ _ _ _ e => (cuatroIgual e).1)] at eq
  rw [eq,one_mul]

end
end ReinasFila
