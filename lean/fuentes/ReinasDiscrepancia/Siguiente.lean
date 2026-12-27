import ReinasDiscrepancia.SiguienteMeta
import ReinasDiscrepancia.Historia
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem siguienteTC : LeySiguienteTC := by
  intro n t ht G hr
  let a : Fin n := ⟨t,ht⟩
  let S := (filasRuta (Equiv.refl (Fin n)) t)ᶜ
  have memS (i : Fin n) : i ∈ S ↔ t ≤ i.val := by
    simp [S,filasRuta]
  have hc : S.card = n-t := by
    rw [show S = (filasRuta (Equiv.refl (Fin n)) t)ᶜ from rfl,card_compl,
      tarjetaRuta _ ht.le,Fintype.card_fin]
  have cambia (i : Fin n) (hi : i ∈ S) :
      (∑ π, G π (π i)) = ∑ π, G π (π a) := by
    let σ := Equiv.swap a i
    let e : OrdenFila n ≃ OrdenFila n :=
      ⟨fun π => σ.trans π,fun π => σ.symm.trans π,by intro π; ext j; simp,
        by intro π; ext j; simp⟩
    rw [← Equiv.sum_comp e (fun π => G π (π a))]
    refine sum_congr rfl fun π _ => ?_
    have he : e π a = π i := by change π (Equiv.swap a i a) = _; simp
    rw [he]
    apply hr π (e π)
    intro j hj
    have h1 : j ≠ a := by intro h; rw [h] at hj; exact (lt_irrefl t) hj
    have h2 : j ≠ i := by intro h; rw [h] at hj; exact (not_lt.mpr ((memS i).mp hi)) hj
    change π j = π (Equiv.swap a i j)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs (π : OrdenFila n) : (∑ i ∈ S, G π (π i)) = ∑ j ∈ (filasRuta π t)ᶜ, G π j := by
    refine sum_bij (fun i _ => π i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simpa [filasRuta] using (memS i).mp hi
    · intro i _ j _ h
      exact π.injective h
    · intro j hj
      exact ⟨π.symm j,(memS _).mpr (by simpa [filasRuta] using hj),π.apply_symm_apply _⟩
  calc
    _ = ∑ _i ∈ S, ∑ π, G π (π a) := by rw [sum_const,nsmul_eq_mul,hc]
    _ = ∑ i ∈ S, ∑ π, G π (π i) := sum_congr rfl (fun i hi => (cambia i hi).symm)
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun π _ => hs π

theorem siguienteObservada : LeySiguienteObservada := by
  intro n t D z ht G w hr
  let V := fun π i => w (totalTC D π t z) * G π i
  have hv : Revelado t V := by
    intro π σ h i
    unfold V
    rw [prefijoTC D z h,hr π σ h i]
  simpa only [V,mul_sum] using siguienteTC ht V hv
end
end ReinasDiscrepancia
