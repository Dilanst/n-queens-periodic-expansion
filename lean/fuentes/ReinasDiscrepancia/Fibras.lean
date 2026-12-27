import ReinasDiscrepancia.FibrasMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem fibras : LeyFibras := by
  intro n t D z F G w
  unfold fibra
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s := instantes D t z F)]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_comm (s := instantes D t z F)]
  refine sum_congr rfl fun a ha => ?_
  have hv : F π a ∈ instantes D t z F :=
    mem_biUnion.mpr ⟨π,mem_univ _,mem_image_of_mem _ ha⟩
  simp [mul_ite,hv]

theorem momentosTC : LeyMomentosTC := by
  intro n D q A d h
  obtain ⟨r,F,s,b,L,hs,hL,hA,hi,hf,hj,hm⟩ := h
  let Y := fun (i : Fin r) (π : OrdenFila n) (a : Historia n) => s * (F i π a - b*n)
  refine ⟨r,Y,?_,?_,?_,?_⟩
  · intro π
    refine le_trans (b := ∑ _i : Fin r, Real.exp (-(s*b)*n)) ?_ (by simpa using hA)
    refine sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
    unfold Y
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hs.le (hi i π)]
  · intro π a ha hb
    obtain ⟨i,hh⟩ := hf π a ha hb
    refine ⟨i,?_⟩
    unfold Y
    have he := mul_le_mul_of_nonneg_left hh hs.le
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hs.ne'] at he
    linarith only [he]
  · intro i π t ht a ha y hy
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left (hj i π t ht a ha y hy) hs.le,hL]
  · intro i t ht z
    let G : Nivel n := fun π a => ∑ y ∈ hijosReales π (D.F π) t a,
      probRuta π (q π) y * ReinasTrayecto.precio (Y i π y - Y i π a)
    let w := fun x => Real.exp (s*(x-b*n))
    change (∑ π, ∑ a ∈ padres D t z π, w (F i π a)* G π a) ≤ 0
    rw [fibras D z (F i) G w]
    refine sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    refine le_trans (b := s*(fibra D t z (F i) x (momentoHijos D q t (F i) 1) +
        2*s*fibra D t z (F i) x (momentoHijos D q t (F i) 2))) ?_
          (mul_nonpos_of_nonneg_of_nonpos hs.le (hm i t ht z x hx))
    apply le_of_eq
    unfold fibra momentoHijos G
    simp only [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun π _ => sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
    unfold ReinasTrayecto.precio Y
    ring
end
end ReinasDiscrepancia
