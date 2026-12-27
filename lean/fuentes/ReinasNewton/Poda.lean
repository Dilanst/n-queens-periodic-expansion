import ReinasNewton.HojasMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

open ReinasOperador
variable {ι : ℕ → Type} {l : ℕ}

theorem productoHojas (a : Injerto ι l) {x : Tabla n} (hx : Exacta x) (i : ι n) :
    (∑ z : Fin l → Fin n, ∏ j : Fin l,
      p x (aristas a n (i,z) j).1 (aristas a n (i,z) j).2) = (n:ℝ)^l := by
  induction a with
  | base => simp
  | @adj k a col f ih =>
    let V (z : Fin k → Fin n) := ∏ j : Fin k,
        p x (aristas a n (i,z) j).1 (aristas a n (i,z) j).2
    let W (z : Fin (k+1) → Fin n) := ∏ j : Fin (k+1),
        p x (aristas (a.adj col f) n (i,z) j).1 (aristas (a.adj col f) n (i,z) j).2
    let E := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
    change (∑ z, W z) = _
    rw [← Equiv.sum_comp E W,Fintype.sum_prod_type_right,pow_succ,← ih,sum_mul]
    apply sum_congr rfl
    intro z _
    have val (t : Fin n) : W (E (t,z)) =
        (if col then p x t (f n i z) else p x (f n i z) t) * V z := by
      unfold W
      rw [Fin.prod_univ_succ]
      cases col <;> simp [aristas,E,Fin.consEquiv,V]
    simp only [val,← sum_mul]
    change _ = V z * n
    cases col <;> simp [hx.c,hx.r,mul_comm]

theorem poda : LeyPoda := by
  intro ι l a S e w X n hn hx
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  unfold conHojas normalizada
  rw [sum_product,pow_add]
  simp only [red,leeCasillas,← mul_sum,productoHojas a hx,← sum_mul]
  field_simp
  ring

end
end ReinasNewton
