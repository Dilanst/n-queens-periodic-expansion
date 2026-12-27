import ReinasFila.EjeMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}


theorem vivosEjeDesde (hcol : LeySaldoColVista) : LeyVivosEje := by
  intro n φ ψ a d π t z
  rw [desvEje,saldoVista,hcol]
  dsimp only [vista]
  rw [← sum_add_sum_compl (filasRuta π t) φ,← sum_add_sum_compl ((filasRuta π t).image z) ψ]
  ring

theorem cambioEjeDesde (hrow : LeyCambioSaldo) (hcol : LeyCambioSaldoCol) : LeyCambioEje := by
  intro n t φ ψ a d π ht z r k hr hk
  have hu := hrow φ π ht z r k hr
  have hv := hcol ψ π ht z r k hr hk
  unfold cambio at *
  unfold desvEje
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ht).ne'
  have hd : (n:ℝ) * (fraccion n t - fraccion n (t+1)) = 1 := by
    unfold fraccion
    rw [← sub_div, mul_div_cancel₀ _ hn, Nat.cast_sub ht.le, Nat.cast_sub ht]
    push_cast
    ring
  have ha := congrArg (fun q : ℝ => q * a) hd
  dsimp only at ha
  have e1 : (inserta π t z r k).1.1 = t + 1 := rfl
  have e0 : (vista π (t,z)).1.1 = t := rfl
  rw [e1,e0]
  linear_combination ha - hu - hv

theorem sumaEjeDesde (hf : LeyMargenFila) (hk : LeyMargenCol)
    (hv : LeyVivosEje) (hc : LeyCambioEje) : LeySumaEje := by
  intro n t π z X C c γ ht hp φ ψ a d
  let q := X.masas π t z
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ht).ne'
  have hs : ((filasRuta π t)ᶜ : Finset (Fin n)).card = n-t := by
    rw [card_compl, Fintype.card_fin, tarjetaRuta π ht.le]
  calc
    _ = (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r,
        (q (cuatro r k) * (a - φ r) - q (cuatro r k) * ψ k)) := by
      apply sum_congr rfl
      intro r hr
      unfold fila
      apply sum_congr rfl
      intro k h
      rw [hc φ ψ a d π ht z r k hr h, mul_sub]
    _ = _ := by
      simp only [sum_sub_distrib]
      dsimp only [q]
      rw [hf hp (fun r => a - φ r),hk hp ψ,sum_sub_distrib,sum_const,hs,nsmul_eq_mul,hv]
      unfold fraccion
      field_simp
      <;> ring

end
end ReinasFila
