import ReinasMascara.UnicaMeta
import ReinasMascara.Par
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)}
    {I : Finset (Fin s)} {J : Finset (Fin r)} {w : Fin r → ℝ}

theorem menorCanon (h : ∀ i ∈ I, a i ⊆ J)
    (he : equilibrioEn a I (fun i => Real.exp (lectura a w i)) J) (v : Fin r → ℝ) :
    canon a I J w ≤ canon a I J v := by
  have eq (u : Fin r → ℝ) :
      (∑ i ∈ I, Real.exp (lectura a w i) * lectura a u i) = ∑ j ∈ J, u j := by
    rw [parMargen h (fun i => Real.exp (lectura a w i)) u]
    refine sum_congr rfl ?_
    intro j hj
    rw [margen,he j hj,one_mul]
  have hl (x y : ℝ) : Real.exp x + Real.exp x * y - Real.exp x * x ≤ Real.exp y := by
    have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,show x+(y-x)=y by ring] at hs
    linarith only [hs]
  have hs := sum_le_sum (s := I) (fun i _ => hl (lectura a w i) (lectura a v i))
  rw [sum_sub_distrib,sum_add_distrib,eq v,eq w] at hs
  unfold canon
  linarith only [hs]

theorem unicaAccion : LeyUnicaAccion := by
  intro r s a I J A B h hA hB
  obtain ⟨w,hw,rfl⟩ := hA
  obtain ⟨v,hv,rfl⟩ := hB
  exact le_antisymm (menorCanon h hw v) (menorCanon h hv w)

end
end ReinasMascara
