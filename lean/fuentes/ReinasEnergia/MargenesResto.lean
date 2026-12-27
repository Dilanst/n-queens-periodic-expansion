import ReinasEnergia.MargenesRestoMeta

namespace ReinasEnergia
open ReinasGanancia ReinasTaylor ReinasOperador Set Finset
noncomputable section
set_option maxHeartbeats 650000

theorem margenTrozo {l r B u v m : ℝ} {F f : ℝ → ℝ} (hF : Deriva l r F f)
    (hpos : 0 ≤ B) (hf : Lip l r B f) (hu : l ≤ u) (hv : v ≤ r) (hm : m ∈ Icc u v) :
    |(v-u)*f m - (F v - F u)| ≤ (v-u)*(B*(v-u)) := by
  have h₁ := hm.1
  have h₂ := hm.2
  have huv : u ≤ v := h₁.trans h₂
  have h := primitivaArea hF ⟨hu,huv.trans hv⟩ ⟨hu.trans huv,hv⟩
  apply intCota (intResta (intConstante ((v-u)*f m)) h)
  intro t ht
  have ht' : u+(v-u)*t ∈ Icc u v := by
    rw [add_comm]
    exact segmento ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ t ht
  have h₃ := ht'.1
  have h₄ := ht'.2
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr huv)
  have hb := hf (u+(v-u)*t) ⟨hu.trans h₃,h₄.trans hv⟩ m ⟨hu.trans h₁,h₂.trans hv⟩
  apply hb.trans
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hpos

theorem restoMargen : LeyRestoMargen := by
  intro n hn l r B z f g hl hlr hr hf hz hg
  have bn := hf.1
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨F,_,hF⟩ := primitiva hlr bn hf.2.2
  let c := fun x : ℝ => min r (max l x)
  let G := fun j : ℕ => F (c ((j:ℝ)/n))
  have htel : (∑ j : Fin n, (G (j.val+1) - G j.val)) = z := by
    rw [Fin.sum_univ_eq_sum_range (fun j => G (j+1) - G j), sum_range_sub]
    have he := unicaArea (primitivaArea hF ⟨le_rfl,hlr⟩ ⟨hlr,le_rfl⟩) hz
    simpa only [G,c,div_self hp.ne',max_eq_right (hlr.trans hr),min_eq_left hr,
      Nat.cast_zero,zero_div,max_eq_left hl,min_eq_right hlr] using he
  have ht (j : Fin n) :
      |1/(n:ℝ) * g j - (G (j.val+1) - G j.val)| ≤ (1/(n:ℝ))*(B*(1/(n:ℝ))) := by
    let u := (j.val:ℝ)/n
    let v := ((j.val:ℝ)+1)/n
    have h : u ≤ v := div_le_div_of_nonneg_right (by linarith) hp.le
    simp only [G,Nat.cast_add,Nat.cast_one]
    change |1/(n:ℝ) * g j - (F (c v) - F (c u))| ≤ _
    rcases hg j with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
    · change l ≤ u at h₁
      change v ≤ r at h₂
      have hu : c u = u := by simp only [c,max_eq_right h₁,min_eq_right (h.trans h₂)]
      have hv : c v = v := by simp only [c,max_eq_right (h₁.trans h),min_eq_right h₂]
      have hd : v-u = 1/(n:ℝ) := by dsimp only [v,u]; ring
      rw [hu,hv,h₃,← hd]
      exact margenTrozo hF bn hf.2.2 h₁ h₂
        ⟨div_le_div_of_nonneg_right (by linarith) hp.le,
         div_le_div_of_nonneg_right (by linarith) hp.le⟩
    · have he : c u = c v := by
        rcases h₁ with h₁|h₁
        · change v ≤ l at h₁
          simp only [c,max_eq_left h₁,max_eq_left (h.trans h₁)]
        · simp only [c,min_eq_left (h₁.trans (le_max_right l u)),
            min_eq_left ((h₁.trans h).trans (le_max_right l v))]
      rw [he,h₂,sub_self,mul_zero,sub_zero,abs_zero]
      positivity
  rw [← htel,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun j _ => ht j)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

end
end ReinasEnergia
