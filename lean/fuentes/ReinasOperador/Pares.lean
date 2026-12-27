import ReinasOperador.EnunciadosPares
import ReinasOperador.Banda

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia

theorem cambia : LeyCambia := by
  intro i j u v
  have det : detL j i = -detL i j := by unfold detL; ring
  have link : enlace i j ↔ enlace j i := by
    simp only [enlace,det,neg_ne_zero]
    rw [ne_comm (a:=i.val%2) (b:=j.val%2)]
    tauto
  have fx : puntoX (recta (i,u) j) v = puntoX (recta (j,v) i) u := by
    simp only [puntoX,recta,det,div_neg_eq_neg_div]
    ring
  have fy : puntoY (recta (i,u) j) v = puntoY (recta (j,v) i) u := by
    simp only [puntoY,recta,det,div_neg_eq_neg_div]
    ring
  have hc : v ∈ activo (i,u) j ↔ u ∈ activo (j,v) i := by
    change enlace i j ∧ dentro _ _ ↔ enlace j i ∧ dentro _ _
    rw [link]
    simp only [dentro,fx,fy]
  exact hc

theorem misma : LeyMisma := by
  intro P M hc x j s t hs ht
  let S := activo x j
  have aff {l u v s t : ℝ} (lh : l ≤ u) (rh : u ≤ v)
      (hl : s*l+t ∈ Icc (0:ℝ) 1) (hr : s*v+t ∈ Icc (0:ℝ) 1) :
      s*u+t ∈ Icc (0:ℝ) 1 := by
    rcases le_total 0 s with hp|hp
    · exact ⟨hl.1.trans (add_le_add (mul_le_mul_of_nonneg_left lh hp) (le_refl t)),
        (add_le_add (mul_le_mul_of_nonneg_left rh hp) (le_refl t)).trans hr.2⟩
    · exact ⟨hr.1.trans (add_le_add (mul_le_mul_of_nonpos_left rh hp) (le_refl t)),
        (add_le_add (mul_le_mul_of_nonpos_left lh hp) (le_refl t)).trans hl.2⟩
  have between {l u v : ℝ} (hu : l ≤ u) (hv : u ≤ v) (hl : l ∈ S) (hr : v ∈ S) : u ∈ S :=
    ⟨hl.1,aff hu hv hl.2.1 hr.2.1,aff hu hv hl.2.2 hr.2.2⟩
  have ord (l v : ℝ) (hlv : l ≤ v) (hl : l ∈ S) (hv : v ∈ S) :
      |Hfis P x (j,v) - Hfis P x (j,l)| ≤ M * |v-l| := by
    have h := hc.2.2 x j l v hlv (fun z hz => ⟨fun _ => hl,fun _ => between hz.1 hz.2 hl hv⟩)
    exact h.2.2 l ⟨le_rfl,hlv⟩ v ⟨hlv,le_rfl⟩
  rcases le_total s t with h|h
  · exact ord s t h hs ht
  · rw [abs_sub_comm,abs_sub_comm t s]
    exact ord t s h ht hs

theorem saltoH : ReinasOperador.LeySalto := by
  classical
  intro P M hc i j s t z hs ht
  let A := esquinas i j s ∪ esquinas i j t
  let f : ℝ → ℝ := fun u => if |z-u| ≤ 2*|t-s| then 1 else 0
  have fn (u : ℝ) (_ : u ∈ A) : 0 ≤ f u := by unfold f; split <;> norm_num
  have z0 : 0 ≤ M := hc.1
  have low : M*|t-s| ≤ M*|t-s| + 2*M*(∑ u ∈ A, f u) :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg fn))
  have big (u : ℝ) (hu : u ∈ A) (he : |z-u| ≤ 2*|t-s|) :
      |Hfis P (i,t) (j,z) - Hfis P (i,s) (j,z)| ≤ M*|t-s| + 2*M*(∑ u ∈ A, f u) := by
    have hi : 1 ≤ ∑ v ∈ A, f v := by
      have h : f u = 1 := if_pos he
      exact h.ge.trans (Finset.single_le_sum fn hu)
    have h0 := mul_nonneg z0 (abs_nonneg (t-s))
    have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*M by positivity)
    apply (abs_sub _ _).trans
    linarith only [h0,h1,hc.2.1 (i,t) (j,z),hc.2.1 (i,s) (j,z)]
  by_cases u : z ∈ activo (i,s) j
  · by_cases v : z ∈ activo (i,t) j
    · rw [simetria P (i,t),simetria P (i,s)]
      exact (misma hc (j,z) i s t ((cambia i j s z).mp u) ((cambia i j t z).mp v)).trans low
    · obtain ⟨w,hw,hf⟩ := banda i j s t z hs ht u v
      exact big w (Finset.mem_union_left _ hw) hf
  · by_cases v : z ∈ activo (i,t) j
    · obtain ⟨w,hw,hf⟩ := banda i j t s z ht hs v u
      rw [abs_sub_comm s t] at hf
      exact big w (Finset.mem_union_right _ hw) hf
    · apply le_trans _ low
      simp only [Hfis,u,v,if_false,sub_self,abs_zero]
      positivity

end ReinasOperador
