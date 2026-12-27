import ReinasOperador.EnunciadosCruces
namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia

theorem rectas : LeyRectas := by
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨d,_⟩
  dsimp only [recta,puntoX,puntoY] at *
  constructor <;> field_simp <;> unfold detL <;> ring

theorem pendientes : LeyPendientes := by
  rintro ⟨i,u⟩ j
  dsimp only [recta]
  fin_cases i <;> fin_cases j <;>
    norm_num [detL,ax,ay,proy,omegaRC,abs_of_nonneg,abs_of_nonpos]

theorem simetria : LeySimetria := by
  classical
  rintro P ⟨i,u⟩ ⟨j,v⟩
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
  have hr : ReinasTaylor.densidad P (recta (i,u) j) v =
      ReinasTaylor.densidad P (recta (j,v) i) u := by
    unfold puntoX at fx
    unfold puntoY at fy
    simp only [ReinasTaylor.densidad,fx,fy]
  simp only [Hfis,hc,hr,proy,mul_comm (omegaRC i) (omegaRC j)]

theorem bordes : LeyBordes := by
  intro x j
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
  constructor
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro a b _ clear z hz
  constructor
  · intro ok
    by_contra ha
    have low : ∀ t ∈ S, a ≤ t := by
      intro t ht
      by_contra! h
      exact ha (between h.le hz.1 ht ok)
    exact clear (sInf S) (by simp [bordesH,S])
      ⟨le_csInf ⟨z,ok⟩ low,(csInf_le ⟨a,low⟩ ok).trans hz.2⟩
  · intro ok
    by_contra hz'
    have high : ∀ t ∈ S, t ≤ z := by
      intro t ht
      by_contra! h
      exact hz' (between hz.1 h.le ok ht)
    exact clear (sSup S) (by simp [bordesH,S])
      ⟨le_csSup ⟨z,high⟩ ok,(csSup_le ⟨a,ok⟩ high).trans hz.2⟩

end ReinasOperador
