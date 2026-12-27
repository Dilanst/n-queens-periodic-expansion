import ReinasOperador.SeccionH

namespace ReinasOperador
open ReinasGanancia ReinasTaylor Set
set_option maxHeartbeats 1500000 in
theorem banda : LeyBanda := by
  intro i j s t z hs ht hok hbad
  let x := fun u => puntoX (recta (i,u) j) z
  let y := fun u => puntoY (recta (i,u) j) z
  have lk : enlace i j := hok.1
  have dom : x s ∈ Icc (0:ℝ) 1 ∧ y s ∈ Icc (0:ℝ) 1 := hok.2
  have out : ¬ (x t ∈ Icc (0:ℝ) 1 ∧ y t ∈ Icc (0:ℝ) 1) := fun H => hbad ⟨lk,H⟩
  have xy (u : ℝ) : ax i*x u + ay i*y u = u ∧ ax j*x u + ay j*y u = z :=
    rectas (i,u) (j,z) lk
  have d : detL j i = -detL i j := by unfold detL; ring
  obtain ⟨e1,e2,_⟩ := pendientes (j,z) i
  simp only [recta,d,div_neg_eq_neg_div,neg_div,abs_neg] at e1 e2
  have mvx : |x t-x s| ≤ |t-s| := by
    have eq : x t - x s = ay j / detL i j * (t-s) := by
      simp only [x,puntoX,recta]; ring
    rw [eq,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) e1
  have mvy : |y t-y s| ≤ |t-s| := by
    have eq : y t - y s = -(ax j / detL i j) * (t-s) := by
      simp only [y,puntoY,recta]; ring
    rw [eq,abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) e2
  have near {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∉ Icc (0:ℝ) 1)
      (hm : |b-a| ≤ |t-s|) : ∃ e : ℝ, (e=0 ∨ e=1) ∧ |a-e| ≤ |t-s| := by
    rw [abs_le] at hm
    by_cases h : 0 ≤ b
    · have hb' : ¬ b ≤ 1 := fun hx => hb ⟨h,hx⟩
      exact ⟨1,Or.inr rfl,abs_le.mpr (by constructor <;> linarith [ha.2,abs_nonneg (t-s)])⟩
    · exact ⟨0,Or.inl rfl,abs_le.mpr (by constructor <;> linarith [ha.1,abs_nonneg (t-s)])⟩
  have aux {v u a b c d : ℝ} (hv : a*v+b*u=s) (hz : c*v+d*u=z)
      (hb : b ≠ 0) (hbd : |c-d*a/b| ≤ 2) (e : ℝ) (he : |v-e| ≤ |t-s|) :
      |z-(c*e+d*((s-a*e)/b))| ≤ 2*|t-s| := by
    have eq : z-(c*e+d*((s-a*e)/b)) = (c-d*a/b)*(v-e) := by
      rw [← hz,← hv]
      field_simp
      ring
    rw [eq,abs_mul]
    exact mul_le_mul hbd he (abs_nonneg _) (by norm_num)
  rcases not_and_or.mp out with bad | bad
  · obtain ⟨e,he,hen⟩ := near dom.1 bad mvx
    have ne : ay i ≠ 0 := by
      intro h0
      have hi : i.val = 0 := by unfold ay at h0; split_ifs at h0 <;> first | assumption | norm_num at h0
      have hu := (xy t).1
      simp [ax,hi,h0] at hu
      exact bad (hu.symm ▸ (show t ∈ Icc (0:ℝ) 1 by simpa [Dom,hi] using ht))
    have bd : |ax j-ay j*ax i/ay i| ≤ 2 := by
      fin_cases i <;> fin_cases j <;> norm_num [ax,ay]
    refine ⟨ax j*e+ay j*((s-ax i*e)/ay i),?_,aux (xy s).1 (xy s).2 ne bd e hen⟩
    rcases he with rfl|rfl <;> simp [esquinas]
  · obtain ⟨e,he,hen⟩ := near dom.2 bad mvy
    have ne : ax i ≠ 0 := by
      intro h0
      have hi : i.val = 1 := by unfold ax at h0; split_ifs at h0 <;> first | assumption | norm_num at h0
      have hu := (xy t).1
      simp [ay,hi,h0] at hu
      exact bad (hu.symm ▸ (show t ∈ Icc (0:ℝ) 1 by simpa [Dom,hi] using ht))
    have bd : |ay j-ax j*ay i/ax i| ≤ 2 := by
      fin_cases i <;> fin_cases j <;> norm_num [ax,ay]
    refine ⟨ay j*e+ax j*((s-ay i*e)/ax i),?_,aux (v:=y s) (u:=x s) (a:=ay i) (c:=ay j)
      (by rw [add_comm]; exact (xy s).1) (by rw [add_comm]; exact (xy s).2) ne bd e hen⟩
    rcases he with rfl|rfl <;> simp [esquinas]

end ReinasOperador
