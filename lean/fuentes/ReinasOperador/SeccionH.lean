import ReinasOperador.Cruces
import ReinasOperador.EnunciadosBanda
import ReinasGanancia.Seccion

namespace ReinasOperador
open ReinasGanancia ReinasTaylor Set

theorem controlH : LeyControlH := by
  classical
  intro P h
  obtain ⟨X,hx⟩ := h.r
  obtain ⟨Y,hy⟩ := h.c
  obtain ⟨U,hu⟩ := h.d
  obtain ⟨V,hv⟩ := h.s
  have hX := hx.1
  have hY := hy.1
  have hU := hu.1
  have hV := hv.1
  let B := X+Y+U+V
  have hB : 0 ≤ B := by unfold B; positivity
  let M := precio 0 B 2 + 1
  have hM : 1 ≤ M := by apply le_add_of_nonneg_left; unfold precio; dsimp; positivity
  have uno (x : Linea) (j : Fin 6) (a b : ℝ) (hab : a ≤ b)
      (hi : ∀ z ∈ Icc a b, z ∈ activo x j ↔ a ∈ activo x j) :
      Cero a b M (fun z => Hfis P x (j,z)) := by
    obtain ⟨sx,sy,pe⟩ := pendientes x j
    by_cases onA : a ∈ activo x j
    · let L := recta x j
      have ad : Admisible 0 a b B 2 P L := by
        have A (z : ℝ) (hz : z ∈ Icc a b) : dentro L z := ((hi z hz).mpr onA).2
        refine ⟨hab,hB,by norm_num, ⟨sx.trans (by norm_num), 0,1,?_,?_⟩,
          ⟨sy.trans (by norm_num), 0,1,?_,?_⟩,⟨?_, -1,1,?_,?_⟩, ⟨?_,0,2,?_,?_⟩⟩
        · exact aumenta (p:=0) hx (by unfold B; linarith)
        · exact fun z hz => (A z hz).1
        · exact aumenta (p:=0) hy (by unfold B; linarith)
        · exact fun z hz => (A z hz).2
        · exact (abs_sub _ _).trans (by unfold L; linarith only [sx,sy])
        · exact aumenta (p:=0) hu (by unfold B; linarith)
        · intro z hz
          obtain ⟨⟨c,d⟩,⟨e,f⟩⟩ := A z hz
          unfold puntoX at c d
          unfold puntoY at e f
          constructor <;> linarith only [c,d,e,f]
        · exact (abs_add_le _ _).trans (by unfold L; linarith only [sx,sy])
        · exact aumenta (p:=0) hv (by unfold B; linarith)
        · intro z hz
          obtain ⟨⟨c,d⟩,⟨e,f⟩⟩ := A z hz
          unfold puntoX at c d
          unfold puntoY at e f
          constructor <;> linarith only [c,d,e,f]
      have t : Cero a b M (cruce P L true (proy x.1 j)) :=
        aumenta (p:=0) (kernelFisico ad true (proy x.1 j)) (by unfold M; linarith)
      have hh (z : ℝ) (hz : z ∈ Icc a b) : Hfis P x (j,z) = cruce P L true (proy x.1 j) z := by
        simp [Hfis,cruce,L,(hi z hz).mpr onA]
      exact ⟨t.1,fun z hz => by simp only [hh z hz]; exact t.2.1 z hz,fun z hz w hw => by
        simp only [hh z hz,hh w hw]; exact t.2.2 z hz w hw⟩
    · have hh (z : ℝ) (hz : z ∈ Icc a b) : Hfis P x (j,z) = proy x.1 j := by
        simp [Hfis,hi z hz,onA]
      have m0 : 0 ≤ M := by linarith
      refine ⟨m0,fun z hz => by simp only [hh z hz]; linarith,?_⟩
      intro z hz w hw
      simp only [hh z hz, hh w hw,sub_self,abs_zero]
      exact mul_nonneg m0 (abs_nonneg _)
  refine ⟨M,by linarith,?_,uno⟩
  rintro x ⟨j,z⟩
  exact (uno x j z z le_rfl (by intro t ht; rw [le_antisymm ht.2 ht.1])).2.1 z ⟨le_rfl,le_rfl⟩

theorem seccionH : LeySeccionH := by
  intro P hp
  obtain ⟨M,hm,hg,hu⟩ := controlH hp
  exact ⟨M,hm,hg,fun x j a b hab hc => (hu x j a b hab ((bordes x j).2 a b hab hc)).2.2⟩

end ReinasOperador
