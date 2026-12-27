import ReinasTaylor.EnunciadosTrazas
import ReinasTaylor.Taylor

namespace ReinasTaylor
open Set

theorem lipDer : LeyLip := by
  intro a b B f g h hg x hx y hy
  have paso (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (le : u ≤ v) :
      |f v - f u| ≤ B * |v-u| := by
    have co : Deriva u v (fun _ => f u) (fun _ => 0) := fun t _ => fija u v (f u) t
    have lin : Deriva u v (fun y => y-u) (fun _ => 1) := fun t _ => recta u v t u
    have pr := (h.recorte hu.1 hv.2).resta co
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    refine barreras le pr (lin.por producto B) ?_ (by simp) (by simp)
    intro t ht
    simpa only [sub_zero, mul_one] using hg t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩
  rcases le_total x y with hxy | hyx
  · exact paso x y hx hy hxy
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact paso y x hy hx hyx

theorem baseSuave {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ} (h : Suave a b p B f) :
    Cero a b B f := by
  cases p with
  | zero => exact h
  | succ p => exact h.1

theorem traza : LeyTraza := by
  intro a b B p
  induction p with
  | zero => exact fun {_} h => h
  | succ p ih =>
    intro f h
    obtain ⟨hf,g,hg,ht⟩ := h
    have gs := ih ht
    obtain ⟨hb,gb,_⟩ := baseSuave gs
    exact ⟨⟨hb,hf,lipDer hg gb⟩,g,hg,gs⟩

end ReinasTaylor
