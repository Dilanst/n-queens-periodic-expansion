import ReinasGanancia.EnunciadosDerivaTres
import ReinasGanancia.Suaviza

namespace ReinasGanancia
open Set ReinasTaylor

/-- En los tramos de longitud uno contiguos a la pieza se reduce la
derivada linealmente hasta cero. La primitiva es entonces constante más
allá de ambos tramos, y su módulo en toda la recta está acotado por B+C. -/
theorem prolonga : LeyProlonga := by
  intro l r B C f g hlr hf hd hg
  obtain ⟨E, hE, heq⟩ := extension hlr hg
  have hB := hf.1
  have hC := hg.1
  let m := fun x : ℝ => min (x - (l-1)) (r+1 - x)
  let w := fun x : ℝ => max (min (m x) 1) 0
  have hw (x : ℝ) : |w x| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ w x from le_max_right _ _)]
    exact max_le (min_le_right _ _) zero_le_one
  have hdist (x y : ℝ) : |w y - w x| ≤ |y-x| := by
    have hm : |m y - m x| ≤ |y-x| := by
      apply (abs_min_sub_min_le_max _ _ _ _).trans
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left, abs_sub_comm x y, max_self]
    calc
      _ ≤ |min (m y) 1 - min (m x) 1| := abs_max_sub_max_le_abs _ _ _
      _ ≤ max |m y - m x| |(1:ℝ)-1| := abs_min_sub_min_le_max _ _ _ _
      _ ≤ |y-x| := max_le hm (by rw [sub_self, abs_zero]; exact abs_nonneg _)
  let G := fun x => w x * E x
  have hGeq (x : ℝ) (hx : x ∈ Icc l r) : G x = g x := by
    have hm : 1 ≤ m x := le_min (by linarith only [hx.1]) (by linarith only [hx.2])
    simp only [G, w, min_eq_right hm, max_eq_left zero_le_one, one_mul, heq x hx]
  have hzero (x : ℝ) (hx : x ≤ l-1 ∨ r+1 ≤ x) : G x = 0 := by
    have hm : m x ≤ 0 := by
      rcases hx with h | h
      · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
      · exact (min_le_right _ _).trans (sub_nonpos.mpr h)
    have hw0 : w x = 0 := max_eq_right ((min_le_left _ _).trans hm)
    rw [show G x = w x * E x from rfl, hw0, zero_mul]
  have hGb (x : ℝ) : |G x| ≤ C := by
    unfold G
    rw [abs_mul]
    exact (mul_le_mul (hw x) (hE.2.1 x) (abs_nonneg _) zero_le_one).trans (one_mul C).le
  have hG : Entera (C+C) G := by
    refine ⟨add_nonneg hC hC, fun x => (hGb x).trans (le_add_of_nonneg_right hC), ?_⟩
    intro x y
    calc
      |G y - G x| = |(w y - w x) * E y + w x * (E y - E x)| := by
        unfold G
        congr 1
        ring
      _ ≤ |(w y - w x) * E y| + |w x * (E y - E x)| := abs_add_le _ _
      _ ≤ |y-x| * C + 1 * (C * |y-x|) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hdist x y) (hE.2.1 y) (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul (hw x) (hE.2.2 x y) (abs_nonneg _) zero_le_one)
      _ = (C+C) * |y-x| := by ring
  obtain ⟨P, hP⟩ := primitivaGlobal hG
  let F := fun x => P x + (f l - P l)
  have hF : Global F G := by
    intro a b
    have hconst : Deriva a b (fun _ => f l - P l) (fun _ => 0) := fun z _ => fija a b _ z
    simpa only [F, add_zero] using (hP a b).suma hconst
  have hl : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have hr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have hFeq (x : ℝ) (hx : x ∈ Icc l r) : F x = f x := by
    have hdiff : Lip l r 0 (fun z => F z - f z) :=
      lipDer ((hF l r).resta hd) (fun z hz => by simp [hGeq z hz])
    have he := hdiff l hl x hx
    dsimp only at he
    rw [zero_mul, abs_nonpos_iff] at he
    have hstart : F l = f l := by unfold F; ring
    linarith only [he, hstart]
  have exterior (x y : ℝ) (hxy : x ≤ y) (hout : y ≤ l-1 ∨ r+1 ≤ x) : F x = F y := by
    have hdiff : Lip x y 0 F := by
      apply lipDer (hF x y)
      intro z hz
      have he : z ≤ l-1 ∨ r+1 ≤ z := hout.imp (hz.2.trans ·) (·.trans hz.1)
      simp [hzero z he]
    have he := hdiff x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at he
    exact he.symm
  have hLip := SuavGlobalLip hF hGb
  have cerca (x t : ℝ) (ht : t ∈ Icc l r) (h1 : t-1 ≤ x) (h2 : x ≤ t+1) :
      |F x| ≤ B+C := by
    have hxt : |x-t| ≤ 1 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
    calc
      _ = |F t + (F x - F t)| := by congr 1; ring
      _ ≤ |F t| + |F x - F t| := abs_add_le _ _
      _ ≤ B + C * 1 := add_le_add (by rw [hFeq t ht]; exact hf.2.1 t ht)
        ((hLip t x).trans (mul_le_mul_of_nonneg_left hxt hC))
      _ = B+C := by rw [mul_one]
  have hFb (x : ℝ) : |F x| ≤ B+C := by
    rcases le_total x l with hx | hx
    · rcases le_total x (l-1) with h | h
      · rw [exterior x (l-1) h (Or.inl le_rfl)]
        exact cerca _ l hl le_rfl (by linarith)
      · exact cerca x l hl h (by linarith only [hx])
    · rcases le_total x r with h | h
      · rw [hFeq x ⟨hx, h⟩]
        exact (hf.2.1 x ⟨hx, h⟩).trans (le_add_of_nonneg_right hC)
      · rcases le_total x (r+1) with h' | h'
        · exact cerca x r hr (by linarith only [h]) h'
        · rw [← exterior (r+1) x h' (Or.inr le_rfl)]
          exact cerca _ r hr (by linarith) le_rfl
  have hGb' (x : ℝ) : |G x| ≤ B+C := (hGb x).trans (le_add_of_nonneg_left hB)
  exact ⟨B+C, F, G, ⟨⟨add_nonneg hB hC, hFb, SuavGlobalLip hF hGb'⟩, hF, hGb', C+C, hG⟩,
    fun x hx => ⟨hFeq x hx, hGeq x hx⟩⟩

end ReinasGanancia
