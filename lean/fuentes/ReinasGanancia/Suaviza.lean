import ReinasGanancia.EnunciadosSuav
import ReinasTaylor.Primitiva
import ReinasTaylor.Variacion

namespace ReinasGanancia
open ReinasTaylor Set

/-- Proyección al intervalo. A la izquierda y derecha se mantienen
los valores de los extremos, sin aumentar la constante de Lipschitz. -/
theorem extension : LeyExtension := by
  intro l r B f hlr hf
  let q := fun x : ℝ => max (min x r) l
  have hq (x : ℝ) : q x ∈ Icc l r :=
    ⟨le_max_right _ _, max_le (min_le_right _ _) hlr⟩
  have hdist (x y : ℝ) : |q y - q x| ≤ |y-x| := by
    calc
      _ ≤ |min y r - min x r| := abs_max_sub_max_le_abs _ _ _
      _ ≤ max |y-x| |r-r| := abs_min_sub_min_le_max _ _ _ _
      _ = |y-x| := by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine ⟨fun x => f (q x), ⟨hf.1, fun x => hf.2.1 _ (hq x), ?_⟩, ?_⟩
  · intro x y
    exact (hf.2.2 _ (hq x) _ (hq y)).trans (mul_le_mul_of_nonneg_left (hdist x y) hf.1)
  · intro x hx
    simp only [q, min_eq_left hx.2, max_eq_left hx.1]

/-- En los intervalos simétricos las primitivas se normalizan en cero.
Sobre su intersección la diferencia tiene constante de Lipschitz cero. -/
theorem primitivaGlobal : LeyPrimitivaGlobal := by
  intro B f hf
  have existe (t : ℝ) : ∃ H, Deriva (-|t|) |t| H f := by
    have h := abs_nonneg t
    have hl : Lip (-|t|) |t| B f := fun x _ y _ => hf.2.2 x y
    obtain ⟨H, _, hd⟩ := primitiva (by linarith only [h]) hf.1 hl
    exact ⟨H, hd⟩
  let H := fun t => Classical.choose (existe t)
  have hd (t : ℝ) : Deriva (-|t|) |t| (H t) f := Classical.choose_spec (existe t)
  let P := fun x => H x x - H x 0
  have igual (x t : ℝ) (h : |x| ≤ |t|) : P x = H t x - H t 0 := by
    have d := (hd x).resta ((hd t).recorte (neg_le_neg h) h)
    have hl : Lip (-|x|) |x| 0 (fun z => H x z - H t z) :=
      lipDer d (fun z _ => by simp)
    have he := hl 0 ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩ x
      ⟨neg_abs_le x, le_abs_self x⟩
    rw [zero_mul, abs_nonpos_iff] at he
    dsimp only at he
    unfold P
    linarith only [he]
  refine ⟨P, ?_⟩
  intro l r
  let t := max |l| |r|
  have ht : t ≤ |t| := le_abs_self t
  have hl : -|t| ≤ l :=
    (neg_le_neg ((le_max_left |l| |r|).trans ht)).trans (neg_abs_le l)
  have hr : r ≤ |t| := (le_abs_self r).trans ((le_max_right |l| |r|).trans ht)
  have sub (z : ℝ) (hz : z ∈ Icc l r) : |z| ≤ |t| :=
    abs_le.mpr ⟨hl.trans hz.1, hz.2.trans hr⟩
  intro x hx ε hε
  obtain ⟨δ, hδ, h⟩ := (hd t).recorte hl hr x hx ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hxy
  rw [igual y t (sub y hy), igual x t (sub x hx), sub_sub_sub_cancel_right]
  exact h y hy hxy

theorem SuavGlobalLip : LeySuavGlobalLip := by
  intro B F f hF hb x y
  exact lipDer (hF (min x y) (max x y)) (fun z _ => hb z)
    x ⟨min_le_left _ _, le_max_left _ _⟩ y ⟨min_le_right _ _, le_max_right _ _⟩

/-- La media se obtiene del incremento de P. Su derivada es el
cociente de incrementos de f, incluso fuera del intervalo original. -/
theorem SuavMedia : LeySuavMedia := by
  intro B h P f hf hP hh
  have hB := hf.1
  have cota (u : ℝ → ℝ) (hu : ∀ x y, |u y - u x| ≤ B * |y-x|) (x : ℝ) :
      |SuavCociente h u x| ≤ B := by
    rw [SuavCociente, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    simpa only [add_sub_cancel_left, abs_of_pos hh] using hu x (x+h)
  have hd : Global (SuavCociente h P) (SuavCociente h f) := by
    intro a b
    have tras : Deriva a b (fun x => P (x+h)) (fun x => f (x+h)) := by
      have mapa : ∀ z ∈ Icc a b, 1*z+h ∈ Icc (a+h) (b+h) := by
        intro z hz
        rw [one_mul]
        exact ⟨add_le_add_right hz.1 _, add_le_add_right hz.2 _⟩
      intro x hx
      simpa only [one_mul] using afin mapa (hP (a+h) (b+h) _ (mapa x hx))
    change Deriva a b (fun x => (P (x+h) - P x) / h) (fun x => (f (x+h) - f x) / h)
    simpa only [div_eq_inv_mul] using (tras.resta (hP a b)).por producto h⁻¹
  have hG := cota f hf.2.2
  have hF := cota P (SuavGlobalLip hP hf.2.1)
  refine ⟨⟨hB, hF, SuavGlobalLip hd hG⟩, hd, hG, ?_, ?_⟩
  · refine ⟨by positivity, fun x => (hG x).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    intro x y
    have ht : |f (y+h) - f (x+h)| ≤ B * |y-x| := by
      simpa only [add_sub_add_right_eq_sub] using hf.2.2 (x+h) (y+h)
    rw [SuavCociente, SuavCociente, ← sub_div, abs_div, abs_of_pos hh]
    calc
      _ = |(f (y+h) - f (x+h)) - (f y - f x)| / h := by
        rw [show f (y+h) - f y - (f (x+h) - f x) =
          (f (y+h) - f (x+h)) - (f y - f x) by ring]
      _ ≤ (B * |y-x| + B * |y-x|) / h :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ht (hf.2.2 x y))) hh.le
      _ = 2*B/h * |y-x| := by ring
      _ ≤ (B + 2*B/h) * |y-x| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (abs_nonneg _)
  · intro x
    have hx : x ≤ x+h := le_add_of_nonneg_right hh.le
    have hl : Lip x (x+h) B f := fun u _ v _ => hf.2.2 u v
    have he := errorLineal hB (hP x (x+h)) hl x ⟨le_rfl, hx⟩ (x+h) ⟨hx, le_rfl⟩
    rw [add_sub_cancel_left, abs_of_pos hh, pow_two, ← mul_assoc] at he
    have eq : SuavCociente h P x - f x = (P (x+h) - P x - f x * h) / h := by
      rw [SuavCociente, sub_div _ (f x * h), mul_div_cancel_right₀ _ hh.ne']
    rw [eq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact he

theorem suaviza : LeySuaviza := by
  intro B f hf ε hε
  obtain ⟨P, hP⟩ := primitivaGlobal hf
  have hB := hf.1
  have hpos : 0 < B+1 := by positivity
  let h := ε / (B+1)
  have hh : 0 < h := div_pos hε hpos
  obtain ⟨hF, hd, hG, hl, he⟩ := SuavMedia hf hP hh
  refine ⟨SuavCociente h P, SuavCociente h f, ⟨hF, hd, hG, _, hl⟩, ?_⟩
  intro x
  calc
    _ ≤ B*h := he x
    _ ≤ (B+1)*h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le
    _ = ε := mul_div_cancel₀ _ hpos.ne'

end ReinasGanancia
