import ReinasTaylor.EnunciadosProducto

namespace ReinasTaylor

/-- Se controlan por separado los dos restos lineales y el producto de
incrementos. El radio común absorbe una potencia de la distancia. -/
theorem producto : LeyProducto := by
  intro a b x u v f g hf hg ε hε
  let U := 1 + |u|
  let V := 1 + |v|
  let K := U * V + |g x| + |f x|
  have hu : 0 < U := by unfold U; positivity
  have hv : 0 < V := by unfold V; positivity
  have hK : 0 < K := by unfold K; positivity
  let η := min 1 (ε / K)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε hK)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηK : η * K ≤ ε := (le_div_iff₀ hK).mp (min_le_right _ _)
  obtain ⟨δf, hδf, hf'⟩ := hf η hη
  obtain ⟨δg, hδg, hg'⟩ := hg η hη
  refine ⟨min (min δf δg) η, lt_min (lt_min hδf hδg) hη, ?_⟩
  intro y hy hδ
  obtain ⟨hfg, hsmall⟩ := le_min_iff.mp hδ
  obtain ⟨hyf, hyg⟩ := le_min_iff.mp hfg
  have rf := hf' y hy hyf
  have rg := hg' y hy hyg
  have incremento (w d : ℝ) (h : |w - d*(y-x)| ≤ η * |y-x|) :
      |w| ≤ (1 + |d|) * |y-x| := by
    calc
      _ = |w - d*(y-x) + d*(y-x)| := by rw [sub_add_cancel]
      _ ≤ |w - d*(y-x)| + |d*(y-x)| := abs_add_le _ _
      _ ≤ 1 * |y-x| + |d*(y-x)| :=
        add_le_add (h.trans (mul_le_mul_of_nonneg_right hη1 (abs_nonneg _))) le_rfl
      _ = _ := by rw [abs_mul, add_mul]
  have cruzado : |(f y - f x) * (g y - g x)| ≤ U * V * (η * |y-x|) := by
    rw [abs_mul]
    calc
      _ ≤ (U * |y-x|) * (V * |y-x|) :=
        mul_le_mul (incremento _ _ rf) (incremento _ _ rg) (abs_nonneg _)
          (mul_nonneg hu.le (abs_nonneg _))
      _ = U * V * (|y-x| * |y-x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)) (mul_nonneg hu.le hv.le)
  have linealf : |g x * (f y - f x - u*(y-x))| ≤ |g x| * (η * |y-x|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left rf (abs_nonneg _)
  have linealg : |f x * (g y - g x - v*(y-x))| ≤ |f x| * (η * |y-x|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left rg (abs_nonneg _)
  calc
    _ = |(f y - f x) * (g y - g x) + g x * (f y - f x - u*(y-x)) +
        f x * (g y - g x - v*(y-x))| := by congr 1; ring
    _ ≤ U * V * (η * |y-x|) + |g x| * (η * |y-x|) + |f x| * (η * |y-x|) :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add cruzado linealf)) linealg)
    _ = η * K * |y-x| := by unfold K; ring
    _ ≤ ε * |y-x| := mul_le_mul_of_nonneg_right hηK (abs_nonneg _)

/-- La escala positiva 1 + |s| también cubre el cambio constante y las
ramas que invierten la orientación del intervalo. -/
theorem afin : LeyAfin := by
  intro a b c d x u s t f hmap hf ε hε
  let K := 1 + |s|
  have hK : 0 < K := by unfold K; positivity
  have hs : |s| ≤ K := le_add_of_nonneg_left zero_le_one
  obtain ⟨δ, hδ, h⟩ := hf (ε/K) (div_pos hε hK)
  refine ⟨δ/K, div_pos hδ hK, ?_⟩
  intro y hy hr
  have distancia : |s*y+t - (s*x+t)| = |s| * |y-x| := by
    rw [show s*y+t - (s*x+t) = s*(y-x) by ring, abs_mul]
  have radio : |s*y+t - (s*x+t)| ≤ δ := by
    rw [distancia, mul_comm]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ((le_div_iff₀ hK).mp hr)
  have escala : ε/K * |s| ≤ ε := by
    calc
      _ ≤ ε/K * K := mul_le_mul_of_nonneg_left hs (div_pos hε hK).le
      _ = ε := div_mul_cancel₀ _ hK.ne'
  calc
    _ = |f (s*y+t) - f (s*x+t) - u * (s*y+t - (s*x+t))| := by congr 1; ring
    _ ≤ ε/K * |s*y+t - (s*x+t)| := h _ (hmap y hy) radio
    _ = ε/K * |s| * |y-x| := by rw [distancia, mul_assoc]
    _ ≤ ε * |y-x| := mul_le_mul_of_nonneg_right escala (abs_nonneg _)

end ReinasTaylor
