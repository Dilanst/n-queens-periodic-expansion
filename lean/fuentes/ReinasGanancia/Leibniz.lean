import ReinasGanancia.Area
import ReinasTaylor.Variacion

namespace ReinasGanancia
open ReinasTaylor Set

/-- Se congela la sección en x. Las dos correcciones de borde usan
la misma primitiva de F y que el interior. El argumento conserva la
orientación de los extremos incluso cuando el ancho se anula. -/
theorem leibniz : LeyLeibniz := by
  classical
  intro a b l r F G u v du dv I J hrect hu hv hmap hI hJ x hx
  obtain ⟨_, hlr, hder, M, hM, hG, hFx, hFt⟩ := hrect
  -- Una perturbación cuadrática local conserva la pendiente.
  have conserva {f g : ℝ → ℝ} {d : ℝ} (hg : Pend a b g x d)
      (C ρ : ℝ) (hC : 0 ≤ C) (hρ : 0 < ρ)
      (he : ∀ y ∈ Icc a b, |y-x| ≤ ρ →
        |f y - f x - (g y - g x)| ≤ C * |y-x|^2) : Pend a b f x d := by
    intro ε hε
    have he2 : 0 < ε/2 := by positivity
    obtain ⟨δ, hδ, hδg⟩ := hg (ε/2) he2
    have hK : 0 < C+1 := by positivity
    refine ⟨min ρ (min δ (ε/2/(C+1))), lt_min hρ (lt_min hδ (div_pos he2 hK)), ?_⟩
    intro y hy hxy
    obtain ⟨hR, hxy'⟩ := le_min_iff.mp hxy
    obtain ⟨hD, hE⟩ := le_min_iff.mp hxy'
    have hpe : C * |y-x| ≤ ε/2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg _)).trans ((le_div_iff₀ hK).mp hE)
    calc
      _ = |(f y - f x - (g y - g x)) + (g y - g x - d*(y-x))| := by congr 1; ring
      _ ≤ C * |y-x|^2 + ε/2 * |y-x| :=
        (abs_add_le _ _).trans (add_le_add (he y hy hR) (hδg y hy hD))
      _ ≤ ε/2 * |y-x| + ε/2 * |y-x| := by
        rw [pow_two, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hpe (abs_nonneg _)) le_rfl
      _ = ε * |y-x| := by ring
  -- Solo se necesitan primitivas transversales para los parámetros de la pieza.
  have ex (y : ℝ) (hy : y ∈ Icc a b) := primitiva hlr hM (hFt y hy)
  let P : Peso := fun y => if hy : y ∈ Icc a b then Classical.choose (ex y hy) else 0
  have hP (y : ℝ) (hy : y ∈ Icc a b) : Deriva l r (P y) (F y) := by
    unfold P
    rw [dif_pos hy]
    exact (Classical.choose_spec (ex y hy)).2
  let fijo := fun y => P y (v x) - P y (u x)
  have interior : Pend a b fijo x (J x) := by
    let W := v x - u x
    have lin : Pend a b (fun y => J x * (y-x)) x (J x) := by
      simpa only [mul_one] using (recta a b x x).por producto (J x)
    refine conserva lin (|W| * M) 1 (by positivity) one_pos ?_
    intro y hy _
    have tramo (z : ℝ) (hz : z ∈ Icc a b) : Area (u x) (v x) (F z) (fijo z) :=
      primitivaArea (hP z hz) (hmap x hx).1 (hmap x hx).2
    have integral := intResta (intResta (tramo y hy) (tramo x hx)) (intPor (hJ x hx) (y-x))
    rw [sub_self, mul_zero, sub_zero, mul_comm (J x)]
    refine intCota integral ?_
    intro t ht
    let q := u x + W*t
    have hq : q ∈ Icc l r := by
      unfold q W
      rw [add_comm]
      exact segmento (hmap x hx).1 (hmap x hx).2 t ht
    change |W * F y q - W * F x q - (y-x) * (W * G x q)| ≤ _
    calc
      _ = |W * (F y q - F x q - G x q*(y-x))| := by congr 1; ring
      _ ≤ |W| * M * |y-x|^2 := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (errorLineal hM (hder q hq) (hG q hq) x hx y hy) (abs_nonneg _)
  -- Una sola estimación para cualquiera de los dos extremos móviles.
  let borde := fun (w : ℝ → ℝ) (y : ℝ) => P y (w y) - P y (w x)
  have lateral (w dw : ℝ → ℝ) (hw : Deriva a b w dw)
      (hmem : ∀ y ∈ Icc a b, w y ∈ Icc l r) :
      Pend a b (borde w) x (dw x * F x (w x)) := by
    let K := 1 + |dw x|
    have hK : 0 < K := by unfold K; positivity
    obtain ⟨ρ, hρ, he⟩ := hw x hx 1 one_pos
    rw [mul_comm (dw x)]
    refine conserva ((hw x hx).por producto (F x (w x)))
      (M*K^2 + M*K) ρ (by positivity) hρ ?_
    intro y hy hxy
    have inc : |w y - w x| ≤ K * |y-x| := by
      calc
        _ = |w y - w x - dw x*(y-x) + dw x*(y-x)| := by rw [sub_add_cancel]
        _ ≤ 1 * |y-x| + |dw x*(y-x)| :=
          (abs_add_le _ _).trans (add_le_add (he y hy hxy) le_rfl)
        _ = K * |y-x| := by rw [abs_mul, ← add_mul]
    have resto := errorLineal hM (hP y hy) (hFt y hy) (w x) (hmem x hx) (w y) (hmem y hy)
    have cambio := hFx (w x) (hmem x hx) x hx y hy
    unfold borde
    calc
      _ = |(P y (w y) - P y (w x) - F y (w x)*(w y-w x)) +
          (F y (w x)-F x (w x))*(w y-w x)| := by congr 1; ring
      _ ≤ M * (K * |y-x|)^2 + (M * |y-x|) * (K * |y-x|) := by
        apply (abs_add_le _ _).trans
        apply add_le_add
        · exact resto.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) inc 2) hM)
        · rw [abs_mul]
          exact mul_le_mul cambio inc (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))
      _ = (M*K^2 + M*K) * |y-x|^2 := by ring
  have pend := (interior.suma (lateral v dv hv (fun y hy => (hmap y hy).2))).resta
    (lateral u du hu (fun y hy => (hmap y hy).1))
  have total (y : ℝ) (hy : y ∈ Icc a b) : I y = fijo y + borde v y - borde u y := by
    rw [unicaArea (hI y hy) (primitivaArea (hP y hy) (hmap y hy).1 (hmap y hy).2)]
    unfold fijo borde
    ring
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := pend ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hxy
  rw [total y hy, total x hx]
  exact he y hy hxy

end ReinasGanancia
