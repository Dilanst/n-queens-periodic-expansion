import ReinasMascara.AxialMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {m : ℕ} {p : Fin m → Fin m → ℝ} {γ : ℝ}

theorem abreAxial (hp : bistocastica p) (x y : Fin m → ℝ) :
    (∑ i, ∑ j, p i j * (x i + y j)^2) =
      (∑ i, (x i)^2) + (∑ j, (y j)^2) + 2 * ∑ i, x i * ∑ j, p i j * y j := by
  have hx (i : Fin m) : (∑ j, p i j * (x i)^2) = (x i)^2 := by
    rw [←sum_mul,hp.2.1,one_mul]
  have hy : (∑ i, ∑ j, p i j * (y j)^2) = ∑ j, (y j)^2 := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    rw [←sum_mul,hp.2.2,one_mul]
  have h (i j : Fin m) : p i j * (x i + y j)^2 =
      p i j * (x i)^2 + p i j * (y j)^2 + 2 * (x i * (p i j * y j)) := by ring
  simp only [h,sum_add_distrib,hx,hy,←mul_sum]

theorem cruzAxial (hγ : γ ≤ 1) (hp : segunda p γ) (x z : Fin m → ℝ)
    (hz : (∑ j, z j) = 0) :
    -(1-γ)*((∑ i, (x i)^2) + ∑ j, (z j)^2) ≤ 2*∑ i, x i * ∑ j, p i j * z j := by
  let X := ∑ i, (x i)^2
  let Z := ∑ j, (z j)^2
  let P := fun i => ∑ j, p i j * z j
  let S := ∑ i, x i * P i
  have hx : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hz' : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hs : S^2 ≤ X * ((1-γ)^2 * Z) :=
    (sum_mul_sq_le_sq_mul_sq univ x P).trans (mul_le_mul_of_nonneg_left (hp z hz) hx)
  have hu : (-(2*S))^2 ≤ ((1-γ)*(X+Z))^2 := by
    linarith only [hs,sq_nonneg ((1-γ)*(X-Z))]
  have hl : 0 ≤ (1-γ)*(X+Z) := mul_nonneg (sub_nonneg.mpr hγ) (add_nonneg hx hz')
  have he : -(2*S) ≤ (1-γ)*(X+Z) := by
    by_contra! ht
    exact (not_lt_of_ge hu) (pow_lt_pow_left₀ ht hl (by decide : 2 ≠ 0))
  change -(1-γ)*(X+Z) ≤ 2*S
  linarith only [he]

/-- Centrar y basta. Por la igualdad de sumas el producto con su media
es positivo, incluso si x no está centrado. -/
theorem gapAxial : LeyGapAxial := by
  intro m p γ hm _ hγ hp hs x y he
  let b := (∑ j, y j)/(m:ℝ)
  let z := fun j => y j - b
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb : (m:ℝ)*b = ∑ j, y j := mul_div_cancel₀ _ hm'.ne'
  have hz : (∑ j, z j) = 0 := by
    simp only [z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb,sub_self]
  have hv : (∑ j, (z j)^2) ≤ ∑ j, (y j)^2 := by
    have hyj (j : Fin m) : (z j)^2 = (y j)^2 - 2*b*y j + b^2 := by unfold z; ring
    simp only [hyj,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have ht : 2*b*((m:ℝ)*b) = 2*b*(∑ j, y j) := by rw [hb]
    linarith only [ht,
      mul_nonneg hm'.le (sq_nonneg b)]
  have hd (i : Fin m) : (∑ j, p i j * z j) = (∑ j, p i j * y j) - b := by
    simp only [z,mul_sub,sum_sub_distrib,←sum_mul,hp.2.1,one_mul]
  have ht : (∑ i, x i * ∑ j, p i j * z j) ≤ (∑ i, x i * ∑ j, p i j * y j) := by
    simp only [hd,mul_sub,sum_sub_distrib,←sum_mul,he]
    exact sub_le_self _ (by rw [←hb,mul_assoc,←sq]; exact mul_nonneg hm'.le (sq_nonneg _))
  rw [abreAxial hp]
  linarith only [cruzAxial hγ hs x z hz,ht,
    mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hγ)]

end
end ReinasMascara
