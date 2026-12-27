import ReinasEmpareja

/-! En la primera configuración de dos pares, las mismas inserciones
se comparan en el menor condicionado por el primer par y en la cara
vacía. Los cuatro errores conservan un factor inverso de la dimensión. -/
namespace ReinasNexos.Cuatro
open Finset ReinasExtraccion ReinasEmpareja
open Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {s : ℕ} {C K L α : ℝ} {A : Finset (Sitio s)}
    {Dg : Sitio s → Sitio s → Prop} {D : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ}

theorem insercion (h : Cotas A Dg D P C K α) (hL : 0 < L)
    (hD : ∀ i j, |D i j| ≤ C/s)
    (hstep : ∀ (T : Finset (Fin s × Fin s)) (i j : Fin s),
      T.card ≤ 3 → i ∉ T.image Prod.fst → j ∉ T.image Prod.snd →
      |P (insert (i,j) T) - D i j * P T| ≤ L/(s:ℝ) * (D i j * P T))
    {W T : Finset (Sitio s)} {x : Sitio s}
    (he : ejesLibres W) (ht : T ⊆ W) (hx : x ∈ W) (hn : x ∉ T) (hc : T.card ≤ 3) :
    |P (insert x T) - D x.1 x.2 * P T| ≤ L/s * (C/s * (K/s)^T.card) := by
  have hi : x.1 ∉ T.image Prod.fst := by
    intro hi
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hi
    exact hn ((he.1 (ht hy) hx hyx) ▸ hy)
  have hj : x.2 ∉ T.image Prod.snd := by
    intro hj
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hj
    exact hn ((he.2 (ht hy) hx hyx) ▸ hy)
  refine (hstep T x.1 x.2 hc hi hj).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (hD x.1 x.2) (h.todas T) (abs_nonneg _) ((abs_nonneg _).trans (hD x.1 x.2))

theorem compara (a b c d e x y : ℝ) :
    |a - e*c| ≤ |a-x*b| + |e| * |c-x*d| + |x| * (|b-y*e| + |e| * |d-y|) := by
  rw [show a - e*c = ((a-x*b) - e*(c-x*d)) + x*((b-y*e) - e*(d-y)) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [abs_mul] using abs_sub (a-x*b) (e*(c-x*d))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [abs_mul] using abs_sub (b-y*e) (e*(d-y))

theorem covarianza (h : Cotas A Dg D P C K α) (hk : 0 < K) (hL : 0 < L)
    (hs : 0 < (s:ℝ)) (hD : ∀ i j, |D i j| ≤ C/s)
    (hstep : ∀ (T : Finset (Fin s × Fin s)) (i j : Fin s),
      T.card ≤ 3 → i ∉ T.image Prod.fst → j ∉ T.image Prod.snd →
      |P (insert (i,j) T) - D i j * P T| ≤ L/(s:ℝ) * (D i j * P T))
    {U V : Finset (Fin s × Fin s)}
    (hu : U.card = 2) (hv : V.card = 2) (hd : Disjoint U V) (he : ejesLibres (U ∪ V)) :
    |P (U ∪ V) - P U * P V| ≤ 2*L*C*K^2*(K+C)/(s:ℝ)^5 := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hv
  obtain ⟨hx,hy⟩ := disjoint_insert_right.mp hd
  have hy' : y ∉ U := fun hh => disjoint_left.mp hy hh (mem_singleton_self y)
  have hx' : x ∉ U ∪ {y} := by simp [hx,hxy]
  have hc : (U ∪ {y}).card = 3 := by rw [card_union_of_disjoint hy,hu,card_singleton]
  rw [union_insert] at he ⊢
  let W := insert x (U ∪ {y})
  have hxw : x ∈ W := mem_insert_self _ _
  have hyw : y ∈ W := by simp [W]
  have ht : U ∪ {y} ⊆ W := subset_insert _ _
  have e₃ := insercion h hL hD hstep he ht hxw hx' hc.le
  have e₂ := insercion h hL hD hstep he (show U ⊆ W from
    fun _ hi => ht (mem_union_left _ hi)) hyw hy' (by omega)
  have e₁ := insercion h hL hD hstep he (singleton_subset_iff.mpr hyw) hxw
    (show x ∉ ({y} : Finset _) by simpa using hxy) (by simp)
  have e₀ := insercion h hL hD hstep he (empty_subset _) hyw (not_mem_empty _) (by simp)
  rw [hc] at e₃
  rw [hu,show insert y U = U ∪ {y} by ext a; simp [or_comm]] at e₂
  rw [card_singleton,pow_one] at e₁
  simp only [h.origen,mul_one,card_empty,pow_zero,insert_empty_eq] at e₀
  have hu' : |P U| ≤ (K/s)^2 := by simpa only [hu] using h.todas U
  have hk' : 0 ≤ (K/s)^2 := (pow_pos (div_pos hk hs) _).le
  have hxD := hD x.1 x.2
  have hc' := (abs_nonneg _).trans hxD
  refine (compara (P (insert x (U ∪ {y}))) (P (U ∪ {y})) (P {x,y}) (P {y}) (P U)
    (D x.1 x.2) (D y.1 y.2)).trans ?_
  refine (add_le_add (add_le_add e₃ (mul_le_mul hu' e₁ (abs_nonneg _) hk'))
    (mul_le_mul hxD (add_le_add e₂ (mul_le_mul hu' e₀ (abs_nonneg _) hk'))
      (by positivity) hc')).trans ?_
  apply le_of_eq
  field_simp
  ring

end
end ReinasNexos.Cuatro
