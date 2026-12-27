import ReinasEmpareja

/-! Comparación de dos prescripciones de tamaños arbitrarios. Se añade
el mismo sitio al segundo grupo y a la unión, de modo que cada paso
de la inducción conserva el factor inverso de la dimensión. -/
namespace ReinasNexos.DosGrupos
open Finset ReinasExtraccion ReinasEmpareja
open Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {s : ℕ} {C K L α : ℝ} {A : Finset (Sitio s)}
    {Dg : Sitio s → Sitio s → Prop} {D : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ}

theorem restringe {S T : Finset (Sitio s)} (he : ejesLibres S) (ht : T ⊆ S) :
    ejesLibres T :=
  ⟨fun _ hx _ hy hxy => he.1 (ht hx) (ht hy) hxy,
   fun _ hx _ hy hxy => he.2 (ht hx) (ht hy) hxy⟩

theorem insercion
    (hstep : ∀ (T : Finset (Fin s × Fin s)) (i j : Fin s),
      i ∉ T.image Prod.fst → j ∉ T.image Prod.snd →
      |P (insert (i,j) T) - D i j * P T| ≤
        (L*((T.card:ℝ)+1)/s) * ((K+C)/s)^(T.card+1))
    {T : Finset (Sitio s)} {x : Sitio s} (hn : x ∉ T) (he : ejesLibres (insert x T)) :
    |P (insert x T) - D x.1 x.2 * P T| ≤
      (L/s)*((T.card:ℝ)+1) * ((K+C)/s)^(T.card+1) := by
  have hx : x ∈ insert x T := mem_insert_self _ _
  have ht : T ⊆ insert x T := subset_insert _ _
  have hi : x.1 ∉ T.image Prod.fst := by
    intro hi
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hi
    exact hn ((he.1 (ht hy) hx hyx) ▸ hy)
  have hj : x.2 ∉ T.image Prod.snd := by
    intro hj
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hj
    exact hn ((he.2 (ht hy) hx hyx) ▸ hy)
  rw [div_mul_eq_mul_div L]
  exact hstep T x.1 x.2 hi hj

theorem compara (a b c d p x : ℝ) :
    |a - p*c| ≤ |a-x*b| + |p| * |c-x*d| + |x| * |b-p*d| := by
  rw [show a - p*c = ((a-x*b) - p*(c-x*d)) + x*(b-p*d) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [abs_mul] using abs_sub (a-x*b) (p*(c-x*d))
  exact le_of_eq (abs_mul _ _)

theorem lineal (n : ℕ) : (n:ℝ)+1 ≤ (4:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,show 0 ≤ (n:ℝ) by positivity]

theorem absorbe {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (u v : ℕ) :
    q * (((u+v:ℕ):ℝ)+1) * b^(u+v+1) +
      b^u * (q * ((v:ℝ)+1) * b^(v+1)) +
      b * (q * (4*b)^(u+v)) ≤ q * (4*b)^(u+v+1) := by
  have hv : (v:ℝ) + 1 ≤ (4:ℝ)^(u+v) := by
    have hh : (v:ℝ) ≤ ((u+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left v u
    linarith only [hh,lineal (u+v)]
  have hl : (((u+v:ℕ):ℝ)+1) + ((v:ℝ)+1) + (4:ℝ)^(u+v) ≤ (4:ℝ)^(u+v+1) := by
    rw [pow_succ]
    linarith only [hv,lineal (u+v),show 0 ≤ (4:ℝ)^(u+v) by positivity]
  calc
    _ = q * ((((u+v:ℕ):ℝ)+1) + ((v:ℝ)+1) + (4:ℝ)^(u+v)) * b^(u+v+1) := by
      simp only [mul_pow,pow_add,pow_one]
      ring
    _ ≤ q * (4:ℝ)^(u+v+1) * b^(u+v+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hq) (pow_nonneg hb _)
    _ = _ := by rw [mul_pow,mul_assoc]

theorem covarianza (h : Cotas A Dg D P C K α) (hs : 0 < (s:ℝ)) (hk : 0 < K)
    (hc : 0 < C) (hL : 0 < L) (hD : ∀ i j, |D i j| ≤ C/s)
    (hstep : ∀ (T : Finset (Fin s × Fin s)) (i j : Fin s),
      i ∉ T.image Prod.fst → j ∉ T.image Prod.snd →
      |P (insert (i,j) T) - D i j * P T| ≤
        (L*((T.card:ℝ)+1)/s) * ((K+C)/s)^(T.card+1))
    {U V : Finset (Fin s × Fin s)} (hd : Disjoint U V) (he : ejesLibres (U ∪ V)) :
    |P (U ∪ V) - P U * P V| ≤ (L/s) * ((4*(K+C))/s)^(U ∪ V).card := by
  let b := (K+C)/s
  have hb : 0 ≤ b := (div_pos (add_pos hk hc) hs).le
  have hu : |P U| ≤ b^U.card := (h.todas U).trans
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hc.le) hs.le) _)
  rw [mul_div_assoc (4:ℝ) (K+C)]
  induction V using Finset.induction_on with
  | empty =>
    rw [union_empty,h.origen,mul_one,sub_self,abs_zero]
    positivity
  | @insert x V hx ih =>
    obtain ⟨hx',hd'⟩ := disjoint_insert_right.mp hd
    have hn : x ∉ U ∪ V := by simp [hx,hx']
    rw [union_insert] at he ⊢
    have hp := ih hd' (restringe he (subset_insert _ _))
    have he₁ := insercion hstep hn he
    have he₂ := insercion hstep hx (restringe he (insert_subset_insert x subset_union_right))
    have hm : |D x.1 x.2| ≤ b :=
      (hD x.1 x.2).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hk.le) hs.le)
    refine (compara (P (insert x (U ∪ V))) (P (U ∪ V)) (P (insert x V)) (P V) (P U)
      (D x.1 x.2)).trans ?_
    refine (add_le_add (add_le_add he₁ (mul_le_mul hu he₂ (abs_nonneg _) (pow_nonneg hb _)))
      (mul_le_mul hm hp (abs_nonneg _) hb)).trans ?_
    rw [card_insert_of_not_mem hn,card_union_of_disjoint hd']
    exact absorbe hb (div_pos hL hs).le U.card V.card

end
end ReinasNexos.DosGrupos
