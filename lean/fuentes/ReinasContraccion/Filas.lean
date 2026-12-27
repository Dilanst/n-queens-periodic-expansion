import ReinasTransferencias.Llegada

namespace ReinasContraccion.Filas
open Finset ReinasTransferencias
open scoped Classical
noncomputable section

variable {s : ℕ} {A : Finset (Fin s × Fin s)}
  (W : Finset (Fin s × Fin s) → ℂ) (a : Finset (Fin s) → ℝ)

def colapsa (A : Finset (Fin s × Fin s)) (W : Finset (Fin s × Fin s) → ℂ)
    (S : Finset (Fin s)) : ℝ :=
  ∑ U ∈ A.powerset, if U.image Prod.fst = S then (W U).re else 0

def cuenta (a : Finset (Fin s) → ℝ) (Y : Finset (Fin s)) :=
  ∑ S ∈ Y.powerset, a S

def precio (a : Finset (Fin s) → ℝ) :=
  ∑ S, |a S| * 4^S.card

theorem pagos : cuenta (colapsa A W) = Llegada.pago A W := by
  funext Y
  unfold cuenta colapsa Llegada.pago
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_ite_eq]
  by_cases h : U.image Prod.fst ⊆ Y <;> simp [h]

theorem cota : precio (colapsa A W) ≤ Activa.precio A W := by
  unfold precio colapsa Activa.precio
  calc
    _ ≤ ∑ S : Finset (Fin s), ∑ U ∈ A.powerset,
          if U.image Prod.fst = S then ‖W U‖ * 4^U.card else 0 := by
      refine sum_le_sum fun S _ => ?_
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun U _ => ?_
      by_cases h : U.image Prod.fst = S
      · subst S
        rw [if_pos rfl,if_pos rfl]
        exact mul_le_mul (Complex.abs_re_le_norm _) (pow_le_pow_right₀ (by norm_num)
          card_image_le) (by positivity) (by positivity)
      simp [h]
    _ = _ := by rw [sum_comm]; simp

theorem punto {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
    (h : ReinasNexos.Escala.Equilibrio A C σ M u v) :
    ∃ e : Fin s → Fin s × Fin s, (∀ i, e i ∈ A) ∧ ∀ i, (e i).1 = i := by
  have hu := prod_ne_zero_iff.mp (left_ne_zero_of_mul h.2.2.2.2.ne')
  have hv := prod_ne_zero_iff.mp (right_ne_zero_of_mul h.2.2.2.2.ne')
  have hh (i : Fin s) : ∃ j, (i,j) ∈ A := by
    by_contra! H
    have hh0 (j : Fin s) : M i j = 0 := by
      have hh' := h.2.2.2.1 i j
      rw [if_neg (H j)] at hh'
      exact (mul_eq_zero.mp hh'.symm).resolve_left
        (mul_ne_zero (hu i (mem_univ i)) (hv j (mem_univ j)))
    have h0 := h.2.1 i
    simp [hh0] at h0
  choose j hj using hh
  exact ⟨fun i => (i,j i),hj,fun _ => rfl⟩

variable {e : Fin s → Fin s × Fin s}

theorem vuelve (hp : ∀ i, (e i).1 = i) (S : Finset (Fin s)) :
    (S.image e).image Prod.fst = S := by
  rw [image_image]
  have hi : Prod.fst ∘ e = id := funext hp
  rw [hi,image_id]

theorem suma {α : Type} [AddCommMonoid α] (he : ∀ i, e i ∈ A)
    (hp : ∀ i, (e i).1 = i) (g : Finset (Fin s × Fin s) → α)
    (hg : ∀ U, (U.image Prod.fst).image e ≠ U → g U = 0) :
    ∑ U ∈ A.powerset, g U = ∑ S : Finset (Fin s), g (S.image e) := by
  let f : Finset (Fin s) → Finset (Fin s × Fin s) := fun S => S.image e
  have hl : Function.LeftInverse (fun U => U.image Prod.fst) f := fun S => vuelve hp S
  have hi := hl.injective
  have hs : univ.image f ⊆ A.powerset := by
    intro U hU
    obtain ⟨S,_,rfl⟩ := mem_image.mp hU
    refine mem_powerset.mpr ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact he i
  have hz : ∀ U ∈ A.powerset, U ∉ univ.image f → g U = 0 := by
    intro U _ hn
    exact hg U fun hu => hn (mem_image.mpr ⟨U.image Prod.fst,mem_univ _,hu⟩)
  rw [← sum_subset hs hz,sum_image hi.injOn]

def levanta (e : Fin s → Fin s × Fin s) (a : Finset (Fin s) → ℝ)
    (U : Finset (Fin s × Fin s)) : ℂ :=
  if (U.image Prod.fst).image e = U then (a (U.image Prod.fst) : ℂ) else 0

theorem pagolev (he : ∀ i, e i ∈ A) (hp : ∀ i, (e i).1 = i) :
    Llegada.pago A (levanta e a) = cuenta a := by
  funext Y
  unfold Llegada.pago cuenta
  rw [suma he hp _ (by intro U h; simp [levanta,h]), Complex.re_sum]
  simp only [levanta,vuelve hp,if_true]
  have hY : Y.powerset = univ.filter (fun S => S ⊆ Y) := by ext; simp
  rw [hY,sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split <;> simp

theorem preciolev (he : ∀ i, e i ∈ A) (hp : ∀ i, (e i).1 = i) :
    Activa.precio A (levanta e a) = precio a := by
  have hv : Function.LeftInverse Prod.fst e := hp
  unfold Activa.precio precio
  rw [suma he hp _ (by intro U h; simp [levanta,h])]
  simp [levanta,vuelve hp,card_image_of_injective _ hv.injective]

theorem reduce {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
    (h : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (P : (Finset (Fin s) → ℝ) → ℝ → Prop)
    (hm : ∀ f x y, x ≤ y → P f y → P f x) :
    (∃ W, P (Llegada.pago A W) (Activa.precio A W)) ↔
    (∃ a, P (cuenta a) (precio a)) := by
  constructor
  · rintro ⟨W,hW⟩
    refine ⟨colapsa A W,?_⟩
    rw [pagos]
    exact hm _ _ _ (cota W) hW
  · rintro ⟨a,ha⟩
    obtain ⟨e,he,hp⟩ := punto h
    exact ⟨levanta e a, by rw [pagolev a he hp,preciolev a he hp]; exact ha⟩

end
end ReinasContraccion.Filas

