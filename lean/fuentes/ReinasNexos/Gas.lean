import ReinasEmpareja

namespace ReinasNexos.Gas
open Finset ReinasInserta ReinasRecorte ReinasEmpareja
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

variable {κ ι : Type} {F : Finset κ} {D : ι → ι → Prop}
  {w : ι → Finset κ → ℝ} {A B Γ : Finset ι} {i : ι} {u : ι → ℝ}

/-- Partición sobre conjuntos compatibles. La actividad puede variar con toda
la cara, no necesariamente con el soporte del polímero. -/
def Z (D : ι → ι → Prop) (w : ι → Finset κ → ℝ) (A : Finset ι) (S : Finset κ) :=
  ∑ T ∈ A.powerset, legal D T * ∏ j ∈ T, w j S

theorem vacio (D : ι → ι → Prop) (w : ι → Finset κ → ℝ) (S : Finset κ) :
    Z D w ∅ S = 1 := by simp [Z,Oblicuas.vacio]

theorem borrar (hs : Symmetric D) (hi : i ∉ A) (S : Finset κ) :
    Z D w (insert i A) S = Z D w A S + w i S * Z D w (libre D i A) S := by
  unfold Z
  rw [sum_powerset_insert hi,mul_sum]
  congr 1
  let R := libre D i A
  have hR : R ⊆ A := filter_subset _ _
  rw [← sum_subset (show R.powerset ⊆ A.powerset from
    fun _ ht => mem_powerset.mpr ((mem_powerset.mp ht).trans hR))
    (f := fun T => legal D (insert i T) * ∏ j ∈ insert i T, w j S) (by
      intro T hT hno
      have hn := mt mem_powerset.mpr hno
      obtain ⟨j,hj,hj'⟩ := not_subset.mp hn
      have ha := mem_powerset.mp hT hj
      have hd : D i j := by
        by_contra ne
        exact hj' (mem_filter.mpr ⟨ha,ne⟩)
      have he : i ≠ j := fun e => hi (e.symm ▸ ha)
      dsimp only
      rw [Oblicuas.veto hj he hd,zero_mul])]
  refine sum_congr rfl fun T ht => ?_
  have h := mem_powerset.mp ht
  rw [Oblicuas.misma hs (fun j hj => (mem_filter.mp (h hj)).2),
    prod_insert (fun hx => hi (hR (h hx)))]
  ring

def L (D : ι → ι → Prop) (w : ι → Finset κ → ℝ) (A : Finset ι) (S : Finset κ) :=
  Real.log (Z D w A S)

theorem signo (A : Finset κ) (f : Finset κ → ℝ) :
    normaSitios A (fun S => -f S) = normaSitios A f := by
  simpa using normaSitios_escala A f (-1)

def Bien (F : Finset κ) (D : ι → ι → Prop) (w : ι → Finset κ → ℝ)
    (u : ι → ℝ) (A : Finset ι) :=
  (∀ S ⊆ F, 0 < Z D w A S) ∧
  ∀ B ⊆ A, normaSitios F (fun S => L D w B S - L D w A S) ≤ 2 * ∑ j ∈ A \ B, u j

/-- Condición de borrado local en la norma de activación de radio dos. -/
structure Precio (F : Finset κ) (D : ι → ι → Prop) (w : ι → Finset κ → ℝ)
    (u : ι → ℝ) (Γ : Finset ι) : Prop where
  pos : ∀ i ∈ Γ, 0 ≤ u i
  chico : ∀ i ∈ Γ, u i ≤ 1/2
  pesa : ∀ i ∈ Γ, normaSitios F (w i) * Real.exp (2 * ∑ j ∈ Γ with D i j, u j) ≤ u i

theorem paso (hs : Symmetric D) (h : Precio F D w u Γ)
    (hi : i ∈ Γ) (ha : A ⊆ Γ) (hne : i ∉ A)
    (hA : Bien F D w u A) (hR : Bien F D w u (libre D i A)) :
    (∀ S ⊆ F, 0 < Z D w (insert i A) S) ∧
    normaSitios F (fun S => L D w A S - L D w (insert i A) S) ≤ 2*u i := by
  let R := libre D i A
  have hsub : A \ R ⊆ Γ.filter (D i) := by
    intro j hj
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨ha hx,by by_contra he;exact hy (mem_filter.mpr ⟨hx,he⟩)⟩
  let g := fun S => L D w R S - L D w A S
  have hg : normaSitios F g ≤ 2 * ∑ j ∈ Γ with D i j, u j :=
    (hA.2 R (filter_subset _ _)).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => h.pos j (mem_filter.mp hj).1)
      (by norm_num))
  let p := fun S => w i S * Real.exp (g S)
  have hp : normaSitios F p ≤ u i :=
    (normaSitios_producto F (w i) _).trans ((mul_le_mul_of_nonneg_left
      (normaSitios_exp hg) (normaSitios_nn F (w i))).trans (h.pesa i hi))
  have h₁ (S) (hh : S ⊆ F) : 0 < 1 + p S := by
    have hx := abs_le.mp ((evaluaSitios p hh).trans (hp.trans (h.chico i hi)))
    linarith
  have he (S) (hh : S ⊆ F) :
      Z D w (insert i A) S = Z D w A S * (1+p S) := by
    rw [borrar hs hne]
    dsimp only [p,g,L]
    rw [Real.exp_sub,Real.exp_log (hR.1 S hh),Real.exp_log (hA.1 S hh)]
    have hz := (hA.1 S hh).ne'
    field_simp
  refine ⟨fun S hh => (he S hh).symm ▸ mul_pos (hA.1 S hh) (h₁ S hh),?_⟩
  refine (normaSitios_congr (g:=fun S => -Real.log (1+p S)) ?_).trans_le ?_
  · intro S hS
    unfold L
    rw [he S hS,Real.log_mul (hA.1 S hS).ne' (h₁ S hS).ne']
    ring
  rw [signo]
  exact normaSitios_log hp (h.chico i hi)

/-- Inducción simultánea en todos los subcatálogos. Sólo se paga
el vecindario retirado, incluso al comparar con el catálogo vacío. -/
theorem todos (hs : Symmetric D) (h : Precio F D w u Γ) (ha : A ⊆ Γ) :
    Bien F D w u A := by
  induction' A using Finset.strongInductionOn with A ih
  have step (j) (hj : j ∈ A) :
      (∀ S ⊆ F, 0 < Z D w A S) ∧
      normaSitios F (fun S => L D w (A.erase j) S - L D w A S) ≤ 2*u j := by
    have he := erase_ssubset hj
    have hf : libre D j (A.erase j) ⊆ A.erase j := filter_subset _ _
    have hr : libre D j (A.erase j) ⊂ A :=
      ⟨hf.trans he.1, fun hn => he.2 (hn.trans hf)⟩
    have hw := paso hs h (ha hj) (he.1.trans ha) (not_mem_erase j A)
      (ih _ he (he.1.trans ha)) (ih _ hr (hr.1.trans ha))
    rwa [insert_erase hj] at hw
  constructor
  · rcases A.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp [vacio]
    exact (step j hj).1
  intro B hb
  by_cases ht : A ⊆ B
  · have heq := Subset.antisymm hb ht
    subst B
    simp [normaSitios,diferenciaActiva]
  obtain ⟨j,hj,hjb⟩ := not_subset.mp ht
  have he := erase_ssubset hj
  have hb' : B ⊆ A.erase j := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => hjb (e ▸ hx),hb hx⟩
  have heq : A \ B = insert j ((A.erase j) \ B) := by
    ext k
    by_cases hx : k = j
    · subst k; simp [hj,hjb]
    simp [hx]
  refine (normaSitios_congr (g:=fun S =>
    (L D w B S - L D w (A.erase j) S) + (L D w (A.erase j) S - L D w A S)) ?_).trans_le ?_
  · intro S _; ring
  refine (normaSitios_suma F _ _).trans ((add_le_add
    ((ih _ he (he.1.trans ha)).2 B hb') (step j hj).2).trans ?_)
  have hn : j ∉ A.erase j \ B := by simp
  rw [heq,sum_insert hn]
  exact le_of_eq (by ring)

theorem completo (hs : Symmetric D) (h : Precio F D w u Γ) :
    (∀ S ⊆ F, 0 < Z D w Γ S) ∧ normaSitios F (L D w Γ) ≤ 2 * ∑ j ∈ Γ, u j := by
  have hh := todos hs h (Subset.refl Γ)
  have he := hh.2 ∅ (empty_subset Γ)
  refine ⟨hh.1,?_⟩
  rw [← signo F (L D w Γ)]
  simpa only [L,vacio,Real.log_one,zero_sub,sdiff_empty] using he

end
end ReinasNexos.Gas
