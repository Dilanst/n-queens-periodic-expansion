import ReinasNexos.Cola

namespace ReinasNexos.Radio
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800


open Factores Cola
open Vecinos (Sitio incompatible vecinos)
variable {s : ℕ} {ζ α b : ℝ} {A U : Finset (Sitio s)}
  {D : Sitio s → Sitio s → Prop} {v f : Finset (Sitio s) → ℝ}
  {Γ : Finset (Finset (Sitio s))}

def cortas (A : Finset (Sitio s)) (ζ : ℝ) :=
  (lista A).filter (fun T => (T.card:ℝ) < ζ*s)

theorem dentro (A : Finset (Sitio s)) (ζ : ℝ) : cortas A ζ ⊆ lista A :=
  filter_subset _ _

theorem conserva (hf : ∀ S ⊆ A, valor D v (lista A) S = f S)
    (hu : U ⊆ A) (hn : (U.card:ℝ) < ζ*s) :
    valor D v (cortas A ζ) U = f U := by
  have hh : lista U ⊆ lista A := by
    intro V hv
    obtain ⟨h,h'⟩ := pertenece.mp hv
    exact pertenece.mpr ⟨h,h'.trans hu⟩
  have hx : lista U ⊆ cortas A ζ := by
    intro V hv
    exact mem_filter.mpr ⟨hh hv,lt_of_le_of_lt
      (Nat.cast_le.mpr (card_le_card (pertenece.mp hv).2)) hn⟩
  exact (restringe D v hx (fun _ h => (pertenece.mp (dentro A ζ h)).1)).trans
    ((restringe D v hh (fun _ h => (pertenece.mp h).1)).symm.trans (hf U hu))

/-- Se paga la carga de todos los grupos que tocan U, contando al propio U. -/
theorem cerca (hs : 0 < (s:ℝ)) (ha : α ≤ 1) (hb : 0 ≤ b) (hl : 8*b ≤ 1)
    (hd : ∀ i ∈ A, ((A.filter (D i)).card:ℝ) ≤ 2*α*s)
    (hΓ : Γ ⊆ lista A) (hp : ∀ j ∈ A, (∑ T ∈ Γ with j ∈ T, cargo v T) ≤ b/s)
    (hu : U ⊆ A) :
    2*(∑ T ∈ Γ with choque (incompatible D) U T, cargo v T) ≤ (U.card:ℝ) := by
  have ht := Vecinos.precio ha hd hu (by positivity : 0 ≤ b/s)
    (fun T _ => noNeg v T) hp
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => noNeg _ _)
    intro V hV
    obtain ⟨hv,i,hi,j,hj,hc⟩ := mem_filter.mp hV
    exact mem_filter.mpr ⟨hv,j,mem_filter.mpr ⟨(pertenece.mp (hΓ hv)).2 hj,i,hi,hc⟩,hj⟩
  calc
    _ = 8*b*U.card := by field_simp <;> ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hl

theorem presupuesto (hs : 0 < (s:ℝ)) (ha : α ≤ 1) (hb : 0 ≤ b) (hl : 8*b ≤ 1)
    (hd : ∀ i ∈ A, ((A.filter (D i)).card:ℝ) ≤ 2*α*s)
    (hΓ : Γ ⊆ lista A) (hp : ∀ j ∈ A, (∑ T ∈ Γ with j ∈ T, cargo v T) ≤ b/s) :
    Gas.Precio A (choque (incompatible D)) (mon v) (cargo v) Γ := by
  refine ⟨fun T _ => noNeg v T,?_,?_⟩
  · intro T hT
    obtain ⟨⟨j,hj⟩,hsub⟩ := pertenece.mp (hΓ hT)
    refine (single_le_sum (f:=cargo v) (fun i _ => noNeg v i)
      (mem_filter.mpr ⟨hT,hj⟩ : T ∈ Γ.filter fun L => j ∈ L)).trans ((hp j (hsub hj)).trans ?_)
    have hn : 0 < s := by exact_mod_cast hs
    have hh : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from hn)
    rw [div_le_iff₀ hs]
    linarith
  intro U hU
  have he := Real.exp_le_exp.mpr (cerca hs ha hb hl hd hΓ hp (pertenece.mp (hΓ hU)).2)
  refine (mul_le_mul (normaSitios_monomio A U (v U)) he (Real.exp_pos _).le
    (by positivity)).trans ?_
  unfold cargo
  rw [mul_pow,← Real.exp_nat_mul,mul_one]
  exact le_of_eq (by ring)

theorem total (hs : 0 < (s:ℝ)) (hb : 0 ≤ b)
    (hΓ : Γ ⊆ lista A) (hp : ∀ j ∈ A, (∑ T ∈ Γ with j ∈ T, cargo v T) ≤ b/s) :
    (∑ T ∈ Γ, cargo v T) ≤ b*s := by
  calc
    _ ≤ ∑ T ∈ Γ, ∑ j ∈ A, if j ∈ T then cargo v T else 0 := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨⟨j,hj⟩,ht⟩ := pertenece.mp (hΓ hT)
      simpa only [if_pos hj] using single_le_sum
        (f:=fun i => if i ∈ T then cargo v T else 0)
        (fun i _ => by dsimp only; split <;> simp [noNeg]) (ht hj)
    _ ≤ ∑ _j ∈ A, b/s := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => by rw [← sum_filter]; exact hp j hj
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : A.card ≤ s^2 := by simpa [Sitio,sq] using card_le_univ A
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (A.card:ℝ) ≤ ↑(s^2))
        (by positivity : 0 ≤ b/s)).trans ?_
      push_cast
      apply le_of_eq
      field_simp <;> ring

theorem prefijo (hs : 0 < (s:ℝ)) (ha : α ≤ 1) (hb : 0 ≤ b) (hl : 8*b ≤ 1)
    (hn : 8 ≤ ζ*s) (hz : 16*b ≤ ζ)
    (hd : ∀ i ∈ A, ((A.filter (D i)).card:ℝ) ≤ 2*α*s) (hy : Symmetric D)
    (hf : ∀ S ⊆ A, valor (incompatible D) v (lista A) S = f S)
    (hp : ∀ j ∈ A, (∑ T ∈ cortas A ζ with j ∈ T, cargo v T) ≤ b/s) :
    (∀ S ⊆ A, 0 < Larga.prefijo ζ s f S) ∧
    normaSitios A (fun S => Real.log (Larga.prefijo ζ s f S)) ≤ ζ*s/4 := by
  have hc := (total hs hb (dentro A ζ) hp).trans (show b*s ≤ ζ*s/16 by
    linarith [mul_le_mul_of_nonneg_right hz hs.le])
  obtain ⟨h₁,h₂⟩ := Gas.completo (Factores.simetria (Vecinos.simetria hy))
    (presupuesto hs ha hb hl hd (dentro A ζ) hp)
  exact transfiere hn hc (fun S hu => conserva hf hu) h₁ (h₂.trans (by linarith))

end
end ReinasNexos.Radio
