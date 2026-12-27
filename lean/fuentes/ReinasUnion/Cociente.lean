import ReinasUnion.Norma
import ReinasUnion.Gas

/-! Eliminación de una pieza en el álgebra de las casillas.
La comparación del cociente se hace después de multiplicar por un
numerador arbitrario, para no necesitar una cota del inverso global. -/
namespace ReinasUnion.Cociente
open Finset ReinasUnion.Gas ReinasUnion.Norma
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 2400

variable {s : ℕ} {κ ι : Type} {A : Finset κ} {r : κ → Fin s} {d : ℕ}
  {D : ι → ι → Prop} {W : ι → Finset κ → ℝ} {L : Finset ι} {b : ι → ℝ}

/-- Un paso del cociente inverso. La ecuación se verifica sólo en el cubo. -/
theorem division {f g u : Finset κ → ℝ} {t : ℝ}
    (he : ∀ Y ⊆ A, g Y = f Y * (1+u Y))
    (hu : precio A r d u ≤ t) (ht : t ≤ 1/2) :
    precio A r d f ≤ Real.exp (2*t) * precio A r d g := by
  have e (Y) (hy : Y ⊆ A) : f Y = g Y + (-1)*(f Y*u Y) := by rw [he Y hy]; ring
  have h := (coincide A r d _ _ e).trans_le (triangular A r d g (fun Y => f Y*u Y) (-1))
  rw [abs_neg,abs_one,one_mul] at h
  have hm := (producto A r d f u).trans (mul_le_mul_of_nonneg_left hu (pago _ _ _ _))
  have hb : 0 ≤ t := (pago _ _ _ _).trans hu
  have h₁ : (1-t)*precio A r d f ≤ precio A r d g := by linarith only [hm,h]
  have h₂ : 1 ≤ (2*t+1)*(1-t) := by nlinarith only [mul_le_mul_of_nonneg_left ht hb]
  calc
    _ ≤ (2*t+1)*(1-t)*precio A r d f := le_mul_of_one_le_left (pago _ _ _ _) h₂
    _ ≤ (2*t+1)*precio A r d g := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (pago _ _ _ _)

def Reserva (A : Finset κ) (r : κ → Fin s) (d : ℕ) (D : ι → ι → Prop)
    (W : ι → Finset κ → ℝ) (L : Finset ι) (b : ι → ℝ) : Prop :=
  ∀ i ∈ L, 0 ≤ b i ∧ b i ≤ 1/2 ∧
    Real.exp (∑ j ∈ L with D i j, 2*b j) * precio A r d (W i) ≤ b i

def Buena (A : Finset κ) (r : κ → Fin s) (d : ℕ) (D : ι → ι → Prop)
    (W : ι → Finset κ → ℝ) (b : ι → ℝ) (S : Finset ι) : Prop :=
  (∀ Y ⊆ A, 0 < Z D W S Y) ∧
  precio A r d (fun Y => Real.log (Z D W S Y)) ≤ ∑ i ∈ S, 2*b i ∧
  ∀ T ⊆ S, ∀ F : Finset κ → ℝ,
    precio A r d (fun Y => F Y / Z D W S Y) ≤
    Real.exp (∑ i ∈ S \ T, 2*b i) * precio A r d (fun Y => F Y / Z D W T Y)

theorem inserta (hd : Symmetric D) (h : Reserva A r d D W L b)
    {S : Finset ι} (hs : S ⊆ L) {i : ι} (hi : i ∈ L) (hn : i ∉ S)
    (hc : Buena A r d D W b S)
    (hT : ∀ T ⊆ S, ∀ Y ⊆ A, 0 < Z D W T Y) :
    ∃ u : Finset κ → ℝ, precio A r d u ≤ b i ∧
      ∀ Y ⊆ A, Z D W (insert i S) Y = Z D W S Y * (1+u Y) := by
  let T := S.filter fun j => ¬ D i j
  let F := fun Y => W i Y * Z D W T Y
  have ht : T ⊆ S := filter_subset _ _
  have hz (Y) (hy : Y ⊆ A) : 0 < Z D W S Y := hc.1 Y hy
  refine ⟨fun Y => F Y / Z D W S Y,?_,?_⟩
  · have he := hc.2.2 T ht F
    have ha : S \ T ⊆ L.filter (D i) := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact mem_filter.mpr ⟨hs hj,Classical.byContradiction fun hne => hj' (mem_filter.mpr ⟨hj,hne⟩)⟩
    have hm := sum_le_sum_of_subset_of_nonneg (f:=fun j => 2*b j) ha
      (fun j hj _ => mul_nonneg (by norm_num) (h j (mem_filter.mp hj).1).1)
    have heq : precio A r d (fun Y => F Y / Z D W T Y) = precio A r d (W i) := by
      apply coincide
      intro Y hy
      unfold F
      exact mul_div_cancel_right₀ _ (hT T ht Y hy).ne'
    rw [heq] at he
    exact he.trans ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hm) (pago _ _ _ _)).trans
      (h i hi).2.2)
  intro Y hy
  rw [paso W hd hn Y]
  change Z D W S Y + F Y = _
  have hnz := (hz Y hy).ne'
  field_simp

theorem suprime (hd : Symmetric D) (h : Reserva A r d D W L b)
    (S : Finset ι) (hs : S ⊆ L) : Buena A r d D W b S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have baja (i) (hi : i ∈ S) : Buena A r d D W b (S.erase i) :=
      ih _ (erase_ssubset hi) ((erase_subset _ _).trans hs)
    have paso' (i) (hi : i ∈ S) :
        ∃ u : Finset κ → ℝ, precio A r d u ≤ b i ∧
          ∀ Y ⊆ A, Z D W S Y = Z D W (S.erase i) Y * (1+u Y) := by
      have hz := inserta hd h ((erase_subset i S).trans hs) (hs hi) (not_mem_erase i S) (baja i hi)
        (fun T ht => (ih T (Finset.ssubset_of_subset_of_ssubset ht (erase_ssubset hi))
          (ht.trans ((erase_subset i S).trans hs))).1)
      rw [insert_erase hi] at hz
      exact hz
    have principales : (∀ Y ⊆ A, 0 < Z D W S Y) ∧
        precio A r d (fun Y => Real.log (Z D W S Y)) ≤ ∑ i ∈ S, 2*b i := by
      rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
      · subst S
        simp [vacio,precio,ReinasInserta.diferenciaActiva]
      obtain ⟨u,hu,he⟩ := paso' i hi
      have hr := hu.trans (h i (hs hi)).2.1
      have hp := (baja i hi).1
      have hf (Y) (hy : Y ⊆ A) :
          Z D W S Y = Real.exp (Real.log (Z D W (S.erase i) Y))*(1+u Y) := by
        rw [Real.exp_log (hp Y hy),he Y hy]
      obtain ⟨hp',_,hc⟩ := factoriza (Z D W S) (fun Y => Real.log (Z D W (S.erase i) Y)) hf hr
      refine ⟨hp',hc.trans ?_⟩
      exact (add_le_add (baja i hi).2.1 (mul_le_mul_of_nonneg_left hu (by norm_num))).trans_eq
        (sum_erase_add _ _ hi)
    refine ⟨principales.1,principales.2,?_⟩
    intro T ht F
    by_cases eq : S ⊆ T
    · have ht' := Subset.antisymm eq ht
      subst T
      simp
    obtain ⟨i,hi,hi'⟩ := not_subset.mp eq
    have hsub : T ⊆ S.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => hi' (e ▸ hj),ht hj⟩
    obtain ⟨u,hu,he⟩ := paso' i hi
    have heq (Y) (hy : Y ⊆ A) :
        F Y / Z D W (S.erase i) Y = F Y / Z D W S Y * (1 + u Y) := by
      have h₀ := (baja i hi).1 Y hy
      have h₁ : 0 < 1+u Y := by
        simpa using positiva (hu.trans (h i (hs hi)).2.1) (t:=1) ⟨zero_le_one,le_rfl⟩ hy
      rw [he Y hy]
      field_simp
      ring
    have ht₀ := division (f:=fun Y => F Y/Z D W S Y) (g:=fun Y => F Y/Z D W (S.erase i) Y)
      heq hu (h i (hs hi)).2.1
    have ha : S \ T = insert i (S.erase i \ T) := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      by_cases hh : j = i
      · subst j; simp [hi,hi']
      simp [hh]
    have hb' : i ∉ S.erase i \ T := fun h0 => (mem_erase.mp (mem_sdiff.mp h0).1).1 rfl
    refine ht₀.trans ((mul_le_mul_of_nonneg_left ((baja i hi).2.2 T hsub F) (Real.exp_pos _).le).trans_eq ?_)
    rw [ha,sum_insert hb',Real.exp_add,mul_assoc]

end
end ReinasUnion.Cociente
