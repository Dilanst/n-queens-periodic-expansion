import ReinasDiscrepancia.BrechaMeta

namespace ReinasDiscrepancia
open Finset ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- Cada casilla permitida de un eje se cuenta una sola vez en el margen. -/
theorem margenReal {m n : ℕ} {L : Finset ℕ} (q : Peso) (x : ℕ) (M : Fin m → Finset ℕ)
    (hi : Function.Injective M) (hx : ∀ j, x ∈ M j)
    (ha : ∀ j, M j ⊆ L → M j ∈ atomos n L)
    (hs : ∀ S ∈ atomos n L, x ∈ S → ∃ j, M j = S) :
    (∑ j, if M j ⊆ L then q (M j) else 0) =
      ∑ S ∈ (atomos n L).filter (fun S => x ∈ S), q S := by
  have him : (univ.filter (fun j => M j ⊆ L)).image M =
      (atomos n L).filter (fun S => x ∈ S) := by
    ext S
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨ha j (mem_filter.mp hj).2,hx j⟩
    · intro h
      obtain ⟨hS,hxS⟩ := mem_filter.mp h
      obtain ⟨j,rfl⟩ := hs S hS hxS
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(memAtomo.mp hS).1⟩,rfl⟩
  rw [←him,sum_image hi.injOn,sum_filter]

theorem bistocasticaReal : LeyBistocasticaReal := by
  intro n t π z q R G h hp he
  have hc (S) (hS : S ∈ atomos n (vivas π t z)) (x : ℕ) (hx : x ∈ S) (hlt : x < 2*n) :
      ∃ i j, S = cuatro (R i) (G j) := by
    obtain ⟨u,hu⟩ := enum_ex hS
    rw [←hu] at hx ⊢
    rcases clasifica h u with h1 | ⟨k,hk,ek⟩
    · exact h1
    · rw [ek,mem_singleton] at hx
      omega
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold axialReal
    split
    next hs => exact (hp _ ((ReinasTrayecto.celda _ _).mpr hs)).le
    next => exact le_rfl
  · intro i
    have hv := ((dosFamilias h _).mpr (.inl ⟨i,rfl⟩)).1
    apply Eq.trans _ (he _ hv)
    apply margenReal q (R i).val (fun j => cuatro (R i) (G j))
    · exact fun _ _ e => h.2.1 (cuatroIgual e).2
    · exact fun _ => (filasOriginales _ _ _).mpr rfl
    · exact fun _ => (ReinasTrayecto.celda _ _).mpr
    · intro S hS hx
      obtain ⟨i',j,rfl⟩ := hc _ hS _ hx (by omega)
      rw [filasOriginales] at hx
      exact ⟨j,by rw [hx]⟩
  · intro j
    have hv := ((dosFamilias h _).mpr (.inr ⟨j,rfl⟩)).1
    apply Eq.trans _ (he _ hv)
    apply margenReal q (n+(G j).val) (fun i => cuatro (R i) (G j))
    · exact fun _ _ e => h.1 (cuatroIgual e).1
    · exact fun _ => (colOriginal _ _ _).mpr rfl
    · exact fun _ => (ReinasTrayecto.celda _ _).mpr
    · intro S hS hx
      obtain ⟨i,j',rfl⟩ := hc _ hS _ hx (by omega)
      rw [colOriginal] at hx
      exact ⟨i,by rw [hx]⟩

variable {m : ℕ} {p : Fin m → Fin m → ℝ} {κ : ℝ}

/-- La forma del producto por la traspuesta se calcula reordenando tres sumas. -/
theorem abreGramFilas (p : Fin m → Fin m → ℝ) (x : Fin m → ℝ) :
    (∑ j, (∑ i, p i j * x i)^2) =
      ∑ i, ∑ k, (∑ j, p i j * p k j) * (x i * x k) := by
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

/-- Restar la matriz constante no cambia la forma sobre los vectores centrados.
El resto es simétrico, no negativo y tiene todas las sumas iguales a 1 - κ. -/
theorem traspuestaSolape (hp : bistocastica p) (hs : solape p κ)
    (x : Fin m → ℝ) (hx : (∑ i, x i) = 0) :
    (∑ j, (∑ i, p i j * x i)^2) ≤ (1 - κ) * ∑ i, (x i)^2 := by
  let g := fun i k => ∑ j, p i j * p k j
  let r := fun i k => g i k - κ / (m : ℝ)
  have hr (i : Fin m) : (∑ k, r i k) = 1 - κ := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt).ne'
    have hg : (∑ k, g i k) = 1 := by
      unfold g
      rw [sum_comm]
      simp only [←mul_sum,hp.2.2,mul_one,hp.2.1]
    simp only [r,sum_sub_distrib,hg,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_div_cancel₀ _ hm]
  have hc (k : Fin m) : (∑ i, r i k) = 1 - κ := by
    have he (i) : r i k = r k i := by
      unfold r g
      simp only [mul_comm]
    simp only [he,hr]
  have he (i) : (∑ k, r i k * (x i * x k)) = ∑ k, g i k * (x i * x k) := by
    simp only [r,sub_mul,sum_sub_distrib,←mul_sum,hx,mul_zero,sub_zero]
  have hf : (∑ i, ∑ k, r i k * (x i)^2) = (1 - κ) * ∑ i, (x i)^2 := by
    simp only [←sum_mul,hr,←mul_sum]
  have hh : (∑ i, ∑ k, r i k * (x k)^2) = (1 - κ) * ∑ k, (x k)^2 := by
    rw [sum_comm]
    simp only [←sum_mul,hc,←mul_sum]
  have hl : (∑ i, ∑ k, 2 * (r i k * (x i * x k))) ≤
      ∑ i, ∑ k, (r i k * (x i)^2 + r i k * (x k)^2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    have hr0 : 0 ≤ r i k := sub_nonneg.mpr (hs i k)
    linarith only [mul_nonneg hr0 (sq_nonneg (x i - x k))]
  simp only [←mul_sum,he,sum_add_distrib,hf,hh] at hl
  rw [abreGramFilas]
  change (∑ i, ∑ k, g i k * (x i * x k)) ≤ _
  linarith only [hl]

/-- Aplicar la cota de la traspuesta a x = p z permite volver al orden de
ejes de la definición de la segunda singular. -/
theorem segundaSolape : LeySegundaSolape := by
  intro m p κ γ hp hs hγ z hz
  let x := fun i => ∑ j, p i j * z j
  let y := fun j => ∑ i, p i j * x i
  have hx : (∑ i, x i) = 0 := by
    unfold x
    rw [sum_comm]
    simp only [←sum_mul,hp.2.2,one_mul,hz]
  have hxy : (∑ j, y j * z j) = ∑ i, (x i)^2 := by
    simp only [y,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc
      (∑ j, p i j * x i * z j) = x i * (∑ j, p i j * z j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = (x i)^2 := (pow_two (x i)).symm
  let X := ∑ i, (x i)^2
  let Z := ∑ j, (z j)^2
  have hx0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hz0 : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hc := sum_mul_sq_le_sq_mul_sq univ y z
  rw [hxy] at hc
  have hv : X^2 ≤ ((1 - κ) * X) * Z :=
    hc.trans (mul_le_mul_of_nonneg_right (traspuestaSolape hp hs x hx) hz0)
  change X ≤ (1 - γ)^2 * Z
  rcases hx0.eq_or_lt with h0|h0
  · rw [←h0]
    exact mul_nonneg (sq_nonneg _) hz0
  · apply le_trans _ (mul_le_mul_of_nonneg_right hγ hz0)
    apply le_of_mul_le_mul_left _ h0
    linarith only [hv]

theorem solapeDifusion : LeySolapeDifusion := by
  intro m p C hp h i k
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt).ne'
  have hle : (∑ j, (C / (m : ℝ) * p i j + C / (m : ℝ) * p k j - (C / (m : ℝ))^2)) ≤
      ∑ j, p i j * p k j := by
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (h i j)) (sub_nonneg.mpr (h k j))]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,hp.2.1,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hle
  apply le_trans _ hle
  exact le_of_eq (by field_simp; ring)

theorem perfilSolape : LeyPerfilSolape := by
  intro n t π z q C c γ κ hp he hd hv hb hs hγ
  refine ⟨hp,he,hd,hv,hb,?_⟩
  intro R G h
  exact segundaSolape (bistocasticaReal h hp he) (hs R G h) hγ

theorem solapeComunes : LeySolapeComunes := by
  intro n t π z q R G a η h ha hd hu i k
  let L := vivas π t z
  let T := univ.filter (fun j => G j ∈ comunes L (R i) (R k))
  let p := axialReal L q R G
  have hm : 0 < ((n-t : ℕ) : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hA := div_nonneg ha hm.le
  have h0 (r j) : 0 ≤ p r j := by
    unfold p axialReal
    split
    next hs => exact hA.trans (hd _ _ hs)
    next => exact le_rfl
  have him : T.image G = comunes L (R i) (R k) := by
    ext u
    constructor
    · intro h'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
      exact (mem_filter.mp hj).2
    · intro h'
      have hL : n+u.val ∈ L := (mem_filter.mp h').2.1 ((colOriginal _ _ _).mpr rfl)
      rcases (dosFamilias h _).mp ⟨hL,by omega⟩ with ⟨r,hr⟩|⟨j,hj⟩
      · omega
      · have he : G j = u := Fin.ext (Nat.add_left_cancel hj)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact h'⟩,he⟩
  have hv (r : Fin (n-t)) := ((dosFamilias h _).mpr (.inl ⟨r,rfl⟩)).1
  have hcard : η * ((n-t : ℕ) : ℝ) ≤ (T.card : ℝ) := by
    rw [←card_image_of_injective T h.2.1,him]
    exact hu _ _ (hv i) (hv k)
  calc
    η * a^2 / ((n-t : ℕ) : ℝ) =
        (η * ((n-t : ℕ) : ℝ)) * (a / ((n-t : ℕ) : ℝ))^2 := by field_simp; ring
    _ ≤ (T.card : ℝ) * (a / ((n-t : ℕ) : ℝ))^2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = ∑ _j ∈ T, (a / ((n-t : ℕ) : ℝ))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ T, p i j * p k j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hi,hk⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
      rw [pow_two]
      apply mul_le_mul _ _ hA (h0 _ _)
      · unfold p axialReal
        rw [if_pos hi]
        exact hd _ _ hi
      · unfold p axialReal
        rw [if_pos hk]
        exact hd _ _ hk
    _ ≤ ∑ j, p i j * p k j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun j _ _ => mul_nonneg (h0 _ j) (h0 _ j))

end
end ReinasDiscrepancia
