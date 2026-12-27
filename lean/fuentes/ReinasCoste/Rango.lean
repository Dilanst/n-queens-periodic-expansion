import ReinasCoste.GrafosMeta
import ReinasCoste.Dobles
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination

/-!
# La cota de rango (L2b)

𝔯 ≥ 2(q − p) + Σ_g μ(b_g). Cada grupo elige, en cada familia con vecina, un grupo vecino; familias distintas
dan vecinos distintos. Para cada orden de los sitios, las diferencias internas y, en cada grupo, los enlaces
con a lo sumo dos vecinos anteriores son independientes. La posición de un grupo entre él y sus b vecinos es
uniforme sobre los órdenes, y el promedio de min(2, t) es μ(b).
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Enlaces y grupos -/

/-- El determinante de los coeficientes de dos familias distintas no se anula. -/
theorem rg_det {F F' : Fam} (h : F ≠ F') : cf F 0 * cf F' 1 - cf F 1 * cf F' 0 ≠ 0 := by
  cases F <;> cases F' <;> norm_num [cf] at h ⊢

/-- Un enlace en `F` se traslada dentro de los grupos de sus extremos. -/
theorem rg_ecu_mismo {D : Diagrama} {F : Fam} {a a' b b' : Fin D.q} (ha : D.Mismo a a')
    (hb : D.Mismo b b') (h : ecu D F a b ∈ Submodule.span ℝ D.Ecu) :
    ecu D F a' b' ∈ Submodule.span ℝ D.Ecu := by
  have e : ecu D F a' b' = ecu D F a b +
      (cf F 0 • (dif D 0 a' a + dif D 0 b b') + cf F 1 • (dif D 1 a' a + dif D 1 b b')) := by
    rw [ecu_eq_dif, ecu_eq_dif, dif_trans D 0 a' a b', dif_trans D 0 a b b',
      dif_trans D 1 a' a b', dif_trans D 1 a b b']
    simp only [smul_add]
    abel
  rw [e]
  have ha' := mismo_symm ha
  exact Submodule.add_mem _ h (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ ha'.1 hb.1))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ ha'.2 hb.2)))

/-- Dos familias distintas entre los mismos sitios los ponen en el mismo grupo. -/
theorem rg_mismo_dos {D : Diagrama} {F F' : Fam} (hF : F ≠ F') {a b : Fin D.q}
    (h : ecu D F a b ∈ Submodule.span ℝ D.Ecu) (h' : ecu D F' a b ∈ Submodule.span ℝ D.Ecu) :
    D.Mismo a b := by
  have hd := rg_det hF
  have e0 : (cf F 0 * cf F' 1 - cf F 1 * cf F' 0) • dif D 0 a b =
      cf F' 1 • ecu D F a b - cf F 1 • ecu D F' a b := by
    rw [ecu_eq_dif, ecu_eq_dif]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  have e1 : (cf F 0 * cf F' 1 - cf F 1 * cf F' 0) • dif D 1 a b =
      cf F 0 • ecu D F' a b - cf F' 0 • ecu D F a b := by
    rw [ecu_eq_dif, ecu_eq_dif]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  refine ⟨(Submodule.smul_mem_iff _ hd).mp ?_, (Submodule.smul_mem_iff _ hd).mp ?_⟩
  · rw [e0]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ h')
  · rw [e1]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h') (Submodule.smul_mem _ _ h)

/-- Los coeficientes de a lo sumo dos familias distintas son independientes. -/
theorem rg_cf_dos (C : Finset Fam) (hC : C.card ≤ 2) (β : Fam → ℝ)
    (h0 : ∑ F ∈ C, β F * cf F 0 = 0) (h1 : ∑ F ∈ C, β F * cf F 1 = 0) : ∀ F ∈ C, β F = 0 := by
  intro F hF
  rcases Nat.lt_or_ge C.card 2 with hlt | hge
  · have hC1 : C = {F} := by
      rw [eq_singleton_iff_unique_mem]
      exact ⟨hF, fun G hG => card_le_one.mp (by omega) G hG F hF⟩
    subst hC1
    rw [sum_singleton] at h0 h1
    have hne : cf F 0 ≠ 0 ∨ cf F 1 ≠ 0 := by cases F <;> simp [cf]
    rcases hne with h | h
    · exact (mul_eq_zero.mp h0).resolve_right h
    · exact (mul_eq_zero.mp h1).resolve_right h
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (by omega : C.card = 2)
    rw [sum_pair hxy] at h0 h1
    have hd := rg_det hxy
    have ex : β x * (cf x 0 * cf y 1 - cf x 1 * cf y 0) = 0 := by
      linear_combination (cf y 1) * h0 - (cf y 0) * h1
    have ey : β y * (cf x 0 * cf y 1 - cf x 1 * cf y 0) = 0 := by
      linear_combination (cf x 0) * h1 - (cf x 1) * h0
    rw [mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact (mul_eq_zero.mp ex).resolve_right hd
    · exact (mul_eq_zero.mp ey).resolve_right hd

/-! ## Vecinas -/

/-- El grupo de `r` tiene vecina en la familia `F`: uno de sus sitios está unido en `F` a un sitio de otro
grupo. -/
def rg_Hay (D : Diagrama) (r : Fin D.q) (F : Fam) : Prop :=
  ∃ i i' : Fin D.q, D.Mismo r i ∧ ¬ D.Mismo r i' ∧ D.Unido F i i'

open Classical in
/-- Las familias con vecina del grupo de `r`. -/
noncomputable def rg_H (D : Diagrama) (r : Fin D.q) : Finset Fam := univ.filter (rg_Hay D r)

theorem rg_mem_H {D : Diagrama} {r : Fin D.q} {F : Fam} : F ∈ rg_H D r ↔ rg_Hay D r F := by
  classical
  simp [rg_H]

open Classical in
/-- La vecina de `r` en la familia `F`: el representante de un sitio de otro grupo unido en `F` al grupo
de `r`; el propio `r` si no la hay. -/
noncomputable def rg_vec (D : Diagrama) (r : Fin D.q) (F : Fam) : Fin D.q :=
  if h : rg_Hay D r F then rep D (Classical.choose (Classical.choose_spec h)) else r

theorem rg_vec_spec {D : Diagrama} {r : Fin D.q} {F : Fam} (h : rg_Hay D r F) :
    ∃ i i' : Fin D.q, D.Mismo r i ∧ ¬ D.Mismo r i' ∧ D.Unido F i i' ∧ rg_vec D r F = rep D i' := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨_, _, h1, h2, h3, by unfold rg_vec; rw [dif_pos h]⟩

theorem rg_vec_rep {D : Diagrama} {r : Fin D.q} {F : Fam} (h : rg_Hay D r F) :
    rep D (rg_vec D r F) = rg_vec D r F := by
  obtain ⟨i, i', -, -, -, e⟩ := rg_vec_spec h
  rw [e, rep_rep]

theorem rg_vec_no {D : Diagrama} {r : Fin D.q} {F : Fam} (h : rg_Hay D r F) :
    ¬ D.Mismo r (rg_vec D r F) := by
  obtain ⟨i, i', -, hn, -, e⟩ := rg_vec_spec h
  rw [e]
  intro hm
  exact hn (mismo_trans hm (mismo_symm (rep_mismo D i')))

theorem rg_vec_ne {D : Diagrama} {r : Fin D.q} {F : Fam} (h : rg_Hay D r F) : rg_vec D r F ≠ r := by
  intro e
  apply rg_vec_no h
  rw [e]
  exact mismo_refl D r

theorem rg_unido_mem {D : Diagrama} {F : Fam} {i i' : Fin D.q} (h : D.Unido F i i') :
    ecu D F i i' ∈ Submodule.span ℝ D.Ecu :=
  Submodule.subset_span ⟨F, i, i', h, rfl⟩

/-- El enlace de `r` con su vecina está en las identidades. -/
theorem rg_vec_ecu {D : Diagrama} {r : Fin D.q} {F : Fam} (h : rg_Hay D r F) :
    ecu D F r (rg_vec D r F) ∈ Submodule.span ℝ D.Ecu := by
  obtain ⟨i, i', hm, -, hu, e⟩ := rg_vec_spec h
  rw [e]
  exact rg_ecu_mismo (mismo_symm hm) (rep_mismo D i') (rg_unido_mem hu)

/-- Familias distintas dan vecinas distintas. -/
theorem rg_vec_iny {D : Diagrama} {r : Fin D.q} {F F' : Fam} (h : rg_Hay D r F) (h' : rg_Hay D r F')
    (e : rg_vec D r F = rg_vec D r F') : F = F' := by
  by_contra hne
  apply rg_vec_no h
  refine rg_mismo_dos hne (rg_vec_ecu h) ?_
  rw [e]
  exact rg_vec_ecu h'

theorem rg_b (D : Diagrama) (r : Fin D.q) : D.b (D.clase r) = (rg_H D r).card := by
  classical
  unfold b
  congr 1
  ext F
  simp only [mem_filter, mem_univ, true_and, mem_clase, rg_mem_H, rg_Hay]
  constructor
  · rintro ⟨i, hi, i', hi', hu⟩
    exact ⟨i, i', hi, hi', hu⟩
  · rintro ⟨i, i', hi, hi', hu⟩
    exact ⟨i, hi, i', hi', hu⟩

/-! ## Un orden -/

/-- Sitios que no son representantes. -/
noncomputable def rg_N (D : Diagrama) : Finset (Fin D.q) := univ.filter fun s => rep D s ≠ s

/-- Representantes. -/
noncomputable def rg_R (D : Diagrama) : Finset (Fin D.q) := univ.filter fun s => rep D s = s

/-- Las ecuaciones de un orden: diferencias internas y enlaces con la vecina. -/
noncomputable def rg_v (D : Diagrama) : (Fin D.q × Fin 2) ⊕ (Σ _ : Fin D.q, Fam) → D.Coord → ℝ :=
  Sum.elim (fun x => dif D x.2 x.1 (rep D x.1)) (fun y => ecu D y.2 y.1 (rg_vec D y.1 y.2))

/-- Los índices de las ecuaciones elegidas: `C r` son las familias de los enlaces del grupo de `r`. -/
noncomputable def rg_T (D : Diagrama) (C : Fin D.q → Finset Fam) :
    Finset ((Fin D.q × Fin 2) ⊕ (Σ _ : Fin D.q, Fam)) :=
  (rg_N D ×ˢ univ).disjSum ((rg_R D).sigma C)

/-- Independencia lineal de una familia indexada por un conjunto finito. -/
theorem rg_li_finset {ι M : Type*} [AddCommGroup M] [Module ℝ M] (T : Finset ι) (v : ι → M)
    (h : ∀ g : ι → ℝ, ∑ i ∈ T, g i • v i = 0 → ∀ i ∈ T, g i = 0) :
    LinearIndependent ℝ (fun x : T => v x) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  let g' : ι → ℝ := fun i => if hi : i ∈ T then g ⟨i, hi⟩ else 0
  have e : ∑ i ∈ T, g' i • v i = 0 := by
    rw [← hg, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [g']
  have := h g' e x x.2
  simpa [g'] using this

/-- Las ecuaciones elegidas son independientes: primero las diferencias internas, después los enlaces de
los grupos de atrás hacia adelante en el orden `σ`. -/
theorem rg_indep (D : Diagrama) (σ : Equiv.Perm (Fin D.q)) (C : Fin D.q → Finset Fam)
    (hC : ∀ r, C r ⊆ rg_H D r) (hCσ : ∀ r, ∀ F ∈ C r, σ (rg_vec D r F) < σ r)
    (hC2 : ∀ r, (C r).card ≤ 2) (g : (Fin D.q × Fin 2) ⊕ (Σ _ : Fin D.q, Fam) → ℝ)
    (hg : ∑ i ∈ rg_T D C, g i • rg_v D i = 0) : ∀ i ∈ rg_T D C, g i = 0 := by
  have hH : ∀ r, ∀ F ∈ C r, rg_Hay D r F := fun r F hF => rg_mem_H.mp (hC r hF)
  rw [rg_T, sum_disj_sum] at hg
  -- Los enlaces se anulan en las coordenadas de los sitios que no son representantes.
  have hz : ∀ y ∈ (rg_R D).sigma C, ∀ x : D.Coord, rep D x.1 ≠ x.1 →
      rg_v D (Sum.inr y) x = 0 := by
    intro y hy x hx
    rw [mem_sigma] at hy
    have h1 : x.1 ≠ y.1 := by
      intro e
      apply hx
      rw [e]
      exact (mem_filter.mp hy.1).2
    have h2 : x.1 ≠ rg_vec D y.1 y.2 := by
      intro e
      apply hx
      rw [e]
      exact rg_vec_rep (hH _ _ hy.2)
    simp [rg_v, ecu, h1, h2]
  -- Coeficientes de las diferencias internas.
  have hA0 : ∀ x ∈ rg_N D ×ˢ (univ : Finset (Fin 2)), g (Sum.inl x) = 0 := by
    intro x hx
    have hxr : rep D x.1 ≠ x.1 := by
      rw [mem_product] at hx
      exact (mem_filter.mp hx.1).2
    have h := congrFun hg x
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply] at h
    have hB0 : ∑ c ∈ (rg_R D).sigma C, (g (Sum.inr c) • rg_v D (Sum.inr c)) x = 0 :=
      sum_eq_zero (fun y hy => by rw [Pi.smul_apply, hz y hy x hxr, smul_zero])
    rw [hB0, add_zero] at h
    rw [sum_eq_single x] at h
    · have hne : x ≠ (rep D x.1, x.2) := fun e => hxr (congrArg Prod.fst e).symm
      simpa [rg_v, dif, hne] using h
    · intro x' _ hne
      have h1 : x ≠ x' := fun e => hne e.symm
      have h2 : x ≠ (rep D x'.1, x'.2) := by
        intro e
        apply hxr
        rw [e]
        exact rep_rep D x'.1
      simp [rg_v, dif, h1, h2]
    · intro h'
      exact absurd hx h'
  have hgB : ∑ y ∈ (rg_R D).sigma C, g (Sum.inr y) • rg_v D (Sum.inr y) = 0 := by
    have hA1 : ∑ x ∈ rg_N D ×ˢ (univ : Finset (Fin 2)), g (Sum.inl x) • rg_v D (Sum.inl x) = 0 :=
      sum_eq_zero (fun x hx => by rw [hA0 x hx, zero_smul])
    rw [hA1, zero_add] at hg
    exact hg
  -- Coeficientes de los enlaces, de atrás hacia adelante en el orden.
  have key : ∀ k : ℕ, ∀ r ∈ rg_R D, D.q ≤ (σ r : ℕ) + k → ∀ F ∈ C r, g (Sum.inr ⟨r, F⟩) = 0 := by
    intro k
    induction k with
    | zero =>
      intro r _ h
      have := (σ r).isLt
      omega
    | succ k ih =>
      intro r hr hk
      have ev : ∀ c : Fin 2, ∑ F ∈ C r, g (Sum.inr ⟨r, F⟩) * cf F c = 0 := by
        intro c
        have h := congrFun hgB (r, c)
        rw [Finset.sum_apply, sum_sigma, Pi.zero_apply] at h
        rw [sum_eq_single r] at h
        · rw [← h]
          refine sum_congr rfl (fun F hF => ?_)
          have hne : r ≠ rg_vec D r F := (rg_vec_ne (hH r F hF)).symm
          simp [rg_v, ecu, hne]
        · intro r' hr' hne
          refine sum_eq_zero (fun F hF => ?_)
          by_cases he : r = rg_vec D r' F
          · have hlt : (σ r : ℕ) < σ r' := by
              have := hCσ r' F hF
              rw [← he] at this
              exact this
            have h0 : g (Sum.inr ⟨r', F⟩) = 0 := ih r' hr' (by omega) F hF
            simp [h0]
          · have hne' : r ≠ r' := fun e => hne e.symm
            simp [rg_v, ecu, he, hne']
        · intro h'
          exact absurd hr h'
      intro F hF
      exact rg_cf_dos (C r) (hC2 r) (fun F => g (Sum.inr ⟨r, F⟩)) (ev 0) (ev 1) F hF
  intro i hi
  rcases i with x | y
  · exact hA0 x (inl_mem_disjSum.mp hi)
  · have hy := mem_sigma.mp (inr_mem_disjSum.mp hi)
    obtain ⟨r, F⟩ := y
    exact key D.q r hy.1 (by omega) F hy.2

theorem rg_N_card (D : Diagrama) : (rg_N D).card = D.q - D.p := by
  rw [p_eq]
  have h := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin D.q)))
    (fun i => rep D i = i)
  rw [card_univ, Fintype.card_fin] at h
  have e : rg_N D = univ.filter (fun i => ¬ rep D i = i) := by
    ext s
    simp [rg_N]
  rw [e]
  omega

/-- La cota de un orden: 𝔯 ≥ 2(q − p) + Σ |C r| sobre los representantes. -/
theorem rg_cota_orden (D : Diagrama) (σ : Equiv.Perm (Fin D.q)) (C : Fin D.q → Finset Fam)
    (hC : ∀ r, C r ⊆ rg_H D r) (hCσ : ∀ r, ∀ F ∈ C r, σ (rg_vec D r F) < σ r)
    (hC2 : ∀ r, (C r).card ≤ 2) :
    2 * (D.q - D.p) + ∑ r ∈ rg_R D, (C r).card ≤ D.rango := by
  have hli := rg_li_finset (rg_T D C) (rg_v D) (rg_indep D σ C hC hCσ hC2)
  have hsub : Submodule.span ℝ (Set.range (fun x : rg_T D C => rg_v D x)) ≤
      Submodule.span ℝ D.Ecu := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rcases i with ⟨a, c⟩ | y
    · have hm := rep_mismo D a
      fin_cases c
      · exact hm.1
      · exact hm.2
    · have hy := mem_sigma.mp (inr_mem_disjSum.mp hi)
      exact rg_vec_ecu (rg_mem_H.mp (hC _ hy.2))
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hsub
  rw [h1, Fintype.card_coe, rg_T, card_disjSum, card_product, card_univ, Fintype.card_fin,
    card_sigma, rg_N_card] at h2
  unfold rango
  omega

/-! ## Promedio sobre los órdenes -/

/-- Cuántos elementos de `S` van antes que `x` en el orden `σ`. -/
def rg_rk {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  (S.filter fun h => σ h < σ x).card

theorem rg_rk_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) {x y : Fin n} (hx : x ∈ S)
    (hy : y ∈ S) : rg_rk (σ * Equiv.swap x y) S x = rg_rk σ S y := by
  unfold rg_rk
  have hS : ∀ h, h ∈ S ↔ Equiv.swap x y h ∈ S := by
    intro h
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact ⟨fun _ => hy, fun _ => hx⟩
    · subst h2; exact ⟨fun _ => hx, fun _ => hy⟩
    · exact Iff.rfl
  apply card_equiv (Equiv.swap x y)
  intro h
  simp only [mem_filter, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [← hS]

/-- En cada orden, las posiciones de los elementos de `S` son 0, 1, …, |S| − 1. -/
theorem rg_suma_rk {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (f : ℕ → ℕ) :
    ∑ y ∈ S, f (rg_rk σ S y) = ∑ k ∈ range S.card, f k := by
  have hlt : ∀ y ∈ S, ∀ z ∈ S, σ y < σ z → rg_rk σ S y < rg_rk σ S z := by
    intro y hy z _ h
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨y, mem_filter.mpr ⟨hy, h⟩, fun h' => lt_irrefl _ (mem_filter.mp h').2⟩
    · intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans h⟩
  have hinj : ∀ y ∈ S, ∀ z ∈ S, rg_rk σ S y = rg_rk σ S z → y = z := by
    intro y hy z hz e
    by_contra hne
    have : σ y ≠ σ z := fun h => hne (σ.injective h)
    rcases lt_or_gt_of_ne this with h | h
    · exact absurd e (ne_of_lt (hlt y hy z hz h))
    · exact absurd e (ne_of_gt (hlt z hz y hy h))
  have hsub : S.image (rg_rk σ S) ⊆ range S.card := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
    rw [mem_range]
    apply card_lt_card
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨y, hy, fun h' => lt_irrefl _ (mem_filter.mp h').2⟩
  have heq : S.image (rg_rk σ S) = range S.card :=
    eq_of_subset_of_card_le hsub (by rw [card_range, card_image_of_injOn hinj])
  rw [← heq, sum_image hinj]

/-- La posición de `x` entre los elementos de `S` es uniforme sobre los órdenes. -/
theorem rg_prom {n : ℕ} (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S) (f : ℕ → ℕ) :
    S.card * ∑ σ : Equiv.Perm (Fin n), f (rg_rk σ S x) =
      n.factorial * ∑ k ∈ range S.card, f k := by
  have hA : ∀ y ∈ S, ∑ σ : Equiv.Perm (Fin n), f (rg_rk σ S x) =
      ∑ σ : Equiv.Perm (Fin n), f (rg_rk σ S y) := by
    intro y hy
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ (fun σ => ?_)
    show f (rg_rk σ S x) = f (rg_rk (σ * Equiv.swap x y) S y)
    rw [Equiv.swap_comm, rg_rk_swap σ S hy hx]
  calc S.card * ∑ σ : Equiv.Perm (Fin n), f (rg_rk σ S x)
      = ∑ y ∈ S, ∑ σ : Equiv.Perm (Fin n), f (rg_rk σ S x) := by rw [sum_const, smul_eq_mul]
    _ = ∑ y ∈ S, ∑ σ : Equiv.Perm (Fin n), f (rg_rk σ S y) := sum_congr rfl hA
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ y ∈ S, f (rg_rk σ S y) := sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ k ∈ range S.card, f k :=
        sum_congr rfl (fun σ _ => rg_suma_rk σ S f)
    _ = n.factorial * ∑ k ∈ range S.card, f k := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-! ## Las vecinas anteriores -/

/-- Las familias con vecina anterior al grupo de `r` en el orden `σ`. -/
noncomputable def rg_E (D : Diagrama) (σ : Equiv.Perm (Fin D.q)) (r : Fin D.q) : Finset Fam :=
  (rg_H D r).filter fun F => σ (rg_vec D r F) < σ r

/-- El sitio `r` y sus vecinas. -/
noncomputable def rg_S (D : Diagrama) (r : Fin D.q) : Finset (Fin D.q) :=
  insert r ((rg_H D r).image (rg_vec D r))

theorem rg_vec_injOn (D : Diagrama) (r : Fin D.q) :
    ∀ F ∈ rg_H D r, ∀ F' ∈ rg_H D r, rg_vec D r F = rg_vec D r F' → F = F' :=
  fun _ hF _ hF' e => rg_vec_iny (rg_mem_H.mp hF) (rg_mem_H.mp hF') e

theorem rg_S_card (D : Diagrama) (r : Fin D.q) : (rg_S D r).card = (rg_H D r).card + 1 := by
  unfold rg_S
  rw [card_insert_of_not_mem, card_image_of_injOn (rg_vec_injOn D r)]
  intro h
  obtain ⟨F, hF, e⟩ := mem_image.mp h
  exact rg_vec_ne (rg_mem_H.mp hF) e

theorem rg_E_rk (D : Diagrama) (σ : Equiv.Perm (Fin D.q)) (r : Fin D.q) :
    (rg_E D σ r).card = rg_rk σ (rg_S D r) r := by
  unfold rg_rk rg_E rg_S
  rw [filter_insert, if_neg (lt_irrefl _), filter_image, card_image_of_injOn]
  intro F hF F' hF' e
  exact rg_vec_iny (rg_mem_H.mp (mem_filter.mp hF).1) (rg_mem_H.mp (mem_filter.mp hF').1) e

/-- Sobre todos los órdenes, (b + 1) Σ_σ min(2, t) = q! Σ_{t ≤ b} min(2, t). -/
theorem rg_prom_r (D : Diagrama) (r : Fin D.q) :
    ((rg_H D r).card + 1) * ∑ σ : Equiv.Perm (Fin D.q), min 2 (rg_E D σ r).card =
      D.q.factorial * ∑ k ∈ range ((rg_H D r).card + 1), min 2 k := by
  have h := rg_prom (rg_S D r) (mem_insert_self r _) (min 2)
  rw [rg_S_card] at h
  rw [← h]
  congr 1
  refine sum_congr rfl (fun σ _ => ?_)
  rw [rg_E_rk]

/-- 20 Σ_{t ≤ b} min(2, t) = 20 (b + 1) μ(b). -/
theorem rg_mu (b : ℕ) (hb : b ≤ 4) :
    (20 : ℤ) * ((∑ k ∈ range (b + 1), min 2 k : ℕ) : ℤ) = ReinasPF.mu20 b * (b + 1) := by
  interval_cases b <;> simp [sum_range_succ, ReinasPF.mu20]

/-! ## Grupos y representantes -/

theorem rg_grupos (D : Diagrama) : D.grupos = (rg_R D).image D.clase := by
  unfold grupos
  ext g
  simp only [mem_image, mem_univ, true_and, rg_R, mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨rep D i, rep_rep D i, (clase_eq (rep_mismo D i)).symm⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

theorem rg_suma_grupos (D : Diagrama) (f : Finset (Fin D.q) → ℤ) :
    ∑ g ∈ D.grupos, f g = ∑ r ∈ rg_R D, f (D.clase r) := by
  rw [rg_grupos, sum_image]
  intro i hi i' hi' h
  rw [rg_R, mem_filter] at hi hi'
  rw [← hi.2, ← hi'.2]
  exact rep_eq_of_clase h

/-! ## La cota de rango -/

/-- L2b: la cota de rango, 𝔯 ≥ 2(q − p) + Σ μ(b_g), por veinte. -/
theorem rango : LeyRango := by
  intro D _ _
  have hex : ∀ (σ : Equiv.Perm (Fin D.q)) (r : Fin D.q),
      ∃ C ⊆ rg_E D σ r, C.card = min 2 (rg_E D σ r).card :=
    fun σ r => exists_subset_card_eq (min_le_right _ _)
  choose C hCsub hCcard using hex
  have hord : ∀ σ : Equiv.Perm (Fin D.q),
      2 * (D.q - D.p) + ∑ r ∈ rg_R D, min 2 (rg_E D σ r).card ≤ D.rango := by
    intro σ
    have h := rg_cota_orden D σ (C σ) (fun r => (hCsub σ r).trans (filter_subset _ _))
      (fun r F hF => (mem_filter.mp (hCsub σ r hF)).2)
      (fun r => (hCcard σ r).trans_le (min_le_left _ _))
    simp only [hCcard] at h
    exact h
  have hsum := sum_le_sum (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm (Fin D.q)))) => hord σ)
  rw [sum_add_distrib, sum_const, sum_const, sum_comm, card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum
  have hprom : ∀ r : Fin D.q,
      20 * ((∑ σ : Equiv.Perm (Fin D.q), min 2 (rg_E D σ r).card : ℕ) : ℤ) =
        (D.q.factorial : ℤ) * ReinasPF.mu20 (rg_H D r).card := by
    intro r
    have h1 := rg_prom_r D r
    have hb : (rg_H D r).card ≤ 4 := (card_le_univ _).trans (by decide)
    have h2 := rg_mu _ hb
    have h1' : (((rg_H D r).card : ℤ) + 1) *
        ((∑ σ : Equiv.Perm (Fin D.q), min 2 (rg_E D σ r).card : ℕ) : ℤ) =
          (D.q.factorial : ℤ) * ((∑ k ∈ range ((rg_H D r).card + 1), min 2 k : ℕ) : ℤ) := by
      exact_mod_cast h1
    have hpos : (((rg_H D r).card : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    linear_combination 20 * h1' + (D.q.factorial : ℤ) * h2
  have hS : (D.q.factorial : ℤ) * ∑ r ∈ rg_R D, ReinasPF.mu20 (rg_H D r).card =
      20 * ((∑ r ∈ rg_R D, ∑ σ : Equiv.Perm (Fin D.q), min 2 (rg_E D σ r).card : ℕ) : ℤ) := by
    rw [mul_sum, Nat.cast_sum, mul_sum]
    exact sum_congr rfl (fun r _ => (hprom r).symm)
  have hz : ((D.q.factorial * (2 * (D.q - D.p)) +
      ∑ r ∈ rg_R D, ∑ σ : Equiv.Perm (Fin D.q), min 2 (rg_E D σ r).card : ℕ) : ℤ) ≤
        ((D.q.factorial * D.rango : ℕ) : ℤ) := by
    exact_mod_cast hsum
  have hp := p_le D
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp] at hz
  rw [rg_suma_grupos D (fun g => ReinasPF.mu20 (D.b g))]
  simp only [rg_b]
  have hQ : (0 : ℤ) < D.q.factorial := by exact_mod_cast Nat.factorial_pos _
  have hfin : (D.q.factorial : ℤ) *
      (40 * ((D.q : ℤ) - D.p) + ∑ r ∈ rg_R D, ReinasPF.mu20 (rg_H D r).card) ≤
        (D.q.factorial : ℤ) * (20 * D.rango) := by
    rw [mul_add, hS]
    push_cast at hz ⊢
    linarith
  exact le_of_mul_le_mul_left hfin hQ

end ReinasCoste
