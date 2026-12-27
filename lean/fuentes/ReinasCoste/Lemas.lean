import ReinasCoste.CosteMeta
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Lemas generales del modelo de diagramas
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Puertos -/

theorem sitio_mem (D : Diagrama) (i : ℕ) (F : Fam) :
    Puerto.sitio i F ∈ D.Puertos ↔ i < D.q ∧ F ∈ D.dirs i := by
  simp only [Puertos, puertosSitio, puertosNudo, puertosMarca, mem_union, mem_biUnion, mem_range,
    mem_image]
  constructor
  · rintro ((⟨i', hi', F', hF', h⟩ | ⟨κ, _, t, _, h⟩) | h)
    · cases h; exact ⟨hi', hF'⟩
    · cases h
    · split_ifs at h <;> simp_all
  · rintro ⟨hi, hF⟩
    exact Or.inl (Or.inl ⟨i, hi, F, hF, rfl⟩)

theorem nudo_mem (D : Diagrama) (κ t : ℕ) :
    Puerto.nudo κ t ∈ D.Puertos ↔ κ < D.m ∧ t < D.puertos κ := by
  simp only [Puertos, puertosSitio, puertosNudo, puertosMarca, mem_union, mem_biUnion, mem_range,
    mem_image]
  constructor
  · rintro ((⟨i', _, F', _, h⟩ | ⟨κ', hκ', t', ht', h⟩) | h)
    · cases h
    · cases h; exact ⟨hκ', ht'⟩
    · split_ifs at h <;> simp_all
  · rintro ⟨hκ, ht⟩
    exact Or.inl (Or.inr ⟨κ, hκ, t, ht, rfl⟩)

theorem marca_mem (D : Diagrama) : Puerto.marca ∈ D.Puertos ↔ D.marca.isSome = true := by
  simp only [Puertos, puertosSitio, puertosNudo, puertosMarca, mem_union, mem_biUnion, mem_range,
    mem_image]
  constructor
  · rintro ((⟨i', _, F', _, h⟩ | ⟨κ', _, t', _, h⟩) | h)
    · cases h
    · cases h
    · split_ifs at h with hs
      · exact hs
      · simp at h
  · intro h
    exact Or.inr (by simp [h])

theorem orden_inj {p p' : Puerto} (h : p.orden = p'.orden) : p = p' := by
  cases p <;> cases p' <;> simp only [Puerto.orden] at h
  case sitio.sitio i F i' F' =>
    have hc : F.codigo < 4 := by cases F <;> simp [Fam.codigo]
    have hc' : F'.codigo < 4 := by cases F' <;> simp [Fam.codigo]
    have hi : i = i' := by omega
    have hF : F.codigo = F'.codigo := by omega
    subst hi
    cases F <;> cases F' <;> simp_all [Fam.codigo]
  case nudo.nudo κ t κ' t' =>
    have h' : Nat.pair κ t = Nat.pair κ' t' := by omega
    rw [Nat.pair_eq_pair] at h'
    rw [h'.1, h'.2]
  all_goals first | rfl | omega

/-! ## Accesos a la validez -/

section Valido
variable {D : Diagrama} (hv : D.Valido)
include hv

theorem v_card {i : ℕ} (hi : i < D.q) : (D.dirs i).card = 3 ∨ (D.dirs i).card = 4 := hv.1 i hi
theorem v_dirs {i : ℕ} (hi : D.q ≤ i) : D.dirs i = ∅ := hv.2.1 i hi
theorem v_puertos {κ : ℕ} (hκ : κ < D.m) : 3 ≤ D.puertos κ := hv.2.2.1 κ hκ
theorem v_norm {κ : ℕ} (hκ : D.m ≤ κ) : D.puertos κ = 0 ∧ D.fam κ = .R := hv.2.2.2.1 κ hκ
theorem v_par {p : Puerto} (hp : p ∈ D.Puertos) :
    D.par p ∈ D.Puertos ∧ D.par (D.par p) = p ∧ D.par p ≠ p ∧ D.tipo (D.par p) = D.tipo p :=
  hv.2.2.2.2.2.1 p hp
theorem v_fuera {p : Puerto} (hp : p ∉ D.Puertos) : D.par p = p ∧ D.tipo p = .identidad :=
  hv.2.2.2.2.2.2.1 p hp
theorem v_ident {p : Puerto} (hp : p ∈ D.Puertos) (ht : D.tipo p = .identidad) :
    D.famP (D.par p) = D.famP p ∧ ¬ (p.esNudo = true ∧ (D.par p).esNudo = true) :=
  hv.2.2.2.2.2.2.2 p hp ht

/-- Sin enlaces del campo, todos los puertos están en identidades. -/
theorem todo_identidad (hk : D.k = 0) {p : Puerto} (hp : p ∈ D.Puertos) : D.tipo p = .identidad := by
  by_contra hne
  have hc : D.tipo p = .campo := by cases h : D.tipo p <;> simp_all
  obtain ⟨hp', hpp, hne', ht⟩ := v_par hv hp
  have hord : p.orden ≠ (D.par p).orden := fun h => hne' (orden_inj h).symm
  have : (D.Puertos.filter fun p => D.tipo p = .campo ∧ p.orden < (D.par p).orden).Nonempty := by
    rcases Nat.lt_or_gt_of_ne hord with h | h
    · exact ⟨p, mem_filter.mpr ⟨hp, hc, h⟩⟩
    · exact ⟨D.par p, mem_filter.mpr ⟨hp', by rw [ht, hc], by rw [hpp]; exact h⟩⟩
  have hk' : 0 < D.k := Finset.card_pos.mpr this
  omega

end Valido

/-- Con marca, x_b + x_d = 1; sin marca, los dos son cero. -/
theorem xb_xd (D : Diagrama) : (D.xb : ℤ) + D.xd = if D.marca.isSome then 1 else 0 := by
  unfold xb xd
  cases D.marca <;> cases D.tipo .marca <;> simp

/-- La marca sólo existe si `marca` no es `none`. -/
theorem xb_xd_none {D : Diagrama} (hm : D.marca = none) : D.xb = 0 ∧ D.xd = 0 := by
  unfold xb xd; simp [hm]

/-! ## Ecuaciones, grupos y la parte interna del rango -/

theorem dif_self (D : Diagrama) (c : Fin 2) (i : Fin D.q) : dif D c i i = 0 := by
  funext a; simp [dif]

theorem dif_symm (D : Diagrama) (c : Fin 2) (i i' : Fin D.q) : dif D c i' i = -dif D c i i' := by
  funext a; simp only [dif, Pi.neg_apply]; ring

theorem dif_trans (D : Diagrama) (c : Fin 2) (i i' i'' : Fin D.q) :
    dif D c i i'' = dif D c i i' + dif D c i' i'' := by
  funext a; simp only [dif, Pi.add_apply]; ring

theorem mismo_refl (D : Diagrama) (i : Fin D.q) : D.Mismo i i := by
  simp [Mismo, dif_self]

theorem mismo_symm {D : Diagrama} {i i' : Fin D.q} (h : D.Mismo i i') : D.Mismo i' i := by
  refine ⟨?_, ?_⟩ <;> rw [dif_symm] <;> exact Submodule.neg_mem _ (by first | exact h.1 | exact h.2)

theorem mismo_trans {D : Diagrama} {i i' i'' : Fin D.q} (h : D.Mismo i i') (h' : D.Mismo i' i'') :
    D.Mismo i i'' := by
  refine ⟨?_, ?_⟩ <;> rw [dif_trans D _ i i' i'']
  · exact Submodule.add_mem _ h.1 h'.1
  · exact Submodule.add_mem _ h.2 h'.2

theorem mem_clase (D : Diagrama) (i a : Fin D.q) : a ∈ D.clase i ↔ D.Mismo i a := by
  classical
  simp [clase]

theorem clase_eq {D : Diagrama} {i i' : Fin D.q} (h : D.Mismo i i') : D.clase i = D.clase i' := by
  ext a
  rw [mem_clase, mem_clase]
  exact ⟨fun ha => mismo_trans (mismo_symm h) ha, fun ha => mismo_trans h ha⟩

theorem clase_ne (D : Diagrama) (i : Fin D.q) : (D.clase i).Nonempty :=
  ⟨i, (mem_clase D i i).mpr (mismo_refl D i)⟩

/-- El representante de un grupo: su menor sitio. -/
noncomputable def rep (D : Diagrama) (i : Fin D.q) : Fin D.q := (D.clase i).min' (clase_ne D i)

theorem rep_mismo (D : Diagrama) (i : Fin D.q) : D.Mismo i (rep D i) :=
  (mem_clase D i _).mp (min'_mem _ _)

theorem rep_eq_of_clase {D : Diagrama} {i i' : Fin D.q} (h : D.clase i = D.clase i') :
    rep D i = rep D i' := by
  unfold rep
  congr 1

theorem rep_rep (D : Diagrama) (i : Fin D.q) : rep D (rep D i) = rep D i :=
  (rep_eq_of_clase (clase_eq (rep_mismo D i))).symm

/-- El número de grupos es el de representantes. -/
theorem p_eq (D : Diagrama) : D.p = (univ.filter fun i => rep D i = i).card := by
  classical
  unfold p grupos
  have himg : univ.image D.clase = (univ.filter fun i => rep D i = i).image D.clase := by
    ext g
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨rep D i, rep_rep D i, (clase_eq (rep_mismo D i)).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  rw [himg, card_image_of_injOn]
  intro i hi i' hi' h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
  rw [← hi, ← hi']
  exact rep_eq_of_clase h

theorem p_le (D : Diagrama) : D.p ≤ D.q := by
  rw [p_eq]
  exact (card_filter_le _ _).trans (by simp)

/-- La parte interna de la cota de rango: 2(q − p) ≤ 𝔯. -/
theorem rangoInterno : LeyRangoInterno := by
  classical
  intro D
  set N := univ.filter fun i : Fin D.q => ¬ (rep D i = i) with hN
  let ι := {x : Fin D.q × Fin 2 // x ∈ N ×ˢ (univ : Finset (Fin 2))}
  let v : ι → D.Coord → ℝ := fun x => dif D x.1.2 x.1.1 (rep D x.1.1)
  have hrep : ∀ x : ι, rep D x.1.1 ≠ x.1.1 := by
    intro x
    have := x.2
    simp only [mem_product, hN, mem_filter, mem_univ, true_and] at this
    exact this.1
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x0
    have h := congrFun hg x0.1
    rw [Finset.sum_apply, Finset.sum_eq_single x0] at h
    · simp only [Pi.smul_apply, smul_eq_mul, v, dif, if_pos rfl] at h
      have : x0.1 ≠ (rep D x0.1.1, x0.1.2) := by
        intro he
        exact hrep x0 (congrArg Prod.fst he).symm
      simpa [this] using h
    · intro x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, v, dif]
      have h1 : x0.1 ≠ x.1 := fun he => hx (Subtype.ext he).symm
      have h2 : x0.1 ≠ (rep D x.1.1, x.1.2) := by
        intro he
        have : rep D x0.1.1 = x0.1.1 := by
          rw [show x0.1.1 = rep D x.1.1 from congrArg Prod.fst he, rep_rep]
        exact hrep x0 this
      have h1' : ¬ x0.1 = (x.1.1, x.1.2) := by simpa using h1
      simp [h1', h2]
    · intro h; exact absurd (mem_univ _) h
  have hsub : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ D.Ecu := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨i, c⟩, hx⟩, rfl⟩
    have hm := rep_mismo D i
    fin_cases c
    · exact hm.1
    · exact hm.2
  have hcard : Fintype.card ι = 2 * (D.q - D.p) := by
    rw [Fintype.card_coe, card_product, card_univ, Fintype.card_fin, p_eq]
    have := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin D.q)))
      (fun i => rep D i = i)
    simp only [card_univ, Fintype.card_fin] at this
    rw [hN]
    omega
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hsub
  have hp := p_le D
  unfold rango
  rw [h1, hcard] at h2
  omega

end ReinasCoste
