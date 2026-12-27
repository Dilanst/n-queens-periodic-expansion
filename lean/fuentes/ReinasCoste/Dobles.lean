import ReinasCoste.Lemas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases

/-!
# El doble cerrado y el segundo ejemplo
-/

namespace ReinasCoste

open Finset Diagrama

theorem cubica_casos : ∀ S : Finset Fam, Cubica S →
    (Fam.R ∈ S ∧ Fam.C ∈ S) ∨ (Fam.R ∈ S ∧ Fam.D ∈ S) ∨ (Fam.C ∈ S ∧ Fam.D ∈ S) := by
  decide

theorem ecu_eq_dif (D : Diagrama) (F : Fam) (i i' : Fin D.q) :
    ecu D F i i' = cf F 0 • dif D 0 i i' + cf F 1 • dif D 1 i i' := by
  funext ⟨a, c⟩
  simp only [ecu, dif, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq]
  rcases eq_or_ne a i with rfl | h <;> rcases eq_or_ne a i' with rfl | h' <;> fin_cases c <;> simp_all

theorem ecu_R (D : Diagrama) (i i' : Fin D.q) : ecu D .R i i' = dif D 0 i i' := by
  rw [ecu_eq_dif]; simp [cf]
theorem ecu_C (D : Diagrama) (i i' : Fin D.q) : ecu D .C i i' = dif D 1 i i' := by
  rw [ecu_eq_dif]; simp [cf]
theorem ecu_D (D : Diagrama) (i i' : Fin D.q) : ecu D .D i i' = dif D 0 i i' - dif D 1 i i' := by
  rw [ecu_eq_dif]; simp [cf, sub_eq_add_neg]

/-- Dos sitios unidos en dos familias de ejes distintos, o en un eje y la diagonal de diferencia, coinciden. -/
theorem mismo_de_ecu (D : Diagrama) (a0 a1 : Fin D.q)
    (h : (ecu D .R a0 a1 ∈ Submodule.span ℝ D.Ecu ∧ ecu D .C a0 a1 ∈ Submodule.span ℝ D.Ecu) ∨
      (ecu D .R a0 a1 ∈ Submodule.span ℝ D.Ecu ∧ ecu D .D a0 a1 ∈ Submodule.span ℝ D.Ecu) ∨
      (ecu D .C a0 a1 ∈ Submodule.span ℝ D.Ecu ∧ ecu D .D a0 a1 ∈ Submodule.span ℝ D.Ecu)) :
    D.Mismo a0 a1 := by
  rw [ecu_R, ecu_C, ecu_D] at h
  rcases h with ⟨h0, h1⟩ | ⟨h0, hd⟩ | ⟨h1, hd⟩
  · exact ⟨h0, h1⟩
  · refine ⟨h0, ?_⟩
    have := Submodule.sub_mem _ h0 hd
    simpa using this
  · refine ⟨?_, h1⟩
    have := Submodule.add_mem _ hd h1
    simpa using this

/-! ## Diagramas de dos sitios -/

theorem span_dos (D : Diagrama) (a0 a1 : Fin D.q) (hcub : ∀ i : Fin D.q, i = a0 ∨ i = a1) :
    Submodule.span ℝ D.Ecu ≤ Submodule.span ℝ (Set.range ![dif D 0 a0 a1, dif D 1 a0 a1]) := by
  rw [Submodule.span_le]
  rintro _ ⟨F, i, i', _, rfl⟩
  rw [ecu_eq_dif]
  have hd : ∀ c : Fin 2,
      dif D c i i' ∈ Submodule.span ℝ (Set.range ![dif D 0 a0 a1, dif D 1 a0 a1]) := by
    intro c
    have hu : dif D c a0 a1 ∈ Submodule.span ℝ (Set.range ![dif D 0 a0 a1, dif D 1 a0 a1]) := by
      apply Submodule.subset_span
      fin_cases c
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    rcases hcub i with hi | hi <;> rcases hcub i' with hi' | hi' <;> rw [hi, hi']
    · rw [dif_self]; exact Submodule.zero_mem _
    · exact hu
    · rw [dif_symm D c a0 a1]; exact Submodule.neg_mem _ hu
    · rw [dif_self]; exact Submodule.zero_mem _
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hd 0)) (Submodule.smul_mem _ _ (hd 1))

theorem rango_dos (D : Diagrama) (a0 a1 : Fin D.q) (hne : a0 ≠ a1)
    (hcub : ∀ i : Fin D.q, i = a0 ∨ i = a1) (hm : D.Mismo a0 a1) : D.rango = 2 := by
  have hli : LinearIndependent ℝ ![dif D 0 a0 a1, dif D 1 a0 a1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst (a0, 0)
    have h1 := congrFun hst (a0, 1)
    simp [dif, hne] at h0 h1
    exact ⟨h0, h1⟩
  have hle : Module.finrank ℝ (Submodule.span ℝ D.Ecu) ≤ 2 := by
    have h1 := Submodule.finrank_mono (span_dos D a0 a1 hcub)
    have h2 := finrank_range_le_card (R := ℝ) ![dif D 0 a0 a1, dif D 1 a0 a1]
    simp only [Fintype.card_fin, Set.finrank] at h2
    omega
  have hge : 2 ≤ Module.finrank ℝ (Submodule.span ℝ D.Ecu) := by
    have h1 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1
    have hsub : Submodule.span ℝ (Set.range ![dif D 0 a0 a1, dif D 1 a0 a1]) ≤
        Submodule.span ℝ D.Ecu := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      fin_cases c
      · exact hm.1
      · exact hm.2
    have h2 := Submodule.finrank_mono hsub
    omega
  unfold rango
  omega

theorem grupos_dos (D : Diagrama) (a0 a1 : Fin D.q) (hcub : ∀ i : Fin D.q, i = a0 ∨ i = a1)
    (hm : D.Mismo a0 a1) : D.grupos = {univ} := by
  have hall : ∀ i j : Fin D.q, D.Mismo i j := by
    intro i j
    rcases hcub i with rfl | rfl <;> rcases hcub j with rfl | rfl
    · exact mismo_refl D _
    · exact hm
    · exact mismo_symm hm
    · exact mismo_refl D _
  have hcl : ∀ i, D.clase i = univ := by
    intro i; ext a; simp [mem_clase, hall]
  unfold grupos
  ext g
  simp only [mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; exact hcl i
  · rintro rfl; exact ⟨a0, hcl a0⟩

/-- Sin nudos ni marca, el valor es la suma sobre las posiciones de los sitios. -/
theorem valor_sin_nudos (T : Tablero) (D : Diagrama) (hm : D.m = 0) (hmk : D.marca = none)
    (lam : Fin D.m → ℤ) :
    valor T D = 1 / (D.q.factorial : ℝ) * ∑ pos : Fin D.q → Fin T.n × Fin T.n,
      (∏ i, T.x (pos i).1 (pos i).2) * ∏ pp ∈ D.primeros, D.entrada T pos lam 0 pp := by
  haveI : IsEmpty (Fin D.m) := by rw [hm]; infer_instance
  have hpi : Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)) = {lam} := by
    ext l
    simp only [Fintype.mem_piFinset, IsEmpty.forall_iff, true_iff, mem_singleton]
    funext κ; exact isEmptyElim κ
  have hlm : D.lineasMarca T = {0} := by unfold lineasMarca; rw [hmk]
  have hpm : D.pesoMarca T = 1 := by unfold pesoMarca; simp [hmk]
  have hfm : (D.m.factorial : ℝ) = 1 := by rw [hm]; simp
  unfold valor
  rw [hpi, hlm, hpm]
  simp [hfm]

/-! ## El doble cerrado -/

theorem doble_sitio_mem (S : Finset Fam) (i : ℕ) (F : Fam) :
    Puerto.sitio i F ∈ (dobleCerrado S).Puertos ↔ i < 2 ∧ F ∈ S := by
  rw [sitio_mem]
  show i < 2 ∧ F ∈ (if i < 2 then S else ∅) ↔ i < 2 ∧ F ∈ S
  constructor
  · rintro ⟨hi, hF⟩; rw [if_pos hi] at hF; exact ⟨hi, hF⟩
  · rintro ⟨hi, hF⟩; exact ⟨hi, by rw [if_pos hi]; exact hF⟩

theorem doble_puerto (S : Finset Fam) (p : Puerto) :
    p ∈ (dobleCerrado S).Puertos ↔ ∃ F ∈ S, p = .sitio 0 F ∨ p = .sitio 1 F := by
  cases p with
  | sitio i F =>
    rw [doble_sitio_mem]
    constructor
    · rintro ⟨hi, hF⟩
      refine ⟨F, hF, ?_⟩
      interval_cases i <;> simp
    · rintro ⟨G, hG, h | h⟩ <;> cases h <;> exact ⟨by norm_num, hG⟩
  | nudo κ t =>
    rw [nudo_mem]
    simp [dobleCerrado]
  | marca =>
    rw [marca_mem]
    simp [dobleCerrado]

@[simp] theorem doble_par0 (S : Finset Fam) (F : Fam) :
    (dobleCerrado S).par (.sitio 0 F) = if F ∈ S then .sitio 1 F else .sitio 0 F := rfl

@[simp] theorem doble_par1 (S : Finset Fam) (F : Fam) :
    (dobleCerrado S).par (.sitio 1 F) = if F ∈ S then .sitio 0 F else .sitio 1 F := rfl

theorem doble_valido (S : Finset Fam) (hS : Cubica S) : (dobleCerrado S).Valido := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show (if i < 2 then S else ∅).card = 3 ∨ (if i < 2 then S else ∅).card = 4
    rw [if_pos (show i < 2 from hi)]; exact hS
  · intro i hi
    show (if i < 2 then S else ∅) = ∅
    rw [if_neg (by simpa [dobleCerrado] using hi)]
  · intro κ hκ; exact absurd hκ (Nat.not_lt_zero _)
  · intro κ _; exact ⟨rfl, rfl⟩
  · intro F hF; cases hF
  · intro p hp
    obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto S p).mp hp
    · refine ⟨?_, ?_, ?_, rfl⟩
      · rw [doble_par0, if_pos hF]; exact (doble_puerto S _).mpr ⟨F, hF, Or.inr rfl⟩
      · simp [hF]
      · simp [hF]
    · refine ⟨?_, ?_, ?_, rfl⟩
      · rw [doble_par1, if_pos hF]; exact (doble_puerto S _).mpr ⟨F, hF, Or.inl rfl⟩
      · simp [hF]
      · simp [hF]
  · intro p hp
    refine ⟨?_, rfl⟩
    cases p with
    | sitio i F =>
      rw [doble_sitio_mem] at hp
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i
        · show (if F ∈ S then Puerto.sitio 1 F else Puerto.sitio 0 F) = _
          rw [if_neg (fun h => hp ⟨by norm_num, h⟩)]
        · show (if F ∈ S then Puerto.sitio 0 F else Puerto.sitio 1 F) = _
          rw [if_neg (fun h => hp ⟨by norm_num, h⟩)]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        rfl
    | nudo κ t => rfl
    | marca => rfl
  · intro p hp _
    obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto S p).mp hp
    · simp [doble_par0, hF, famP, Puerto.esNudo]
    · simp [doble_par1, hF, famP, Puerto.esNudo]

theorem doble_conexo (S : Finset Fam) (hS : Cubica S) : (dobleCerrado S).Conexo := by
  obtain ⟨F0, hF0⟩ : S.Nonempty := card_pos.mp (by rcases hS with h | h <;> omega)
  refine ⟨⟨.sitio 0 F0, (doble_sitio_mem S 0 F0).mpr ⟨by norm_num, hF0⟩⟩, ?_⟩
  rintro T hT ⟨p0, hp0, hT0⟩ p hp
  have both : Vertice.sitio 0 ∈ T ∧ Vertice.sitio 1 ∈ T := by
    obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto S p0).mp hp0
    · have h := hT _ hp0 hT0
      simp only [doble_par0, if_pos hF, Puerto.vertice] at h hT0
      exact ⟨hT0, h⟩
    · have h := hT _ hp0 hT0
      simp only [doble_par1, if_pos hF, Puerto.vertice] at h hT0
      exact ⟨h, hT0⟩
  obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto S p).mp hp
  · exact both.1
  · exact both.2

/-- Los dos sitios del doble cerrado. -/
def d0 (S : Finset Fam) : Fin (dobleCerrado S).q := ⟨0, Nat.zero_lt_two⟩
def d1 (S : Finset Fam) : Fin (dobleCerrado S).q := ⟨1, Nat.one_lt_two⟩

theorem doble_cub (S : Finset Fam) (i : Fin (dobleCerrado S).q) : i = d0 S ∨ i = d1 S := by
  obtain ⟨i, hi⟩ := i
  have hi' : i < 2 := hi
  interval_cases i
  · left; rfl
  · right; rfl

theorem doble_unido (S : Finset Fam) (F : Fam) (hF : F ∈ S) : (dobleCerrado S).Unido F 0 1 := by
  refine ⟨Nat.zero_lt_two, Nat.one_lt_two, ?_, ?_, rfl, rfl, Or.inl ?_⟩
  · show F ∈ (if 0 < 2 then S else ∅); simpa using hF
  · show F ∈ (if 1 < 2 then S else ∅); simpa using hF
  · simp [hF]

theorem doble_ecu_mem (S : Finset Fam) (F : Fam) (hF : F ∈ S) :
    ecu (dobleCerrado S) F (d0 S) (d1 S) ∈ Submodule.span ℝ (dobleCerrado S).Ecu :=
  Submodule.subset_span ⟨F, d0 S, d1 S, doble_unido S F hF, rfl⟩

theorem doble_mismo (S : Finset Fam) (hS : Cubica S) : (dobleCerrado S).Mismo (d0 S) (d1 S) := by
  apply mismo_de_ecu
  rcases cubica_casos S hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨doble_ecu_mem S _ h1, doble_ecu_mem S _ h2⟩
  · exact Or.inr (Or.inl ⟨doble_ecu_mem S _ h1, doble_ecu_mem S _ h2⟩)
  · exact Or.inr (Or.inr ⟨doble_ecu_mem S _ h1, doble_ecu_mem S _ h2⟩)

theorem doble_rango (S : Finset Fam) (hS : Cubica S) : (dobleCerrado S).rango = 2 :=
  rango_dos _ (d0 S) (d1 S) (by simp [d0, d1, Fin.ext_iff]) (doble_cub S) (doble_mismo S hS)

theorem doble_grupos (S : Finset Fam) (hS : Cubica S) : (dobleCerrado S).grupos = {univ} :=
  grupos_dos _ (d0 S) (d1 S) (doble_cub S) (doble_mismo S hS)

theorem doble_k (S : Finset Fam) : (dobleCerrado S).k = 0 := by
  unfold k
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ h
  exact absurd h.1 (by simp [dobleCerrado])

theorem doble_f (S : Finset Fam) : (dobleCerrado S).f = 0 := by
  unfold f; simp [dobleCerrado]

theorem doble_xb (S : Finset Fam) : (dobleCerrado S).xb = 0 ∧ (dobleCerrado S).xd = 0 :=
  xb_xd_none rfl

theorem doble_coste (S : Finset Fam) (hS : Cubica S) : (dobleCerrado S).coste = 0 := by
  unfold coste
  rw [doble_rango S hS, doble_f, doble_k, (doble_xb S).1]
  simp [dobleCerrado]

theorem dobleCerrado_ley : LeyDobleCerrado := by
  intro S hS
  refine ⟨doble_valido S hS, doble_conexo S hS, doble_rango S hS, ?_, doble_f S, doble_k S,
    (doble_xb S).1, (doble_xb S).2, doble_coste S hS⟩
  unfold p; rw [doble_grupos S hS]; rfl

/-! ## Valor del doble cerrado -/

theorem doble_primeros (S : Finset Fam) : (dobleCerrado S).primeros = S.image (Puerto.sitio 0) := by
  ext p
  simp only [primeros, mem_filter, mem_image]
  constructor
  · rintro ⟨hp, hord⟩
    obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto S p).mp hp
    · exact ⟨F, hF, rfl⟩
    · simp [hF, Puerto.orden] at hord
  · rintro ⟨F, hF, rfl⟩
    refine ⟨(doble_puerto S _).mpr ⟨F, hF, Or.inl rfl⟩, ?_⟩
    simp only [doble_par0, if_pos hF, Puerto.orden]
    omega

/-- Dos familias distintas de las de un sitio determinan la casilla. -/
theorem casilla_det {n : ℕ} (S : Finset Fam) (hS : Cubica S) (e e' : Fin n × Fin n) :
    (∀ F ∈ S, idx F (e.1 : ℤ) (e.2 : ℤ) = idx F (e'.1 : ℤ) (e'.2 : ℤ)) ↔ e = e' := by
  constructor
  · intro h
    have key : (e.1 : ℤ) = e'.1 ∧ (e.2 : ℤ) = e'.2 := by
      rcases cubica_casos S hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a := h _ h1; have b := h _ h2; simp only [idx] at a b; omega
      · have a := h _ h1; have b := h _ h2; simp only [idx] at a b; omega
      · have a := h _ h1; have b := h _ h2; simp only [idx] at a b; omega
    obtain ⟨k1, k2⟩ := key
    ext <;> omega
  · rintro rfl F _; rfl

theorem suma_doble_aux (T : Tablero) (c : ℝ) :
    ∑ pos : Fin 2 → Fin T.n × Fin T.n,
        (∏ i, T.x (pos i).1 (pos i).2) * (c * (if pos 0 = pos 1 then 1 else 0)) =
      c * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 := by
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin T.n × Fin T.n) _
    (fun ab => (T.x ab.1.1 ab.1.2 * T.x ab.2.1 ab.2.2) * (c * if ab.1 = ab.2 then 1 else 0))
    (fun pos => by simp [piFinTwoEquiv, Fin.prod_univ_two])]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [mul_sum]
  exact sum_congr rfl (fun e _ => by ring)

theorem doble_valor (T : Tablero) (S : Finset Fam) (hS : Cubica S) :
    valor T (dobleCerrado S) = (-1) ^ S.card / 2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 := by
  rw [valor_sin_nudos T _ rfl rfl (fun κ => κ.elim0)]
  have hent : ∀ (pos : Fin (dobleCerrado S).q → Fin T.n × Fin T.n), ∀ F ∈ S,
      (dobleCerrado S).entrada T pos (fun κ => κ.elim0) 0 (.sitio 0 F) =
        -delta (T.linea F (pos (d0 S))) (T.linea F (pos (d1 S))) := by
    intro pos F hF
    simp [entrada, hF, Puerto.esNudo, lineaP, dobleCerrado, d0, d1]
  have hprod : ∀ (pos : Fin (dobleCerrado S).q → Fin T.n × Fin T.n),
      ∏ pp ∈ (dobleCerrado S).primeros, (dobleCerrado S).entrada T pos (fun κ => κ.elim0) 0 pp =
        (-1) ^ S.card * (if pos (d0 S) = pos (d1 S) then 1 else 0) := by
    intro pos
    rw [doble_primeros, prod_image (fun F _ G _ h => by cases h; rfl),
      prod_congr rfl (hent pos), prod_neg]
    congr 1
    simp only [delta, Tablero.linea, Prod.mk.injEq, true_and]
    rw [prod_boole]
    simp only [casilla_det S hS]
  have h2 : ((dobleCerrado S).q.factorial : ℝ) = 2 := by
    show ((Nat.factorial 2 : ℕ) : ℝ) = 2
    norm_num [Nat.factorial]
  rw [h2]
  simp_rw [hprod]
  have haux := suma_doble_aux T ((-1 : ℝ) ^ S.card)
  calc (1 / 2 : ℝ) * ∑ pos : Fin (dobleCerrado S).q → Fin T.n × Fin T.n,
        (∏ i, T.x (pos i).1 (pos i).2) * ((-1) ^ S.card * (if pos (d0 S) = pos (d1 S) then 1 else 0))
      = 1 / 2 * ((-1) ^ S.card * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2) := by
        rw [← haux]; rfl
    _ = _ := by ring

end ReinasCoste
