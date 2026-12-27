import ReinasCoste.Dobles
import ReinasPF.Pruebas

/-!
# Pruebas: grupos cerrados, coste cero, tamaño, B₀ y controles
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Grupos cerrados -/

theorem grupoCerrado : LeyGrupoCerrado := by
  classical
  intro D hv hc hp hk hm
  have hid : ∀ p ∈ D.Puertos, D.tipo p = .identidad := fun p hpm => todo_identidad hv hk hpm
  have hmk : Puerto.marca ∉ D.Puertos := by rw [marca_mem, hm]; simp
  -- El compañero de un puerto de nudo es un puerto de sitio de la familia del nudo.
  have hnudo : ∀ κ t, Puerto.nudo κ t ∈ D.Puertos →
      ∃ i, i < D.q ∧ D.fam κ ∈ D.dirs i ∧ D.par (.nudo κ t) = .sitio i (D.fam κ) := by
    intro κ t hpt
    obtain ⟨hpp, -, -, -⟩ := v_par hv hpt
    obtain ⟨hfam, hnn⟩ := v_ident hv hpt (hid _ hpt)
    cases hq : D.par (.nudo κ t) with
    | sitio i F =>
      rw [hq] at hpp hfam
      rw [sitio_mem] at hpp
      simp only [famP] at hfam
      subst hfam
      exact ⟨i, hpp.1, hpp.2, rfl⟩
    | nudo κ' t' => exact absurd ⟨rfl, by rw [hq]; rfl⟩ hnn
    | marca => rw [hq] at hpp; exact absurd hpp hmk
  -- Ningún nudo es libre.
  have hf : D.f = 0 := by
    unfold f
    rw [card_eq_zero, filter_eq_empty_iff]
    intro κ hκ hfree
    rw [mem_range] at hκ
    have h3 := v_puertos hv hκ
    have hp0 : Puerto.nudo κ 0 ∈ D.Puertos := (nudo_mem D κ 0).mpr ⟨hκ, by omega⟩
    obtain ⟨i, hi, hF, hpar⟩ := hnudo κ 0 hp0
    apply hfree
    refine ⟨i, D.fam κ, 0, hi, hF, hid _ ((sitio_mem D i _).mpr ⟨hi, hF⟩), ?_⟩
    have := (v_par hv hp0).2.1
    rw [hpar] at this
    exact this
  -- Con dos sitios o menos no hay nudos: cada uno pide tres sitios distintos.
  have hm0 : D.q ≤ 2 → D.m = 0 := by
    intro hq2
    by_contra hne
    have hκ : 0 < D.m := Nat.pos_of_ne_zero hne
    have h3 := v_puertos hv hκ
    obtain ⟨i0, hi0, -, h0⟩ := hnudo 0 0 ((nudo_mem D 0 0).mpr ⟨hκ, by omega⟩)
    obtain ⟨i1, hi1, -, h1⟩ := hnudo 0 1 ((nudo_mem D 0 1).mpr ⟨hκ, by omega⟩)
    obtain ⟨i2, hi2, -, h2⟩ := hnudo 0 2 ((nudo_mem D 0 2).mpr ⟨hκ, by omega⟩)
    have inj : ∀ a b, a < 3 → b < 3 → D.par (.nudo 0 a) = D.par (.nudo 0 b) → a = b := by
      intro a b ha hb h
      have ha' := (v_par hv ((nudo_mem D 0 a).mpr ⟨hκ, by omega⟩)).2.1
      have hb' := (v_par hv ((nudo_mem D 0 b).mpr ⟨hκ, by omega⟩)).2.1
      rw [h] at ha'
      rw [ha'] at hb'
      cases hb'
      rfl
    have : i0 = i1 ∨ i0 = i2 ∨ i1 = i2 := by omega
    rcases this with h | h | h
    · have := inj 0 1 (by norm_num) (by norm_num) (by rw [h0, h1, h]); omega
    · have := inj 0 2 (by norm_num) (by norm_num) (by rw [h0, h2, h]); omega
    · have := inj 1 2 (by norm_num) (by norm_num) (by rw [h1, h2, h]); omega
  -- Hay al menos dos sitios.
  have hq1 : 1 ≤ D.q := by
    obtain ⟨p0, hp0⟩ := hc.1
    cases p0 with
    | sitio i F => have := ((sitio_mem D i F).mp hp0).1; omega
    | nudo κ t => obtain ⟨i, hi, -, -⟩ := hnudo κ t hp0; omega
    | marca => exact absurd hp0 hmk
  have hq2 : 2 ≤ D.q := by
    by_contra hlt
    have hq : D.q = 1 := by omega
    have hm0' := hm0 (by omega)
    have hc0 := v_card hv (show 0 < D.q by omega)
    obtain ⟨F, hF⟩ : (D.dirs 0).Nonempty := card_pos.mp (by omega)
    have hp0 : Puerto.sitio 0 F ∈ D.Puertos := (sitio_mem D 0 F).mpr ⟨by omega, hF⟩
    obtain ⟨hpp, -, hne, -⟩ := v_par hv hp0
    obtain ⟨hfam, -⟩ := v_ident hv hp0 (hid _ hp0)
    cases hq' : D.par (.sitio 0 F) with
    | sitio i G =>
      rw [hq'] at hpp hfam hne
      rw [sitio_mem] at hpp
      simp only [famP] at hfam
      have : i = 0 := by omega
      subst this
      subst hfam
      exact hne rfl
    | nudo κ t => rw [hq', nudo_mem] at hpp; omega
    | marca => rw [hq'] at hpp; exact hmk hpp
  -- Coste.
  have hr := rangoInterno D
  have hx := xb_xd_none hm
  have hcost : (D.q : ℤ) - 2 ≤ D.coste := by
    unfold coste
    rw [hf, hk, hx.1]
    rw [hp] at hr
    push_cast at hr ⊢
    omega
  refine ⟨hf, hq2, hcost, fun hq2' => ?_⟩
  have hm0' := hm0 (by omega)
  -- Cada puerto de sitio se empareja con el del otro sitio en la misma familia.
  have hpar : ∀ i F, i < 2 → F ∈ D.dirs i →
      D.par (.sitio i F) = .sitio (1 - i) F ∧ F ∈ D.dirs (1 - i) := by
    intro i F hi hF
    have hpi : Puerto.sitio i F ∈ D.Puertos := (sitio_mem D i F).mpr ⟨by omega, hF⟩
    obtain ⟨hpp, -, hne, -⟩ := v_par hv hpi
    obtain ⟨hfam, -⟩ := v_ident hv hpi (hid _ hpi)
    cases hq' : D.par (.sitio i F) with
    | sitio i' G =>
      rw [hq'] at hpp hfam hne
      rw [sitio_mem] at hpp
      simp only [famP] at hfam
      subst hfam
      have h1 : i' ≠ i := fun h => hne (by rw [h])
      have h2 : i' = 1 - i := by omega
      subst h2
      exact ⟨rfl, hpp.2⟩
    | nudo κ t => rw [hq', nudo_mem] at hpp; omega
    | marca => rw [hq'] at hpp; exact absurd hpp hmk
  have hS1 : D.dirs 1 = D.dirs 0 := by
    ext F
    constructor
    · intro hF; exact (hpar 1 F (by norm_num) hF).2
    · intro hF; exact (hpar 0 F (by norm_num) hF).2
  have hcub : Cubica (D.dirs 0) := v_card hv (show 0 < D.q by omega)
  refine ⟨D.dirs 0, hcub, ?_⟩
  apply Diagrama.ext
  · exact hq2'
  · funext i
    show D.dirs i = if i < 2 then D.dirs 0 else ∅
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rw [if_pos hi]
      interval_cases i
      · rfl
      · exact hS1
    · rw [if_neg (by omega)]
      exact v_dirs hv (by omega)
  · exact hm0'
  · funext κ; exact (v_norm hv (by omega)).2
  · funext κ; exact (v_norm hv (by omega)).1
  · exact hm
  · funext p
    cases p with
    | sitio i F =>
      by_cases hpi : Puerto.sitio i F ∈ D.Puertos
      · rw [sitio_mem] at hpi
        have hi : i < 2 := by omega
        rw [(hpar i F hi hpi.2).1]
        interval_cases i
        · show _ = if F ∈ D.dirs 0 then Puerto.sitio 1 F else Puerto.sitio 0 F
          rw [if_pos hpi.2]
        · show _ = if F ∈ D.dirs 0 then Puerto.sitio 0 F else Puerto.sitio 1 F
          rw [if_pos (hS1 ▸ hpi.2)]
      · rw [(v_fuera hv hpi).1]
        rw [sitio_mem] at hpi
        rcases Nat.lt_or_ge i 2 with hi | hi
        · interval_cases i
          · show _ = if F ∈ D.dirs 0 then Puerto.sitio 1 F else Puerto.sitio 0 F
            rw [if_neg (fun h => hpi ⟨by omega, h⟩)]
          · show _ = if F ∈ D.dirs 0 then Puerto.sitio 0 F else Puerto.sitio 1 F
            rw [if_neg (fun h => hpi ⟨by omega, hS1 ▸ h⟩)]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rfl
    | nudo κ t =>
      rw [(v_fuera hv (by rw [nudo_mem]; omega)).1]
      rfl
    | marca =>
      rw [(v_fuera hv hmk).1]
      rfl
  · funext p
    by_cases hpp : p ∈ D.Puertos
    · exact hid p hpp
    · exact (v_fuera hv hpp).2

/-! ## El esqueleto de `ReinasPF` de un diagrama -/

theorem suma_grupos (D : Diagrama) : ∑ g ∈ D.grupos, g.card = D.q := by
  classical
  have h := card_eq_sum_card_image D.clase (univ : Finset (Fin D.q))
  rw [card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  unfold grupos
  refine sum_congr rfl (fun g hg => ?_)
  obtain ⟨i0, -, rfl⟩ := mem_image.mp hg
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact (clase_eq ((mem_clase D i0 a).mp h)).symm
  · intro h; rw [← h]; exact (mem_clase D a a).mpr (mismo_refl D a)

theorem b_le (D : Diagrama) (g : Finset (Fin D.q)) : D.b g ≤ 4 := by
  classical
  unfold b
  exact (card_filter_le _ _).trans (by simp; rfl)

open ReinasPF in
/-- El esqueleto de un diagrama, con las dos cotas de grafos. -/
noncomputable def esqueleto (D : Diagrama)
    (hR : 20 * (D.rango : ℤ) ≥ 40 * ((D.q : ℤ) - D.p) + ∑ g ∈ D.grupos, mu20 (D.b g))
    (hE : 2 * (D.k : ℤ) ≥ ∑ g ∈ D.grupos, salidas g.card (D.b g) + 3 * D.f - D.xb + D.xd) :
    Esqueleto where
  grupos := D.grupos.toList.map fun g => (g.card, D.b g)
  f := D.f
  k := D.k
  xb := D.xb
  xd := D.xd
  R := D.rango
  j := D.coste
  validos := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    rw [mem_toList] at hc
    refine ⟨?_, b_le D c⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp hc
    exact card_pos.mpr (clase_ne D i)
  no_neg := ⟨by positivity, by positivity, by positivity, by positivity⟩
  marca := by
    have := xb_xd D
    split_ifs at this <;> omega
  coste := by
    rw [List.map_map]
    have : ((D.grupos.toList.map ((fun g : ℕ × ℕ => (g.1 : ℤ)) ∘ fun g => (g.card, D.b g))).sum) =
        (D.q : ℤ) := by
      rw [Finset.sum_map_toList]
      show ∑ x ∈ D.grupos, ((x.card : ℕ) : ℤ) = (D.q : ℤ)
      exact_mod_cast suma_grupos D
    rw [this]
    rfl
  rango := by
    simp only [List.map_map, List.length_map, length_toList]
    rw [Finset.sum_map_toList, Finset.sum_map_toList]
    have hq : ∑ x ∈ D.grupos, (((fun g : ℕ × ℕ => (g.1 : ℤ)) ∘ fun g => (g.card, D.b g)) x) =
        (D.q : ℤ) := by
      show ∑ x ∈ D.grupos, ((x.card : ℕ) : ℤ) = (D.q : ℤ)
      exact_mod_cast suma_grupos D
    rw [hq]
    simpa [Function.comp, p] using hR
  extremos := by
    simp only [List.map_map]
    rw [Finset.sum_map_toList]
    simpa [Function.comp] using hE

theorem esqueleto_q (D : Diagrama) (hR) (hE) : (esqueleto D hR hE).q = D.q := by
  unfold ReinasPF.Esqueleto.q esqueleto
  simp only [List.map_map]
  rw [Finset.sum_map_toList]
  show ∑ x ∈ D.grupos, ((x.card : ℕ) : ℤ) = (D.q : ℤ)
  exact_mod_cast suma_grupos D

/-- Un diagrama válido y conexo tiene sitios, nudos libres o marca. -/
theorem positivo {D : Diagrama} (hc : D.Conexo) :
    1 ≤ (D.q : ℤ) + D.f + ((D.xb : ℤ) + D.xd) := by
  classical
  have hx := xb_xd D
  obtain ⟨p0, hp0⟩ := hc.1
  cases p0 with
  | sitio i F => have := ((sitio_mem D i F).mp hp0).1; omega
  | nudo κ t =>
    rw [nudo_mem] at hp0
    by_cases hq : D.q = 0
    · have hf : 1 ≤ D.f := by
        unfold f
        exact card_pos.mpr ⟨κ, mem_filter.mpr ⟨mem_range.mpr hp0.1,
          fun ⟨i, _, _, hi, _⟩ => by omega⟩⟩
      split_ifs at hx <;> omega
    · split_ifs at hx <;> omega
  | marca =>
    rw [marca_mem] at hp0
    rw [if_pos hp0] at hx
    omega

/-! ## Coste cero y tamaño -/

theorem costeCero : LeyCosteCero := by
  intro hR hE D hv hc
  by_cases hexc : D.p = 1 ∧ D.k = 0 ∧ D.marca = none
  · obtain ⟨_, hq2, hcost, hdoble⟩ := grupoCerrado D hv hc hexc.1 hexc.2.1 hexc.2.2
    refine ⟨by omega, fun h0 => hdoble (by omega), fun hm => absurd hexc.2.2 hm⟩
  · have h4 := ReinasPF.g2.2 (esqueleto D (hR D hv hc) (hE D hv hc hexc))
    rw [esqueleto_q] at h4
    simp only [esqueleto, ReinasPF.Esqueleto.x] at h4
    have hpos := positivo hc
    have hx := xb_xd D
    refine ⟨by omega, fun h0 => by omega, fun hm => ?_⟩
    have : D.marca.isSome = true := by
      cases h : D.marca
      · exact absurd h hm
      · rfl
    rw [if_pos this] at hx
    omega

theorem tamano : LeyTamano := by
  intro hR hE D hv hc hj
  by_cases hexc : D.p = 1 ∧ D.k = 0 ∧ D.marca = none
  · obtain ⟨hf, hq2, hcost, hdoble⟩ := grupoCerrado D hv hc hexc.1 hexc.2.1 hexc.2.2
    have hq3 : 3 ≤ D.q := by
      by_contra h
      obtain ⟨S, hS, hD⟩ := hdoble (by omega)
      rw [hD, doble_coste S hS] at hj
      omega
    have hx := xb_xd_none hexc.2.2
    rw [hf, hexc.2.1, hx.1, hx.2]
    push_cast
    constructor <;> omega
  · have E4 := ReinasPF.g2.2 (esqueleto D (hR D hv hc) (hE D hv hc hexc))
    have E5 := ReinasPF.g3 (esqueleto D (hR D hv hc) (hE D hv hc hexc))
    rw [esqueleto_q] at E4
    simp only [esqueleto, ReinasPF.Esqueleto.x] at E4 E5
    constructor <;> omega

/-! ## B₀ -/

theorem sumaDobles : LeySumaDobles := by
  intro T
  have hval : ∀ S ∈ (univ : Finset (Finset Fam)).filter Cubica,
      valor T (dobleCerrado S) = (-1) ^ S.card / 2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 :=
    fun S hS => doble_valor T S (mem_filter.mp hS).2
  rw [sum_congr rfl hval, ← sum_mul]
  congr 1
  have : ∑ S ∈ (univ : Finset (Finset Fam)).filter Cubica, ((-1 : ℤ) ^ S.card) = -3 := by decide
  have h' : ∑ S ∈ (univ : Finset (Finset Fam)).filter Cubica, ((-1 : ℝ) ^ S.card / 2) =
      ((∑ S ∈ (univ : Finset (Finset Fam)).filter Cubica, ((-1 : ℤ) ^ S.card) : ℤ) : ℝ) * (1 / 2) := by
    push_cast
    rw [sum_mul]
    exact sum_congr rfl (fun S _ => by ring)
  rw [h', this]
  norm_num

theorem b0 : LeyB0 := by
  intro hR hE T
  have hB : B 0 T = U 0 T := by simp [B]
  have hV : V 0 T = 0 := by
    unfold V
    haveI : IsEmpty {D : Diagrama // D.Valido ∧ D.Conexo ∧ D.marca ≠ none ∧ D.coste = ((0 : ℕ) : ℤ)} :=
      ⟨fun ⟨D, hv, hc, hm, h0⟩ => by
        have := (costeCero hR hE D hv hc).2.2 hm
        push_cast at h0
        omega⟩
    exact tsum_empty
  have hclas : ∀ D : {D : Diagrama // D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = ((0 : ℕ) : ℤ)},
      ∃ S, Cubica S ∧ D.1 = dobleCerrado S := fun D =>
    (costeCero hR hE D.1 D.2.1 D.2.2.1).2.1 (by have := D.2.2.2.2; push_cast at this; exact this)
  let e : {S : Finset Fam // Cubica S} ≃
      {D : Diagrama // D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = ((0 : ℕ) : ℤ)} :=
    { toFun := fun S => ⟨dobleCerrado S.1, doble_valido S.1 S.2, doble_conexo S.1 S.2, rfl,
        by rw [doble_coste S.1 S.2]; rfl⟩
      invFun := fun D => ⟨D.1.dirs 0, by
        obtain ⟨S, hS, hD⟩ := hclas D
        rw [hD]
        exact hS⟩
      left_inv := fun S => Subtype.ext rfl
      right_inv := fun D => by
        apply Subtype.ext
        obtain ⟨S, _, hD⟩ := hclas D
        show dobleCerrado (D.1.dirs 0) = D.1
        rw [hD]
        rfl }
  have hU : U 0 T = -(3 / 2) * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 := by
    unfold U
    rw [← e.tsum_eq, tsum_fintype, ← sumaDobles T]
    exact (sum_subtype _ (fun S => by simp) (fun S => valor T (dobleCerrado S))).symm
  exact ⟨hB, hV, hB.trans hU⟩

theorem b0Predictor : LeyB0Predictor := by
  intro hR hE T s p hx
  rw [(b0 hR hE T).2.2]
  congr 1
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [hx]
  ring

theorem marcadas : LeyMarcadas := by
  intro T
  have h1 : composiciones 1 1 = [[1]] := rfl
  have h2 : composiciones 1 2 = [[2]] := rfl
  have h3 : composiciones 2 2 = [[1, 1]] := rfl
  have i1 : Icc 1 1 = {1} := rfl
  have i2 : Icc 1 2 = {1, 2} := by decide
  constructor
  · simp [B, i1, h1]
  · rw [B, i2, sum_insert (by decide), sum_singleton, h2, h3]
    simp
    ring

theorem escala : LeyEscala := by
  intro D s hs
  rw [← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs]
  congr 1
  unfold coste
  ring

/-! ## El segundo ejemplo -/

theorem ej_puertos : ejemplo2.Puertos = (dobleCerrado {.R, .C, .D}).Puertos := rfl

theorem ej_puerto (p : Puerto) :
    p ∈ ejemplo2.Puertos ↔ ∃ F ∈ ({.R, .C, .D} : Finset Fam), p = .sitio 0 F ∨ p = .sitio 1 F := by
  rw [ej_puertos]; exact doble_puerto _ p

theorem ej_par : ejemplo2.par = (dobleCerrado {.R, .C, .D}).par := rfl

theorem ej_mem (F : Fam) : F ∈ ({.R, .C, .D} : Finset Fam) ↔ F ≠ .A := by
  cases F <;> simp

theorem ej_par0 (F : Fam) (hF : F ≠ .A) : ejemplo2.par (.sitio 0 F) = .sitio 1 F := by
  rw [ej_par, doble_par0, if_pos ((ej_mem F).mpr hF)]

theorem ej_par1 (F : Fam) (hF : F ≠ .A) : ejemplo2.par (.sitio 1 F) = .sitio 0 F := by
  rw [ej_par, doble_par1, if_pos ((ej_mem F).mpr hF)]

theorem ej_tipo0 (F : Fam) : ejemplo2.tipo (.sitio 0 F) = if F = .D then .campo else .identidad := by
  cases F <;> rfl

theorem ej_tipo1 (F : Fam) : ejemplo2.tipo (.sitio 1 F) = if F = .D then .campo else .identidad := by
  cases F <;> rfl

theorem cubica_RCD : Cubica ({.R, .C, .D} : Finset Fam) := by decide

theorem ej_valido : ejemplo2.Valido := by
  have hd := doble_valido _ cubica_RCD
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro p hp
    rw [ej_puertos] at hp
    obtain ⟨h1, h2, h3, -⟩ := hd.2.2.2.2.2.1 p hp
    refine ⟨by rw [ej_puertos, ej_par]; exact h1, by rw [ej_par]; exact h2, by rw [ej_par]; exact h3, ?_⟩
    obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto _ p).mp hp
    · rw [ej_par0 F ((ej_mem F).mp hF), ej_tipo0, ej_tipo1]
    · rw [ej_par1 F ((ej_mem F).mp hF), ej_tipo0, ej_tipo1]
  · intro p hp
    rw [ej_puertos] at hp
    refine ⟨by rw [ej_par]; exact (hd.2.2.2.2.2.2.1 p hp).1, ?_⟩
    cases p with
    | sitio i F =>
      rw [doble_sitio_mem, ej_mem] at hp
      rcases Nat.lt_or_ge i 2 with hi | hi
      · have hA : F = .A := by
          by_contra h
          exact hp ⟨hi, h⟩
        subst hA
        interval_cases i
        · rw [ej_tipo0]; rfl
        · rw [ej_tipo1]; rfl
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        rfl
    | nudo κ t => rfl
    | marca => rfl
  · intro p hp _
    rw [ej_puertos] at hp
    obtain ⟨F, hF, rfl | rfl⟩ := (doble_puerto _ p).mp hp
    · rw [ej_par0 F ((ej_mem F).mp hF)]
      simp [famP, Puerto.esNudo]
    · rw [ej_par1 F ((ej_mem F).mp hF)]
      simp [famP, Puerto.esNudo]

theorem conexo_congr {D D' : Diagrama} (hP : D.Puertos = D'.Puertos) (hpar : D.par = D'.par) :
    D.Conexo ↔ D'.Conexo := by
  unfold Conexo; rw [hP, hpar]

theorem ej_conexo : ejemplo2.Conexo :=
  (conexo_congr ej_puertos ej_par).mpr (doble_conexo _ cubica_RCD)

def e0 : Fin ejemplo2.q := ⟨0, Nat.zero_lt_two⟩
def e1 : Fin ejemplo2.q := ⟨1, Nat.one_lt_two⟩

theorem ej_cub (i : Fin ejemplo2.q) : i = e0 ∨ i = e1 := by
  obtain ⟨i, hi⟩ := i
  have hi' : i < 2 := hi
  interval_cases i
  · left; rfl
  · right; rfl

theorem ej_ecu_mem (F : Fam) (hF : F = .R ∨ F = .C) :
    ecu ejemplo2 F e0 e1 ∈ Submodule.span ℝ ejemplo2.Ecu := by
  apply Submodule.subset_span
  refine ⟨F, e0, e1, ⟨Nat.zero_lt_two, Nat.one_lt_two, ?_, ?_, ?_, ?_, Or.inl ?_⟩, rfl⟩ <;>
    rcases hF with rfl | rfl <;> decide

theorem ej_rango : ejemplo2.rango = 2 :=
  rango_dos _ e0 e1 (by simp [e0, e1, Fin.ext_iff]) ej_cub
    (mismo_de_ecu _ _ _ (Or.inl ⟨ej_ecu_mem _ (Or.inl rfl), ej_ecu_mem _ (Or.inr rfl)⟩))

theorem ej_k : ejemplo2.k = 1 := by
  unfold k
  rw [card_eq_one]
  refine ⟨.sitio 0 .D, ?_⟩
  ext p
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hp, ht, hord⟩
    obtain ⟨F, hF, rfl | rfl⟩ := (ej_puerto p).mp hp <;>
      (simp only [mem_insert, mem_singleton] at hF
       rcases hF with rfl | rfl | rfl <;> simp_all [ejemplo2, Puerto.orden, Fam.codigo])
  · rintro rfl
    refine ⟨(ej_puerto _).mpr ⟨.D, by decide, Or.inl rfl⟩, rfl, ?_⟩
    decide

theorem ej_coste : ejemplo2.coste = 1 := by
  unfold coste
  have hf : ejemplo2.f = 0 := by unfold f; simp [ejemplo2]
  have hx := xb_xd_none (D := ejemplo2) rfl
  rw [ej_rango, hf, ej_k, hx.1]
  simp [ejemplo2]

theorem suma_doble_g (T : Tablero) (g : Fin T.n × Fin T.n → Fin T.n × Fin T.n → ℝ) :
    ∑ pos : Fin 2 → Fin T.n × Fin T.n,
        (∏ i, T.x (pos i).1 (pos i).2) * ((if pos 0 = pos 1 then 1 else 0) * g (pos 0) (pos 1)) =
      ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 * g e e := by
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin T.n × Fin T.n) _
    (fun ab => (T.x ab.1.1 ab.1.2 * T.x ab.2.1 ab.2.2) * ((if ab.1 = ab.2 then 1 else 0) * g ab.1 ab.2))
    (fun pos => by simp [piFinTwoEquiv, Fin.prod_univ_two])]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact sum_congr rfl (fun e _ => by ring)

theorem ej_valor (T : Tablero) : valor T ejemplo2 =
    1 / 2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 * T.d (T.linea .D e) (T.linea .D e) := by
  rw [valor_sin_nudos T _ rfl rfl (fun κ => κ.elim0)]
  have hprim : ejemplo2.primeros = ({.R, .C, .D} : Finset Fam).image (Puerto.sitio 0) :=
    doble_primeros _
  have hprod : ∀ (pos : Fin ejemplo2.q → Fin T.n × Fin T.n),
      ∏ pp ∈ ejemplo2.primeros, ejemplo2.entrada T pos (fun κ => κ.elim0) 0 pp =
        (if pos e0 = pos e1 then 1 else 0) * T.d (T.linea .D (pos e0)) (T.linea .D (pos e1)) := by
    intro pos
    rw [hprim, prod_image (fun F _ G _ h => by cases h; rfl)]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    have hR : ejemplo2.entrada T pos (fun κ => κ.elim0) 0 (.sitio 0 .R) =
        -delta (T.linea .R (pos e0)) (T.linea .R (pos e1)) := by
      simp [entrada, Puerto.esNudo, lineaP, ejemplo2, dobleCerrado, e0, e1]
    have hC : ejemplo2.entrada T pos (fun κ => κ.elim0) 0 (.sitio 0 .C) =
        -delta (T.linea .C (pos e0)) (T.linea .C (pos e1)) := by
      simp [entrada, Puerto.esNudo, lineaP, ejemplo2, dobleCerrado, e0, e1]
    have hD : ejemplo2.entrada T pos (fun κ => κ.elim0) 0 (.sitio 0 .D) =
        T.d (T.linea .D (pos e0)) (T.linea .D (pos e1)) := by
      simp [entrada, Puerto.esNudo, lineaP, ejemplo2, dobleCerrado, e0, e1]
    rw [hR, hC, hD]
    have hRC : delta (T.linea .R (pos e0)) (T.linea .R (pos e1)) *
        delta (T.linea .C (pos e0)) (T.linea .C (pos e1)) = if pos e0 = pos e1 then 1 else 0 := by
      have hdet := casilla_det (n := T.n) {.R, .C, .D} (by decide) (pos e0) (pos e1)
      by_cases h : pos e0 = pos e1
      · simp [delta, h]
      · have h' : ¬ ((pos e0).1 = (pos e1).1 ∧ (pos e0).2 = (pos e1).2) := by
          intro ⟨a, b⟩; exact h (Prod.ext a b)
        simp only [delta, Tablero.linea, idx, Prod.mk.injEq, true_and, Nat.cast_inj,
          Fin.val_inj, if_neg h]
        split_ifs with ha hb <;> simp_all
    calc -delta (T.linea .R (pos e0)) (T.linea .R (pos e1)) *
          (-delta (T.linea .C (pos e0)) (T.linea .C (pos e1)) *
            T.d (T.linea .D (pos e0)) (T.linea .D (pos e1)))
        = (delta (T.linea .R (pos e0)) (T.linea .R (pos e1)) *
            delta (T.linea .C (pos e0)) (T.linea .C (pos e1))) *
            T.d (T.linea .D (pos e0)) (T.linea .D (pos e1)) := by ring
      _ = _ := by rw [hRC]
  have h2 : (ejemplo2.q.factorial : ℝ) = 2 := by
    show ((Nat.factorial 2 : ℕ) : ℝ) = 2
    norm_num [Nat.factorial]
  rw [h2]
  simp_rw [hprod]
  have haux := suma_doble_g T (fun a b => T.d (T.linea .D a) (T.linea .D b))
  calc (1 / 2 : ℝ) * ∑ pos : Fin ejemplo2.q → Fin T.n × Fin T.n,
        (∏ i, T.x (pos i).1 (pos i).2) *
          ((if pos e0 = pos e1 then 1 else 0) * T.d (T.linea .D (pos e0)) (T.linea .D (pos e1)))
      = 1 / 2 * ∑ e : Fin T.n × Fin T.n, (T.x e.1 e.2) ^ 2 * T.d (T.linea .D e) (T.linea .D e) := by
        rw [← haux]; rfl

/-! ## Los enunciados de los dobles cerrados -/

theorem valorDoble : LeyValorDoble := fun T S hS => doble_valor T S hS

/-! ## Controles -/

theorem controlCoste : ControlCoste := by
  refine ⟨ej_valido, ej_conexo, ej_rango, ej_k, ej_coste, ej_valor, ?_⟩
  intro S hS h
  rw [doble_grupos S hS, sum_singleton, doble_k, doble_f, (doble_xb S).1, (doble_xb S).2] at h
  have hb : (dobleCerrado S).b univ = 0 := by
    classical
    unfold b
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro F - ⟨i, -, i', hi', -⟩
    exact hi' (mem_univ _)
  rw [hb, card_univ, Fintype.card_fin] at h
  have hq : (dobleCerrado S).q = 2 := rfl
  rw [hq] at h
  simp [ReinasPF.salidas] at h

end ReinasCoste
