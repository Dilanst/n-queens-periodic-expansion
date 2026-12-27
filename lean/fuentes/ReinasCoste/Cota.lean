import ReinasCoste.Conteo
import ReinasCoste.Final

/-!
# Pruebas: cada diagrama vale O(s^{−j}) y 𝓑_j = O(s^{−j})

Un término de `valor` vale a lo sumo (K/s)^q por las masas, (K/s)^k por el campo y 1/(2s) por la marca, y sólo
es distinto de cero si cada identidad une la misma línea. Entonces la posición cumple las identidades entre
sitios (a lo sumo (K s)^{2q−𝔯} posiciones, por `conteo`) y quedan libres las líneas de los f nudos libres y,
con la marca en un enlace del campo, la de la marca: a lo sumo K·s cada una.
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Condiciones de un término no nulo -/

/-- Las identidades entre sitios se cumplen en la posición. -/
def ct_S (D : Diagrama) {n : ℕ} (pos : Fin D.q → Fin n × Fin n) : Prop :=
  ∀ (F : Fam) (i i' : Fin D.q), D.Unido F i i' →
    idx F ((pos i).1 : ℤ) ((pos i).2 : ℤ) = idx F ((pos i').1 : ℤ) ((pos i').2 : ℤ)

/-- La línea `l` del nudo `κ` es la de cada sitio unido a él por una identidad. -/
def ct_N (D : Diagrama) {n : ℕ} (pos : Fin D.q → Fin n × Fin n) (κ : Fin D.m) (l : ℤ) : Prop :=
  ∀ (i : Fin D.q) (F : Fam) (t : ℕ), F ∈ D.dirs i → D.tipo (.sitio i F) = .identidad →
    D.par (.sitio i F) = .nudo κ t → l = idx F ((pos i).1 : ℤ) ((pos i).2 : ℤ)

/-- Si la marca está en una identidad, su línea es la de su compañero. -/
def ct_M (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ)
    (mu : ℤ) : Prop :=
  D.marca.isSome = true → D.tipo .marca = .identidad → (D.lineaP T pos lam mu (D.par .marca)).2 = mu

/-- Nudo libre de identidades con sitios. -/
def ct_libre (D : Diagrama) (κ : ℕ) : Prop :=
  ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧ D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo κ t

/-! ## Entradas -/

section Entradas

variable (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)

/-- Una identidad entre líneas distintas vale cero. -/
theorem ct_entrada_cero {r : Puerto} (ht : D.tipo r = .identidad)
    (hl : D.lineaP T pos lam mu r ≠ D.lineaP T pos lam mu (D.par r)) :
    D.entrada T pos lam mu r = 0 := by
  unfold entrada
  rw [ht]
  cases r.esNudo <;> cases (D.par r).esNudo <;> simp [delta, hl]

/-- Una identidad vale a lo sumo uno; un par del campo, a lo sumo K/s. -/
theorem ct_entrada_cota {K : ℝ} (hd : ∀ l l', |T.d l l'| ≤ K / T.s) (pp : Puerto) :
    |D.entrada T pos lam mu pp| ≤ if D.tipo pp = .campo then K / T.s else 1 := by
  unfold entrada
  cases D.tipo pp <;> cases pp.esNudo <;> cases (D.par pp).esNudo <;>
    simp only [abs_neg, abs_zero, zero_le_one, reduceCtorEq, if_false, if_true, hd] <;>
    simp [delta] <;> split_ifs <;> simp

end Entradas

/-- Si una identidad une líneas distintas, el producto de las entradas es cero. -/
theorem ct_prod_cero {D : Diagrama} (hv : D.Valido) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) {p : Puerto} (hp : p ∈ D.Puertos) (ht : D.tipo p = .identidad)
    (hl : D.lineaP T pos lam mu p ≠ D.lineaP T pos lam mu (D.par p)) :
    ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp = 0 := by
  obtain ⟨hp', hpp, hne, htt⟩ := v_par hv hp
  by_cases hord : p.orden < (D.par p).orden
  · exact prod_eq_zero (mem_filter.mpr ⟨hp, hord⟩) (ct_entrada_cero D T pos lam mu ht hl)
  · have hlt : (D.par p).orden < (D.par (D.par p)).orden := by
      rw [hpp]
      have : p.orden ≠ (D.par p).orden := fun h => hne (orden_inj h).symm
      omega
    refine prod_eq_zero (mem_filter.mpr ⟨hp', hlt⟩) (ct_entrada_cero D T pos lam mu (by rw [htt, ht]) ?_)
    rw [hpp]
    exact fun h => hl h.symm

/-- El producto de las entradas está acotado por (K/s)^k. -/
theorem ct_prod_entradas (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) {K : ℝ} (hd : ∀ l l', |T.d l l'| ≤ K / T.s) :
    |∏ pp ∈ D.primeros, D.entrada T pos lam mu pp| ≤ (K / T.s) ^ D.k := by
  rw [abs_prod]
  calc ∏ pp ∈ D.primeros, |D.entrada T pos lam mu pp|
      ≤ ∏ pp ∈ D.primeros, (if D.tipo pp = .campo then K / T.s else 1) :=
        prod_le_prod (fun _ _ => abs_nonneg _) (fun pp _ => ct_entrada_cota D T pos lam mu hd pp)
    _ = (K / T.s) ^ D.k := by
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        congr 1
        unfold k primeros
        rw [filter_filter]
        exact congrArg card (filter_congr fun p _ => and_comm)

/-- El producto de las masas está acotado por (K/s)^q. -/
theorem ct_prod_x (T : Tablero) {q : ℕ} (pos : Fin q → Fin T.n × Fin T.n) {K : ℝ}
    (hx : ∀ i j, |T.x i j| ≤ K / T.s) :
    |∏ i, T.x (pos i).1 (pos i).2| ≤ (K / T.s) ^ q := by
  rw [abs_prod]
  calc ∏ i, |T.x (pos i).1 (pos i).2| ≤ ∏ _i : Fin q, K / T.s :=
        prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hx _ _)
    _ = (K / T.s) ^ q := by rw [prod_const, card_univ, Fintype.card_fin]

/-! ## Los términos nulos -/

/-- La línea de un puerto de sitio. -/
theorem ct_linea_sitio (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (j : Fin D.q) (F : Fam) :
    D.lineaP T pos lam mu (.sitio j F) = (F, idx F ((pos j).1 : ℤ) ((pos j).2 : ℤ)) := by
  simp [lineaP, Tablero.linea]

section Nulos

variable {D : Diagrama} (hv : D.Valido) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n)
  (lam : Fin D.m → ℤ) (mu : ℤ)
include hv

/-- Si falla una identidad entre sitios, el término es cero. -/
theorem ct_cero_S (h : ¬ ct_S D pos) : ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp = 0 := by
  simp only [ct_S, not_forall] at h
  obtain ⟨F, i, i', hu, hne⟩ := h
  obtain ⟨hi, hi', hF, hF', ht, ht', hpar⟩ := hu
  have hpi : Puerto.sitio i F ∈ D.Puertos := (sitio_mem D i F).mpr ⟨hi, hF⟩
  have hpi' : Puerto.sitio i' F ∈ D.Puertos := (sitio_mem D i' F).mpr ⟨hi', hF'⟩
  rcases hpar with hd | ⟨κ, t, t', h1, h2⟩
  · apply ct_prod_cero hv T pos lam mu hpi ht
    rw [hd, ct_linea_sitio D T pos lam mu, ct_linea_sitio D T pos lam mu]
    intro he
    exact hne (Prod.ext_iff.mp he).2
  · by_cases e1 : D.lineaP T pos lam mu (.sitio i F) = D.lineaP T pos lam mu (D.par (.sitio i F))
    · by_cases e2 : D.lineaP T pos lam mu (.sitio i' F) = D.lineaP T pos lam mu (D.par (.sitio i' F))
      · exfalso
        rw [h1] at e1
        rw [h2] at e2
        have e3 : D.lineaP T pos lam mu (.nudo κ t) = D.lineaP T pos lam mu (.nudo κ t') := rfl
        rw [ct_linea_sitio D T pos lam mu] at e1 e2
        exact hne (Prod.ext_iff.mp (e1.trans (e3.trans e2.symm))).2
      · exact ct_prod_cero hv T pos lam mu hpi' ht' e2
    · exact ct_prod_cero hv T pos lam mu hpi ht e1

/-- Si la línea de un nudo no es la de un sitio unido a él, el término es cero. -/
theorem ct_cero_N (κ : Fin D.m) (h : ¬ ct_N D pos κ (lam κ)) :
    ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp = 0 := by
  simp only [ct_N, not_forall] at h
  obtain ⟨i, F, t, hF, ht, hpar, hne⟩ := h
  have hpi : Puerto.sitio i F ∈ D.Puertos := (sitio_mem D i F).mpr ⟨i.isLt, hF⟩
  apply ct_prod_cero hv T pos lam mu hpi ht
  rw [hpar, ct_linea_sitio D T pos lam mu]
  intro he
  apply hne
  have h2 := (Prod.ext_iff.mp he).2
  simp only [lineaP, κ.isLt, dif_pos] at h2
  exact h2.symm

/-- Si la marca está en una identidad con otra línea, el término es cero. -/
theorem ct_cero_M (h : ¬ ct_M D T pos lam mu) : ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp = 0 := by
  simp only [ct_M, _root_.not_imp] at h
  obtain ⟨hs, ht, hne⟩ := h
  have hpm : Puerto.marca ∈ D.Puertos := (marca_mem D).mpr hs
  apply ct_prod_cero hv T pos lam mu hpm ht
  intro he
  apply hne
  rw [← he]
  rfl

end Nulos

/-! ## Cota de un término -/

open Classical in
/-- Cota de un término: cero si falla una condición, y si no, las masas, el campo y la marca. -/
theorem ct_termino {D : Diagrama} (hv : D.Valido) {K : ℝ} (T : Tablero) (hT : Acotado K T)
    (hK : 0 ≤ K) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    |(∏ i, T.x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T *
        ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp| ≤
      ((K / T.s) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * (K / T.s) ^ D.k) *
        (if ct_S D pos then 1 else 0) * (∏ κ, if ct_N D pos κ (lam κ) then (1 : ℝ) else 0) *
        (|D.pesoMarca T| * if ct_M D T pos lam mu then 1 else 0) := by
  have hs : 0 < T.s := lt_of_lt_of_le one_pos hT.1
  have hKs : 0 ≤ K / T.s := div_nonneg hK hs.le
  by_cases h : ct_S D pos ∧ (∀ κ, ct_N D pos κ (lam κ)) ∧ ct_M D T pos lam mu
  · obtain ⟨h1, h2, h3⟩ := h
    rw [if_pos h1, if_pos h3, prod_eq_one (fun κ _ => if_pos (h2 κ))]
    rw [abs_mul, abs_mul, abs_mul]
    have hx := ct_prod_x T pos hT.2.2.2.1
    have he := ct_prod_entradas D T pos lam mu hT.2.2.2.2
    calc |∏ i, T.x (pos i).1 (pos i).2| * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * |D.pesoMarca T| *
          |∏ pp ∈ D.primeros, D.entrada T pos lam mu pp|
        ≤ (K / T.s) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * |D.pesoMarca T| *
          (K / T.s) ^ D.k := by
          apply mul_le_mul _ he (abs_nonneg _)
          · exact mul_nonneg (mul_nonneg (pow_nonneg hKs _) (abs_nonneg _)) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  · have h0 : ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp = 0 := by
      simp only [not_and_or, not_forall] at h
      rcases h with h | ⟨κ, h⟩ | h
      · exact ct_cero_S hv T pos lam mu h
      · exact ct_cero_N hv T pos lam mu κ h
      · exact ct_cero_M hv T pos lam mu h
    rw [h0, mul_zero, abs_zero]
    have hi : ∀ P : Prop, 0 ≤ (if P then (1 : ℝ) else 0) := fun P => by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hKs _) (abs_nonneg _))
      (pow_nonneg hKs _)) (hi _)) (prod_nonneg fun _ _ => hi _)) (mul_nonneg (abs_nonneg _) (hi _))

/-! ## Las tres sumas -/

/-- La línea de un puerto que no es la marca no depende de la de la marca. -/
theorem ct_lineaP_mu (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) {p : Puerto} (hp : p ≠ .marca) (mu mu' : ℤ) :
    D.lineaP T pos lam mu p = D.lineaP T pos lam mu' p := by
  cases p with
  | sitio i F => rfl
  | nudo κ t => rfl
  | marca => exact absurd rfl hp

open Classical in
/-- La suma sobre la línea de la marca: uno sin marca, 1/(2s) con la marca en una identidad y a lo sumo
K/2 con la marca en un enlace del campo. -/
theorem ct_suma_mu {D : Diagrama} (hv : D.Valido) {K : ℝ} (hK : 1 ≤ K) (T : Tablero) (hT : Acotado K T)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) :
    ∑ mu ∈ D.lineasMarca T, |D.pesoMarca T| * (if ct_M D T pos lam mu then (1 : ℝ) else 0) ≤
      K * T.s ^ (-(D.xb : ℤ)) := by
  have hs : 0 < T.s := lt_of_lt_of_le one_pos hT.1
  cases hm : D.marca with
  | none =>
    have hx : D.xb = 0 := (xb_xd_none hm).1
    have hM : ct_M D T pos lam 0 := fun h => by rw [hm] at h; exact absurd h (by simp)
    simp only [lineasMarca, pesoMarca, hm, sum_singleton, Option.isSome_none, hx, if_pos hM]
    norm_num
    exact hK
  | some F =>
    have hpm : Puerto.marca ∈ D.Puertos := (marca_mem D).mpr (by rw [hm]; rfl)
    have hne : D.par .marca ≠ .marca := (v_par hv hpm).2.2.1
    have hw : |D.pesoMarca T| = 1 / (2 * T.s) := by
      simp only [pesoMarca, hm, Option.isSome_some, if_true]
      exact abs_of_pos (by positivity)
    simp only [lineasMarca, hm]
    rw [hw]
    by_cases ht : D.tipo .marca = .identidad
    · have hx : D.xb = 1 := by simp [xb, hm, ht]
      set m0 := (D.lineaP T pos lam 0 (D.par .marca)).2 with hm0
      have hle : ∀ mu, (if ct_M D T pos lam mu then (1 : ℝ) else 0) ≤ if m0 = mu then 1 else 0 := by
        intro mu
        by_cases hc : ct_M D T pos lam mu
        · have := hc (by rw [hm]; rfl) ht
          rw [ct_lineaP_mu D T pos lam hne mu 0] at this
          rw [if_pos hc, if_pos this]
        · rw [if_neg hc]
          split_ifs <;> norm_num
      calc ∑ mu ∈ T.lineas F, 1 / (2 * T.s) * (if ct_M D T pos lam mu then (1 : ℝ) else 0)
          ≤ ∑ mu ∈ T.lineas F, 1 / (2 * T.s) * (if m0 = mu then (1 : ℝ) else 0) :=
            sum_le_sum fun mu _ => mul_le_mul_of_nonneg_left (hle mu) (by positivity)
        _ = 1 / (2 * T.s) * (if m0 ∈ T.lineas F then 1 else 0) := by rw [← mul_sum, sum_ite_eq]
        _ ≤ 1 / (2 * T.s) * 1 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (by positivity)
        _ ≤ K * T.s ^ (-(D.xb : ℤ)) := by
            rw [hx, Nat.cast_one, zpow_neg_one, mul_one]
            rw [div_le_iff₀ (by positivity)]
            have : K * T.s⁻¹ * (2 * T.s) = 2 * K := by field_simp; ring
            rw [this]
            linarith
    · have hx : D.xb = 0 := by simp [xb, hm, ht]
      calc ∑ mu ∈ T.lineas F, 1 / (2 * T.s) * (if ct_M D T pos lam mu then (1 : ℝ) else 0)
          ≤ ∑ mu ∈ T.lineas F, 1 / (2 * T.s) :=
            sum_le_sum fun mu _ => by
              have : (if ct_M D T pos lam mu then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
              have h2 : 0 ≤ 1 / (2 * T.s) := by positivity
              nlinarith
        _ = (T.lineas F).card * (1 / (2 * T.s)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (K * T.s) * (1 / (2 * T.s)) := mul_le_mul_of_nonneg_right (hT.2.2.1 F) (by positivity)
        _ ≤ K * T.s ^ (-(D.xb : ℤ)) := by
            rw [hx, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
            have : K * T.s * (1 / (2 * T.s)) = K / 2 := by field_simp; ring
            rw [this]
            linarith

open Classical in
/-- La suma sobre las líneas de los nudos: cada nudo unido a un sitio tiene su línea fijada; cada uno de los
f nudos libres recorre a lo sumo K·s líneas. -/
theorem ct_suma_lam (D : Diagrama) {K : ℝ} (T : Tablero) (hT : Acotado K T)
    (pos : Fin D.q → Fin T.n × Fin T.n) :
    ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)),
      ∏ κ, (if ct_N D pos κ (lam κ) then (1 : ℝ) else 0) ≤ (K * T.s) ^ D.f := by
  have hi : ∀ {P : Prop} {d : Decidable P}, 0 ≤ @ite ℝ P d 1 0 := fun {P d} => by
    split_ifs <;> norm_num
  have hi1 : ∀ {P : Prop} {d : Decidable P}, @ite ℝ P d 1 0 ≤ 1 := fun {P d} => by
    split_ifs <;> norm_num
  rw [← prod_univ_sum (fun κ : Fin D.m => T.lineas (D.fam κ))
    (fun κ l => if ct_N D pos κ l then (1 : ℝ) else 0)]
  calc ∏ κ : Fin D.m, ∑ l ∈ T.lineas (D.fam κ), (if ct_N D pos κ l then (1 : ℝ) else 0)
      ≤ ∏ κ : Fin D.m, (if ct_libre D κ then K * T.s else 1) := by
        apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => hi)
        intro κ _
        split_ifs with hfree
        · calc ∑ l ∈ T.lineas (D.fam κ), (if ct_N D pos κ l then (1 : ℝ) else 0)
              ≤ ∑ l ∈ T.lineas (D.fam κ), (1 : ℝ) := sum_le_sum fun _ _ => hi1
            _ = (T.lineas (D.fam κ)).card := by rw [sum_const, nsmul_eq_mul, mul_one]
            _ ≤ K * T.s := hT.2.2.1 _
        · simp only [ct_libre, not_not] at hfree
          obtain ⟨i, F, t, hiq, hF, ht, hpar⟩ := hfree
          set v := idx F ((pos ⟨i, hiq⟩).1 : ℤ) ((pos ⟨i, hiq⟩).2 : ℤ)
          have hle : ∀ l, (if ct_N D pos κ l then (1 : ℝ) else 0) ≤ if l = v then 1 else 0 := by
            intro l
            by_cases hc : ct_N D pos κ l
            · rw [if_pos hc, if_pos (hc ⟨i, hiq⟩ F t hF ht hpar)]
            · rw [if_neg hc]
              exact hi
          calc ∑ l ∈ T.lineas (D.fam κ), (if ct_N D pos κ l then (1 : ℝ) else 0)
              ≤ ∑ l ∈ T.lineas (D.fam κ), (if l = v then (1 : ℝ) else 0) := sum_le_sum fun l _ => hle l
            _ ≤ 1 := by rw [sum_ite_eq']; exact hi1
    _ = (K * T.s) ^ D.f := by
        rw [Fin.prod_univ_eq_prod_range (fun κ => if ct_libre D κ then K * T.s else 1)]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        congr 1
        unfold f
        congr 1
        ext κ
        simp only [mem_filter, ct_libre]

open Classical in
/-- La suma sobre las posiciones que cumplen las identidades, por `conteo`. -/
theorem ct_suma_pos (D : Diagrama) {K : ℝ} (T : Tablero) (hT : Acotado K T) :
    ∑ pos : Fin D.q → Fin T.n × Fin T.n, (if ct_S D pos then (1 : ℝ) else 0) ≤
      (K * T.s) ^ (2 * D.q - D.rango) := by
  rw [sum_boole]
  calc (((univ : Finset (Fin D.q → Fin T.n × Fin T.n)).filter (ct_S D)).card : ℝ)
      ≤ (T.n : ℝ) ^ (2 * D.q - D.rango) := by
        convert conteo D T.n using 3
        ext pos
        simp only [mem_filter, ct_S]
    _ ≤ (K * T.s) ^ (2 * D.q - D.rango) := pow_le_pow_left₀ (Nat.cast_nonneg _) hT.2.1 _

/-- Una suma triple de términos acotados por productos: se suma por capas. -/
theorem ct_triple {α β γ : Type*} (s1 : Finset α) (s2 : α → Finset β) (s3 : α → β → Finset γ)
    (t : α → β → γ → ℝ) (a : α → ℝ) (b : α → β → ℝ) (c : α → β → γ → ℝ) (A Cp Cl Cm : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x y, 0 ≤ b x y)
    (ht : ∀ x y z, |t x y z| ≤ A * a x * b x y * c x y z)
    (hCm : ∀ x y, ∑ z ∈ s3 x y, c x y z ≤ Cm) (hCl : ∀ x, ∑ y ∈ s2 x, b x y ≤ Cl)
    (hCp : ∑ x ∈ s1, a x ≤ Cp) (hCm0 : 0 ≤ Cm) (hCl0 : 0 ≤ Cl) :
    |∑ x ∈ s1, ∑ y ∈ s2 x, ∑ z ∈ s3 x y, t x y z| ≤ A * Cp * Cl * Cm := by
  calc |∑ x ∈ s1, ∑ y ∈ s2 x, ∑ z ∈ s3 x y, t x y z|
      ≤ ∑ x ∈ s1, ∑ y ∈ s2 x, ∑ z ∈ s3 x y, |t x y z| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ s1, ∑ y ∈ s2 x, (A * a x * b x y) * ∑ z ∈ s3 x y, c x y z := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        rw [mul_sum]
        exact sum_le_sum fun z _ => ht x y z
    _ ≤ ∑ x ∈ s1, ∑ y ∈ s2 x, (A * a x * b x y) * Cm := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hCm x y) (mul_nonneg (mul_nonneg hA (ha x)) (hb x y))
    _ = ∑ x ∈ s1, (A * a x * Cm) * ∑ y ∈ s2 x, b x y := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x ∈ s1, (A * a x * Cm) * Cl := by
        refine sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (hCl x) (mul_nonneg (mul_nonneg hA (ha x)) hCm0)
    _ = (A * Cl * Cm) * ∑ x ∈ s1, a x := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ (A * Cl * Cm) * Cp := mul_le_mul_of_nonneg_left hCp (mul_nonneg (mul_nonneg hA hCl0) hCm0)
    _ = A * Cp * Cl * Cm := by ring

/-- El rango no pasa de 2q. -/
theorem ct_rango_le (D : Diagrama) : D.rango ≤ 2 * D.q := by
  have h := Submodule.finrank_le (Submodule.span ℝ D.Ecu)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hc : Fintype.card D.Coord = 2 * D.q := by
    simp only [Coord, Fintype.card_prod, Fintype.card_fin]
    ring
  unfold Diagrama.rango
  omega

/-! ## Cada diagrama vale O(s^{−j}) -/

open Classical in
/-- Cada diagrama válido y conexo vale O(s^{−j}), con j su coste. -/
theorem cotaValor : LeyCotaValor := by
  intro D hv _ K hK
  set PN := |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| with hPN
  refine ⟨1 / ((D.q.factorial : ℝ) * D.m.factorial) * PN * K ^ D.q * K ^ D.k * K * K ^ D.f *
    K ^ (2 * D.q - D.rango), fun T hT => ?_⟩
  have hs : 0 < T.s := lt_of_lt_of_le one_pos hT.1
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hKs : 0 ≤ K / T.s := div_nonneg hK0 hs.le
  have hKs' : 0 ≤ K * T.s := mul_nonneg hK0 hs.le
  have hfac : 0 < 1 / ((D.q.factorial : ℝ) * D.m.factorial) := by positivity
  have hi : ∀ {P : Prop} {d : Decidable P}, 0 ≤ @ite ℝ P d 1 0 := fun {P d} => by
    split_ifs <;> norm_num
  have key := ct_triple (univ : Finset (Fin D.q → Fin T.n × Fin T.n))
    (fun _ => Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ))) (fun _ _ => D.lineasMarca T)
    (fun pos lam mu => (∏ i, T.x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
      D.pesoMarca T * ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp)
    (fun pos => if ct_S D pos then 1 else 0)
    (fun pos lam => ∏ κ, if ct_N D pos κ (lam κ) then (1 : ℝ) else 0)
    (fun pos lam mu => |D.pesoMarca T| * if ct_M D T pos lam mu then 1 else 0)
    ((K / T.s) ^ D.q * PN * (K / T.s) ^ D.k) ((K * T.s) ^ (2 * D.q - D.rango)) ((K * T.s) ^ D.f)
    (K * T.s ^ (-(D.xb : ℤ)))
    (mul_nonneg (mul_nonneg (pow_nonneg hKs _) (abs_nonneg _)) (pow_nonneg hKs _))
    (fun _ => hi) (fun _ _ => prod_nonneg fun _ _ => hi)
    (fun pos lam mu => ct_termino hv T hT hK0 pos lam mu)
    (fun pos lam => ct_suma_mu hv hK T hT pos lam) (fun pos => ct_suma_lam D T hT pos)
    (ct_suma_pos D T hT) (mul_nonneg hK0 (zpow_nonneg hs.le _)) (pow_nonneg hKs' _)
  unfold valor
  rw [abs_mul, abs_of_pos hfac]
  refine le_trans (mul_le_mul_of_nonneg_left key hfac.le) (le_of_eq ?_)
  have e1 : (K / T.s) ^ D.q = K ^ D.q * T.s ^ (-(D.q : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e2 : (K / T.s) ^ D.k = K ^ D.k * T.s ^ (-(D.k : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e3 : (K * T.s) ^ D.f = K ^ D.f * T.s ^ (D.f : ℤ) := by rw [mul_pow, zpow_natCast]
  have e4 : (K * T.s) ^ (2 * D.q - D.rango) =
      K ^ (2 * D.q - D.rango) * T.s ^ (2 * (D.q : ℤ) - D.rango) := by
    rw [mul_pow, ← zpow_natCast T.s]
    congr 2
    have := ct_rango_le D
    push_cast [this]
    ring
  rw [e1, e2, e3, e4, ← escala D T.s hs.ne']
  ring

/-! ## 𝓑_j = O(s^{−j}) -/

/-- Una suma finita de diagramas válidos y conexos de coste j vale O(s^{−j}). -/
theorem ct_suma_cota {K : ℝ} (hK : 1 ≤ K) (j : ℤ) (s : Finset Diagrama)
    (hs : ∀ D ∈ s, D.Valido ∧ D.Conexo ∧ D.coste = j) :
    ∃ C : ℝ, ∀ T : Tablero, Acotado K T → |∑ D ∈ s, valor T D| ≤ C * T.s ^ (-j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun T _ => by simp⟩
  | @insert D s hD ih =>
    obtain ⟨C1, h1⟩ := ih (fun D' hD' => hs D' (mem_insert_of_mem hD'))
    obtain ⟨hv, hc, hj⟩ := hs D (mem_insert_self D s)
    obtain ⟨C0, h0⟩ := cotaValor D hv hc K hK
    refine ⟨C0 + C1, fun T hT => ?_⟩
    rw [sum_insert hD]
    have h0' := h0 T hT
    rw [hj] at h0'
    calc |valor T D + ∑ D' ∈ s, valor T D'| ≤ |valor T D| + |∑ D' ∈ s, valor T D'| := abs_add _ _
      _ ≤ C0 * T.s ^ (-j) + C1 * T.s ^ (-j) := add_le_add h0' (h1 T hT)
      _ = (C0 + C1) * T.s ^ (-j) := by ring

/-- Un tablero cualquiera, para fijar las sumas finitas. -/
def ct_T0 : Tablero := ⟨0, fun _ => ∅, fun _ _ => 0, fun _ _ => 0, 1⟩

/-- U_j es una suma sobre un conjunto fijo de diagramas de coste j. -/
theorem ct_U_fin (j : ℕ) : ∃ s : Finset Diagrama, (∀ D ∈ s, D.Valido ∧ D.Conexo ∧ D.coste = j) ∧
    ∀ T, U j T = ∑ D ∈ s, valor T D := by
  obtain ⟨s, hs, -⟩ := (sumasFinitas j ct_T0).1
  refine ⟨s, fun D hD => ?_, fun T => ?_⟩
  · obtain ⟨hv, hc, -, hj⟩ := (hs D).mp hD
    exact ⟨hv, hc, hj⟩
  · obtain ⟨s', hs', hU⟩ := (sumasFinitas j T).1
    have : s' = s := by
      ext D
      rw [hs', hs]
    rw [hU, this]

/-- V_j es una suma sobre un conjunto fijo de diagramas de coste j. -/
theorem ct_V_fin (j : ℕ) : ∃ s : Finset Diagrama, (∀ D ∈ s, D.Valido ∧ D.Conexo ∧ D.coste = j) ∧
    ∀ T, V j T = ∑ D ∈ s, valor T D := by
  obtain ⟨s, hs, -⟩ := (sumasFinitas j ct_T0).2
  refine ⟨s, fun D hD => ?_, fun T => ?_⟩
  · obtain ⟨hv, hc, -, hj⟩ := (hs D).mp hD
    exact ⟨hv, hc, hj⟩
  · obtain ⟨s', hs', hV⟩ := (sumasFinitas j T).2
    have : s' = s := by
      ext D
      rw [hs', hs]
    rw [hV, this]

/-- Las partes de una composición de j suman j. -/
theorem ct_comp_suma : ∀ (v j : ℕ), ∀ c ∈ composiciones v j, c.sum = j
  | 0, j, c, hc => by
    simp only [composiciones] at hc
    split_ifs at hc with h
    · rw [List.mem_singleton] at hc
      rw [hc, h]
      rfl
    · simp at hc
  | v + 1, j, c, hc => by
    simp only [composiciones, List.mem_flatMap, List.mem_range, List.mem_map] at hc
    obtain ⟨i, hi, c', hc', rfl⟩ := hc
    have := ct_comp_suma v (j - (i + 1)) c' hc'
    rw [List.sum_cons, this]
    omega

/-- Un producto de V sobre una lista de costes: el producto de las constantes por s^{−Σ}. -/
theorem ct_lista_prod (T : Tablero) (hs : 0 < T.s) (CV : ℕ → ℝ)
    (hV : ∀ i, |V i T| ≤ CV i * T.s ^ (-(i : ℤ))) :
    ∀ c : List ℕ, |(c.map fun i => V i T).prod| ≤ (c.map CV).prod * T.s ^ (-(c.sum : ℤ))
  | [] => by simp
  | a :: c => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [abs_mul]
    have h1 := hV a
    have h2 := ct_lista_prod T hs CV hV c
    have h0 : 0 ≤ CV a * T.s ^ (-(a : ℤ)) := le_trans (abs_nonneg _) h1
    calc |V a T| * |(c.map fun i => V i T).prod|
        ≤ (CV a * T.s ^ (-(a : ℤ))) * ((c.map CV).prod * T.s ^ (-(c.sum : ℤ))) :=
          mul_le_mul h1 h2 (abs_nonneg _) h0
      _ = CV a * (c.map CV).prod * T.s ^ (-((a + c.sum : ℕ) : ℤ)) := by
          rw [show (-((a + c.sum : ℕ) : ℤ)) = -(a : ℤ) + -(c.sum : ℤ) by push_cast; ring,
            zpow_add₀ hs.ne']
          ring

/-- Una suma sobre una lista de términos acotados. -/
theorem ct_lista_suma (L : List (List ℕ)) (f g : List ℕ → ℝ) (x : ℝ) (h : ∀ c ∈ L, |f c| ≤ g c * x) :
    |(L.map f).sum| ≤ (L.map g).sum * x := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |f c + (L.map f).sum| ≤ |f c| + |(L.map f).sum| := abs_add _ _
      _ ≤ g c * x + (L.map g).sum * x :=
          add_le_add (h c List.mem_cons_self) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
      _ = (g c + (L.map g).sum) * x := by ring

/-- lem:cost: 𝓑_j = O(s^{−j}). -/
theorem cotaB : LeyCotaB := by
  intro j K hK
  obtain ⟨sU, hsU, hU⟩ := ct_U_fin j
  obtain ⟨CU, hCU⟩ := ct_suma_cota hK j sU hsU
  have hVex : ∀ i : ℕ, ∃ C : ℝ, ∀ T : Tablero, Acotado K T → |V i T| ≤ C * T.s ^ (-(i : ℤ)) := by
    intro i
    obtain ⟨sV, hsV, hV⟩ := ct_V_fin i
    obtain ⟨C, hC⟩ := ct_suma_cota hK i sV hsV
    exact ⟨C, fun T hT => by rw [hV T]; exact hC T hT⟩
  choose CV hCV using hVex
  refine ⟨CU + ∑ v ∈ Icc 1 j, (1 / (v : ℝ)) * ((composiciones v j).map fun c => (c.map CV).prod).sum,
    fun T hT => ?_⟩
  have hs : 0 < T.s := lt_of_lt_of_le one_pos hT.1
  have hc : ∀ v, ∀ c ∈ composiciones v j,
      |(c.map fun i => V i T).prod| ≤ (c.map CV).prod * T.s ^ (-(j : ℤ)) := by
    intro v c hc
    have := ct_lista_prod T hs CV (fun i => hCV i T hT) c
    rwa [ct_comp_suma v j c hc] at this
  have hv : ∀ v ∈ Icc 1 j, |((-1) ^ (v - 1) / (v : ℝ)) *
      ((composiciones v j).map fun c => (c.map fun i => V i T).prod).sum| ≤
      (1 / (v : ℝ)) * (((composiciones v j).map fun c => (c.map CV).prod).sum * T.s ^ (-(j : ℤ))) := by
    intro v hv
    have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
    have hvpos : (0 : ℝ) < v := by exact_mod_cast hv1
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hvpos]
    exact mul_le_mul_of_nonneg_left (ct_lista_suma _ _ _ _ (hc v)) (by positivity)
  unfold B
  rw [hU T]
  calc |∑ D ∈ sU, valor T D + ∑ v ∈ Icc 1 j, ((-1) ^ (v - 1) / (v : ℝ)) *
        ((composiciones v j).map fun c => (c.map fun i => V i T).prod).sum|
      ≤ |∑ D ∈ sU, valor T D| + ∑ v ∈ Icc 1 j, |((-1) ^ (v - 1) / (v : ℝ)) *
        ((composiciones v j).map fun c => (c.map fun i => V i T).prod).sum| :=
        (abs_add _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ CU * T.s ^ (-(j : ℤ)) + ∑ v ∈ Icc 1 j,
          (1 / (v : ℝ)) * (((composiciones v j).map fun c => (c.map CV).prod).sum * T.s ^ (-(j : ℤ))) :=
        add_le_add (hCU T hT) (sum_le_sum hv)
    _ = (CU + ∑ v ∈ Icc 1 j, (1 / (v : ℝ)) * ((composiciones v j).map fun c => (c.map CV).prod).sum) *
          T.s ^ (-(j : ℤ)) := by
        rw [add_mul, sum_mul]
        congr 1
        exact sum_congr rfl fun v _ => by ring

end ReinasCoste
