import ReinasCoste.RedMeta
import ReinasCoste.CotaMeta
import ReinasCoste.Final

/-!
# Pruebas: cada diagrama como red normalizada (primer paso de L3b)

Se demuestran `LeyRed` y `LeyRedB` con `LeyConteo` como hipótesis.

Para un diagrama D, los índices de la red son las posiciones de los sitios, las líneas de los nudos y la de la
marca que cumplen todas las identidades; fuera de ellos el término de `valor` es cero. Con x = P/n, los pesos
son n^{k + x_b + x_d} por los pesos de nudos y marca y las entradas de los pares, divididos por q! m!; están
acotados porque cada enlace del campo vale a lo sumo K/n y la marca a lo sumo K/(2n). El exponente es
d = 2q − 𝔯 + f + x_d: las posiciones son a lo sumo n^{2q−𝔯} por `LeyConteo`, las líneas de los nudos unidos a
un sitio quedan fijadas, y las de los f nudos libres y la de una marca del campo recorren a lo sumo K·n.

Para 𝓑_j se usa que un producto de redes es una red y que n^j ∏ V_{c_t} = ∏ n^{c_t} V_{c_t}.
-/

namespace ReinasCoste

open Finset Diagrama ReinasExistencia ReinasOperador

/-! ## Álgebra de redes -/

/-- La constante 1 es una red sin casillas. -/
theorem rd_uno (P : ∀ n, Fin n → Fin n → ℝ) : EsRed (∅ : Finset Empty) P (fun _ => 1) := by
  refine ⟨fun _ => Unit, fun _ => univ, 0, fun _ _ k => k.elim, fun _ _ => 1, 1, 1, ?_, ?_, ?_⟩
  · intro n _
    simp [normalizada, red]
  · intro n _ i _
    simp
  · intro n _
    simp

/-- Una red por una constante es una red. -/
theorem rd_smul {β : Type} {s : Finset β} {P : ∀ n, Fin n → Fin n → ℝ} {g : ℕ → ℝ} (c : ℝ)
    (h : EsRed s P g) : EsRed s P (fun n => c * g n) := by
  obtain ⟨ι, S, d, e, w, A, C, hg, hw, hS⟩ := h
  refine ⟨ι, S, d, e, fun n i => c * w n i, |c| * A, C, ?_, ?_, hS⟩
  · intro n hn
    dsimp only
    rw [hg n hn]
    simp only [normalizada, red]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro n hn i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw n hn i hi) (abs_nonneg c)

/-- El producto de dos redes es una red: índices producto y casillas en el tipo suma. -/
theorem rd_mul {β₁ β₂ : Type} {s₁ : Finset β₁} {s₂ : Finset β₂} {P : ∀ n, Fin n → Fin n → ℝ}
    {g₁ g₂ : ℕ → ℝ} (h₁ : EsRed s₁ P g₁) (h₂ : EsRed s₂ P g₂) :
    EsRed (s₁.disjSum s₂) P (fun n => g₁ n * g₂ n) := by
  obtain ⟨ι₁, S₁, d₁, e₁, w₁, A₁, C₁, hg₁, hw₁, hS₁⟩ := h₁
  obtain ⟨ι₂, S₂, d₂, e₂, w₂, A₂, C₂, hg₂, hw₂, hS₂⟩ := h₂
  refine ⟨fun n => ι₁ n × ι₂ n, fun n => S₁ n ×ˢ S₂ n, d₁ + d₂,
    fun n i k => Sum.elim (e₁ n i.1) (e₂ n i.2) k, fun n i => w₁ n i.1 * w₂ n i.2, A₁ * A₂, C₁ * C₂,
    ?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    rw [hg₁ n hn, hg₂ n hn]
    simp only [normalizada, red]
    rw [div_mul_div_comm, pow_add, Finset.sum_mul_sum, Finset.sum_product]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.prod_disj_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  · intro n hn i hi
    rw [Finset.mem_product] at hi
    rw [abs_mul]
    have h1 := hw₁ n hn i.1 hi.1
    have h2 := hw₂ n hn i.2 hi.2
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · intro n hn
    rw [Finset.card_product, Nat.cast_mul, pow_add]
    have h1 := hS₁ n hn
    have h2 := hS₂ n hn
    calc ((S₁ n).card : ℝ) * (S₂ n).card ≤ (C₁ * (n : ℝ) ^ d₁) * (C₂ * (n : ℝ) ^ d₂) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
      _ = C₁ * C₂ * ((n : ℝ) ^ d₁ * (n : ℝ) ^ d₂) := by ring

/-! ## Sumas finitas de redes -/

/-- Una suma finita de redes, cada una con sus propias casillas. -/
def rd_Suma (P : ∀ n, Fin n → Fin n → ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ (γ : Type) (T : Finset γ) (g : γ → ℕ → ℝ), (∀ n, 0 < n → h n = ∑ t ∈ T, g t n) ∧
    ∀ t ∈ T, ∃ (β : Type) (s : Finset β), EsRed s P (g t)

/-- Se cambia la función por otra igual para n > 0. -/
theorem rd_suma_congr {P : ∀ n, Fin n → Fin n → ℝ} {h h' : ℕ → ℝ} (H : rd_Suma P h)
    (he : ∀ n, 0 < n → h n = h' n) : rd_Suma P h' := by
  obtain ⟨γ, T, g, hg, hr⟩ := H
  exact ⟨γ, T, g, fun n hn => (he n hn).symm.trans (hg n hn), hr⟩

/-- Una red es una suma de una sola red. -/
theorem rd_suma_red {β : Type} {s : Finset β} {P : ∀ n, Fin n → Fin n → ℝ} {g : ℕ → ℝ}
    (h : EsRed s P g) : rd_Suma P g :=
  ⟨Unit, univ, fun _ => g, fun n _ => by simp, fun _ _ => ⟨β, s, h⟩⟩

/-- La suma vacía. -/
theorem rd_suma_cero (P : ∀ n, Fin n → Fin n → ℝ) : rd_Suma P (fun _ => 0) :=
  ⟨Empty, ∅, fun _ _ => 0, fun n _ => by simp, fun t _ => t.elim⟩

/-- Suma de dos sumas de redes: se juntan los términos. -/
theorem rd_suma_add {P : ∀ n, Fin n → Fin n → ℝ} {h₁ h₂ : ℕ → ℝ} (H₁ : rd_Suma P h₁)
    (H₂ : rd_Suma P h₂) : rd_Suma P (fun n => h₁ n + h₂ n) := by
  obtain ⟨γ₁, T₁, g₁, hg₁, hr₁⟩ := H₁
  obtain ⟨γ₂, T₂, g₂, hg₂, hr₂⟩ := H₂
  refine ⟨γ₁ ⊕ γ₂, T₁.disjSum T₂, Sum.elim g₁ g₂, fun n hn => ?_, fun t ht => ?_⟩
  · dsimp only
    rw [hg₁ n hn, hg₂ n hn, Finset.sum_disj_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
  · rcases t with t | t
    · exact hr₁ t (Finset.inl_mem_disjSum.1 ht)
    · exact hr₂ t (Finset.inr_mem_disjSum.1 ht)

/-- Producto de dos sumas de redes: se desarrolla en productos de redes. -/
theorem rd_suma_mul {P : ∀ n, Fin n → Fin n → ℝ} {h₁ h₂ : ℕ → ℝ} (H₁ : rd_Suma P h₁)
    (H₂ : rd_Suma P h₂) : rd_Suma P (fun n => h₁ n * h₂ n) := by
  obtain ⟨γ₁, T₁, g₁, hg₁, hr₁⟩ := H₁
  obtain ⟨γ₂, T₂, g₂, hg₂, hr₂⟩ := H₂
  refine ⟨γ₁ × γ₂, T₁ ×ˢ T₂, fun t n => g₁ t.1 n * g₂ t.2 n, fun n hn => ?_, fun t ht => ?_⟩
  · dsimp only
    rw [hg₁ n hn, hg₂ n hn, Finset.sum_mul_sum, Finset.sum_product]
  · rw [Finset.mem_product] at ht
    obtain ⟨β₁, s₁, h₁⟩ := hr₁ _ ht.1
    obtain ⟨β₂, s₂, h₂⟩ := hr₂ _ ht.2
    exact ⟨β₁ ⊕ β₂, s₁.disjSum s₂, rd_mul h₁ h₂⟩

/-- Una suma de redes por una constante. -/
theorem rd_suma_smul {P : ∀ n, Fin n → Fin n → ℝ} {h : ℕ → ℝ} (c : ℝ) (H : rd_Suma P h) :
    rd_Suma P (fun n => c * h n) := by
  obtain ⟨γ, T, g, hg, hr⟩ := H
  refine ⟨γ, T, fun t n => c * g t n, fun n hn => ?_, fun t ht => ?_⟩
  · dsimp only
    rw [hg n hn, Finset.mul_sum]
  · obtain ⟨β, s, hβ⟩ := hr t ht
    exact ⟨β, s, rd_smul c hβ⟩

/-- Suma sobre un conjunto finito. -/
theorem rd_suma_finset {α : Type} (P : ∀ n, Fin n → Fin n → ℝ) (X : Finset α) (H : α → ℕ → ℝ)
    (hH : ∀ x ∈ X, rd_Suma P (H x)) : rd_Suma P (fun n => ∑ x ∈ X, H x n) := by
  classical
  induction X using Finset.induction_on with
  | empty => exact rd_suma_congr (rd_suma_cero P) (fun n _ => by simp)
  | insert a X ha ih =>
    refine rd_suma_congr (rd_suma_add (hH _ (mem_insert_self _ _))
      (ih fun x hx => hH x (mem_insert_of_mem hx))) (fun n _ => ?_)
    rw [Finset.sum_insert ha]

/-- Suma sobre una lista. -/
theorem rd_suma_list {α : Type} (P : ∀ n, Fin n → Fin n → ℝ) (l : List α) (H : α → ℕ → ℝ)
    (hH : ∀ x ∈ l, rd_Suma P (H x)) : rd_Suma P (fun n => (l.map fun x => H x n).sum) := by
  induction l with
  | nil => exact rd_suma_congr (rd_suma_cero P) (fun n _ => by simp)
  | cons a l ih =>
    refine rd_suma_congr (rd_suma_add (hH a List.mem_cons_self)
      (ih fun x hx => hH x (List.mem_cons_of_mem a hx))) (fun n _ => ?_)
    simp

/-- Producto sobre una lista. -/
theorem rd_suma_prod_list {α : Type} (P : ∀ n, Fin n → Fin n → ℝ) (l : List α) (H : α → ℕ → ℝ)
    (hH : ∀ x ∈ l, rd_Suma P (H x)) : rd_Suma P (fun n => (l.map fun x => H x n).prod) := by
  induction l with
  | nil => exact rd_suma_congr (rd_suma_red (rd_uno P)) (fun n _ => by simp)
  | cons a l ih =>
    refine rd_suma_congr (rd_suma_mul (hH a List.mem_cons_self)
      (ih fun x hx => hH x (List.mem_cons_of_mem a hx))) (fun n _ => ?_)
    simp

/-- Una suma finita de redes se indexa con t < N, como en `LeyRedB`. -/
theorem rd_suma_final {P : ∀ n, Fin n → Fin n → ℝ} {h : ℕ → ℝ} (H : rd_Suma P h) :
    ∃ (N : ℕ) (g : ℕ → ℕ → ℝ) (β : ℕ → Type) (s : ∀ t, Finset (β t)),
      (∀ n : ℕ, 0 < n → h n = ∑ t ∈ range N, g t n) ∧ ∀ t < N, EsRed (s t) P (g t) := by
  obtain ⟨γ, T, g, hg, hr⟩ := H
  let eT := T.equivFin
  let g' : ℕ → ℕ → ℝ := fun t n => if ht : t < T.card then g (eT.symm ⟨t, ht⟩).1 n else 0
  have hex : ∀ t, ∃ (β : Type) (s : Finset β), t < T.card → EsRed s P (g' t) := by
    intro t
    by_cases ht : t < T.card
    · obtain ⟨β, s, hβ⟩ := hr _ (eT.symm ⟨t, ht⟩).2
      refine ⟨β, s, fun _ => ?_⟩
      have : g' t = g (eT.symm ⟨t, ht⟩).1 := by
        funext n
        simp only [g', dif_pos ht]
      rw [this]
      exact hβ
    · exact ⟨Empty, ∅, fun h => absurd h ht⟩
  choose β s hs using hex
  refine ⟨T.card, g', β, s, fun n hn => ?_, fun t ht => hs t ht⟩
  rw [hg n hn, Finset.sum_range]
  have : ∀ t : Fin T.card, g' t n = g (eT.symm t).1 n := by
    intro t
    simp only [g', dif_pos t.isLt, Fin.eta]
  simp only [this]
  rw [Equiv.sum_comp eT.symm (fun x => g x.1 n)]
  exact (Finset.sum_coe_sort T (fun x => g x n)).symm

/-! ## Líneas de los puertos -/

section Lineas

variable (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)

/-- La línea del puerto de un sitio. -/
theorem rd_lineaP_sitio {a : ℕ} (ha : a < D.q) (F : Fam) :
    D.lineaP T pos lam mu (.sitio a F) = (F, idx F ((pos ⟨a, ha⟩).1 : ℤ) ((pos ⟨a, ha⟩).2 : ℤ)) := by
  simp [Diagrama.lineaP, ha, Tablero.linea]

/-- La línea de un puerto de nudo: la de su nudo. -/
theorem rd_lineaP_nudo {κ : ℕ} (hκ : κ < D.m) (t : ℕ) :
    D.lineaP T pos lam mu (.nudo κ t) = (D.fam κ, lam ⟨κ, hκ⟩) := by
  simp [Diagrama.lineaP, hκ]

/-- Sólo el puerto de la marca depende de la línea de la marca. -/
theorem rd_lineaP_mu (mu' : ℤ) {p : Puerto} (hp : p ≠ .marca) :
    D.lineaP T pos lam mu p = D.lineaP T pos lam mu' p := by
  cases p with
  | sitio i F => rfl
  | nudo κ t => rfl
  | marca => exact absurd rfl hp

end Lineas

/-- Se cumplen todas las identidades: los dos puertos de cada par de identidad están en la misma línea. -/
def rd_Id (D : Diagrama) (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    Prop :=
  ∀ p ∈ D.Puertos, D.tipo p = .identidad → D.lineaP T pos lam mu p = D.lineaP T pos lam mu (D.par p)

/-- Nudo libre: ningún sitio está unido a él por una identidad. -/
def rd_libre (D : Diagrama) (κ : ℕ) : Prop :=
  ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧ D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo κ t

/-! ## Entradas de los pares -/

section Entradas

variable (D : Diagrama) {T : Tablero} {pos : Fin D.q → Fin T.n × Fin T.n} {lam : Fin D.m → ℤ} {mu : ℤ}

/-- Un par de identidad entre líneas distintas vale cero. -/
theorem rd_entrada_cero {pp : Puerto} (ht : D.tipo pp = .identidad)
    (hne : D.lineaP T pos lam mu pp ≠ D.lineaP T pos lam mu (D.par pp)) :
    D.entrada T pos lam mu pp = 0 := by
  have hd : delta (D.lineaP T pos lam mu pp) (D.lineaP T pos lam mu (D.par pp)) = 0 := by
    simp [delta, hne]
  unfold Diagrama.entrada
  simp only [ht]
  split <;> simp_all

/-- Un par de identidad vale a lo sumo 1. -/
theorem rd_entrada_id {pp : Puerto} (ht : D.tipo pp = .identidad) : |D.entrada T pos lam mu pp| ≤ 1 := by
  have hd : ∀ l l' : Fam × ℤ, |delta l l'| ≤ 1 := by
    intro l l'
    unfold delta
    split_ifs <;> simp
  unfold Diagrama.entrada
  simp only [ht]
  split <;> simp_all

/-- Un enlace del campo vale a lo sumo la cota del campo. -/
theorem rd_entrada_campo {pp : Puerto} (ht : D.tipo pp = .campo) {B : ℝ} (hB : ∀ l l', |T.d l l'| ≤ B) :
    |D.entrada T pos lam mu pp| ≤ B := by
  unfold Diagrama.entrada
  simp only [ht]
  split <;> simp_all

/-- Si falla una identidad, el producto de las entradas es cero. -/
theorem rd_prod_cero (hv : D.Valido) (h : ¬ rd_Id D T pos lam mu) :
    ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp = 0 := by
  unfold rd_Id at h
  push_neg at h
  obtain ⟨p, hp, ht, hne⟩ := h
  obtain ⟨hp', hpp, hne', ht'⟩ := v_par hv hp
  have hord : p.orden ≠ (D.par p).orden := fun h => hne' (orden_inj h).symm
  rcases Nat.lt_or_gt_of_ne hord with hlt | hlt
  · exact Finset.prod_eq_zero (mem_filter.2 ⟨hp, hlt⟩) (rd_entrada_cero D ht hne)
  · refine Finset.prod_eq_zero (i := D.par p) (mem_filter.2 ⟨hp', by rw [hpp]; exact hlt⟩) ?_
    refine rd_entrada_cero D (by rw [ht', ht]) ?_
    rw [hpp]
    exact fun h => hne h.symm

/-- Las entradas: a lo sumo 1 en las identidades y B en los k enlaces del campo. -/
theorem rd_prod_entrada {B : ℝ} (hB : ∀ l l', |T.d l l'| ≤ B) :
    |∏ pp ∈ D.primeros, D.entrada T pos lam mu pp| ≤ B ^ D.k := by
  classical
  rw [Finset.abs_prod]
  calc ∏ pp ∈ D.primeros, |D.entrada T pos lam mu pp|
      ≤ ∏ pp ∈ D.primeros, (if D.tipo pp = .campo then B else 1) := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro pp _
        split_ifs with h
        · exact rd_entrada_campo D h hB
        · exact rd_entrada_id D (by cases h' : D.tipo pp <;> simp_all)
    _ = B ^ D.k := by
        rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
        congr 1
        unfold Diagrama.k Diagrama.primeros
        rw [Finset.filter_filter]
        congr 1
        apply Finset.filter_congr
        intro x _
        exact and_comm

end Entradas

/-! ## Pesos de nudos y marca -/

/-- Un nudo pesa a lo sumo 1. -/
theorem rd_pesoNudo (l : ℕ) : |pesoNudo l| ≤ 1 := by
  unfold pesoNudo
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, Nat.abs_cast,
    div_le_one (by positivity)]
  exact_mod_cast Nat.factorial_le (Nat.sub_le l 1)

/-- Con n ≤ K·s, la marca pesa a lo sumo K/(2n), y n^{x_b + x_d} la compensa. -/
theorem rd_pesoMarca (D : Diagrama) (T : Tablero) {K : ℝ} (hK : 1 ≤ K) (hn : 0 < T.n)
    (hs : (T.n : ℝ) ≤ K * T.s) : (T.n : ℝ) ^ (D.xb + D.xd) * |D.pesoMarca T| ≤ K := by
  have hx := xb_xd D
  unfold Diagrama.pesoMarca
  split_ifs with hm
  · have h1 : D.xb + D.xd = 1 := by rw [if_pos hm] at hx; omega
    have hn' : (0 : ℝ) < T.n := by exact_mod_cast hn
    have hs0 : 0 < T.s := by
      by_contra h0
      push_neg at h0
      have : K * T.s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
      linarith
    rw [h1, pow_one, abs_of_pos (by positivity), mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : D.xb + D.xd = 0 := by rw [if_neg hm] at hx; omega
    rw [h1, pow_zero, abs_one, one_mul]
    exact hK

/-- El rango de las identidades es a lo sumo 2q. -/
theorem rd_rango_le (D : Diagrama) : D.rango ≤ 2 * D.q := by
  unfold Diagrama.rango
  calc Module.finrank ℝ (Submodule.span ℝ D.Ecu) ≤ Module.finrank ℝ (D.Coord → ℝ) :=
        Submodule.finrank_le _
    _ = 2 * D.q := by
      rw [Module.finrank_fintype_fun_eq_card]
      simp [Diagrama.Coord, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-! ## Las identidades fijan las líneas -/

section Identidades

variable {D : Diagrama} {T : Tablero} {pos : Fin D.q → Fin T.n × Fin T.n}

/-- Las posiciones que cumplen las identidades cumplen las ecuaciones de `LeyConteo`. -/
theorem rd_conteo {lam : Fin D.m → ℤ} {mu : ℤ} (h : rd_Id D T pos lam mu) (F : Fam) (a b : Fin D.q)
    (hu : D.Unido F a b) :
    idx F ((pos a).1 : ℤ) ((pos a).2 : ℤ) = idx F ((pos b).1 : ℤ) ((pos b).2 : ℤ) := by
  obtain ⟨ha, hb, hFa, hFb, hta, htb, hp⟩ := hu
  have h1 := h _ ((sitio_mem D a F).2 ⟨ha, hFa⟩) hta
  have h2 := h _ ((sitio_mem D b F).2 ⟨hb, hFb⟩) htb
  rw [rd_lineaP_sitio D T pos lam mu ha] at h1
  rw [rd_lineaP_sitio D T pos lam mu hb] at h2
  rcases hp with hp | ⟨κ, t, t', h1', h2'⟩
  · rw [hp, rd_lineaP_sitio D T pos lam mu hb] at h1
    simpa using h1
  · rw [h1'] at h1
    rw [h2'] at h2
    have h3 : D.lineaP T pos lam mu (.nudo κ t) = D.lineaP T pos lam mu (.nudo κ t') := rfl
    have := h1.trans (h3.trans h2.symm)
    simpa using this

/-- Las líneas de los nudos unidos a un sitio quedan fijadas por las posiciones. -/
theorem rd_lam_eq {lam lam' : Fin D.m → ℤ} {mu mu' : ℤ} (h : rd_Id D T pos lam mu)
    (h' : rd_Id D T pos lam' mu') (hl : ∀ κ : Fin D.m, rd_libre D κ → lam κ = lam' κ) : lam = lam' := by
  funext κ
  by_cases hκ : rd_libre D κ
  · exact hl κ hκ
  · unfold rd_libre at hκ
    rw [not_not] at hκ
    obtain ⟨a, F, t, ha, hF, ht, hp⟩ := hκ
    have h1 := h _ ((sitio_mem D a F).2 ⟨ha, hF⟩) ht
    have h2 := h' _ ((sitio_mem D a F).2 ⟨ha, hF⟩) ht
    rw [hp, rd_lineaP_nudo D T pos lam mu κ.isLt, rd_lineaP_sitio D T pos lam mu ha] at h1
    rw [hp, rd_lineaP_nudo D T pos lam' mu' κ.isLt, rd_lineaP_sitio D T pos lam' mu' ha] at h2
    have e1 := (Prod.mk.inj h1).2
    have e2 := (Prod.mk.inj h2).2
    simp only [Fin.eta] at e1 e2
    rw [← e1, ← e2]

/-- Una marca en una identidad queda fijada por su compañero. -/
theorem rd_mu_eq (hv : D.Valido) {lam : Fin D.m → ℤ} {mu mu' : ℤ} (h : rd_Id D T pos lam mu)
    (h' : rd_Id D T pos lam mu') (hs : D.marca.isSome = true) (ht : D.tipo .marca = .identidad) :
    mu = mu' := by
  have hm : Puerto.marca ∈ D.Puertos := (marca_mem D).2 hs
  have h1 := h _ hm ht
  have h2 := h' _ hm ht
  have hne : D.par .marca ≠ .marca := (v_par hv hm).2.2.1
  rw [rd_lineaP_mu D T pos lam mu' mu hne] at h2
  have h3 := h1.trans h2.symm
  exact (Prod.mk.inj h3).2

end Identidades

/-- f cuenta los nudos libres. -/
theorem rd_f (D : Diagrama) [DecidablePred (rd_libre D)] : ((range D.m).filter (rd_libre D)).card = D.f := by
  rw [cb_f]
  unfold cb_libres
  congr 1
  ext κ
  simp only [mem_filter, rd_libre]

open Classical in
/-- El recuento: los índices que cumplen las identidades son a lo sumo n^{2q−𝔯} (K n)^{f + x_d}. -/
theorem rd_card (hc : LeyConteo) {D : Diagrama} (hv : D.Valido) (T : Tablero) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ F, ((T.lineas F).card : ℝ) ≤ K * T.n)
    (S : Finset ((Fin D.q → Fin T.n × Fin T.n) × (Fin D.m → ℤ) × ℤ))
    (hS : ∀ i ∈ S, i.2.1 ∈ Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)) ∧
      i.2.2 ∈ D.lineasMarca T ∧ rd_Id D T i.1 i.2.1 i.2.2) :
    (S.card : ℝ) ≤ (T.n : ℝ) ^ (2 * D.q - D.rango) * (K * T.n) ^ (D.f + D.xd) := by
  obtain ⟨Pos, hPos, hPc⟩ : ∃ Pos : Finset (Fin D.q → Fin T.n × Fin T.n),
      (∀ pos, pos ∈ Pos ↔ ∀ (F : Fam) (i i' : Fin D.q), D.Unido F i i' →
        idx F ((pos i).1 : ℤ) ((pos i).2 : ℤ) = idx F ((pos i').1 : ℤ) ((pos i').2 : ℤ)) ∧
      (Pos.card : ℝ) ≤ (T.n : ℝ) ^ (2 * D.q - D.rango) :=
    ⟨_, fun pos => by simp only [Finset.mem_filter, Finset.mem_univ, true_and], hc D T.n⟩
  let Λ : Finset (Fin D.m → ℤ) :=
    Fintype.piFinset fun κ : Fin D.m => if rd_libre D κ then T.lineas (D.fam κ) else {0}
  let M : Finset ℤ :=
    if D.marca.isSome = true ∧ D.tipo .marca = .campo then D.lineasMarca T else {0}
  let φ : (Fin D.q → Fin T.n × Fin T.n) × (Fin D.m → ℤ) × ℤ →
      (Fin D.q → Fin T.n × Fin T.n) × (Fin D.m → ℤ) × ℤ :=
    fun i => (i.1, fun κ => if rd_libre D κ then i.2.1 κ else 0,
      if D.marca.isSome = true ∧ D.tipo .marca = .campo then i.2.2 else 0)
  have hmaps : ∀ i ∈ S, φ i ∈ Pos ×ˢ Λ ×ˢ M := by
    intro i hi
    obtain ⟨hl, hmu, hid⟩ := hS i hi
    simp only [φ, mem_product]
    refine ⟨(hPos _).2 (rd_conteo hid), ?_, ?_⟩
    · simp only [Λ]
      rw [Fintype.mem_piFinset] at hl ⊢
      intro κ
      split_ifs
      · exact hl κ
      · exact mem_singleton_self 0
    · simp only [M]
      split_ifs
      · exact hmu
      · exact mem_singleton_self 0
  have hinj : Set.InjOn φ S := by
    rintro ⟨pos, lam, mu⟩ hi ⟨pos', lam', mu'⟩ hi' he
    obtain ⟨hl, hmu, hid⟩ := hS _ hi
    obtain ⟨hl', hmu', hid'⟩ := hS _ hi'
    simp only [φ, Prod.mk.injEq] at he
    obtain ⟨rfl, he2, he3⟩ := he
    have hlam : lam = lam' := rd_lam_eq hid hid' (fun κ hκ => by
      have := congrFun he2 κ
      simpa [hκ] using this)
    subst hlam
    have hmu_eq : mu = mu' := by
      rcases hmk : D.marca with _ | G
      · have h0 : D.lineasMarca T = {0} := by simp [Diagrama.lineasMarca, hmk]
        rw [h0, mem_singleton] at hmu hmu'
        exact hmu.trans hmu'.symm
      · have hs : D.marca.isSome = true := by rw [hmk]; rfl
        rcases htm : D.tipo .marca with _ | _
        · exact rd_mu_eq hv hid hid' hs htm
        · have hcm : D.marca.isSome = true ∧ D.tipo .marca = .campo := ⟨hs, htm⟩
          simpa [hcm] using he3
    rw [hmu_eq]
  have h1 := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [card_product, card_product] at h1
  have hKn : (0 : ℝ) ≤ K * T.n := mul_nonneg hK0 (Nat.cast_nonneg _)
  have hΛ : (Λ.card : ℝ) ≤ (K * T.n) ^ D.f := by
    simp only [Λ]
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ κ : Fin D.m, (((if rd_libre D κ then T.lineas (D.fam κ) else {0}) : Finset ℤ).card : ℝ)
        ≤ ∏ κ : Fin D.m, (if rd_libre D κ then K * (T.n : ℝ) else 1) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          intro κ _
          split_ifs
          · exact hK _
          · simp
      _ = (K * T.n) ^ D.f := by
          rw [Fin.prod_univ_eq_prod_range (fun κ => if rd_libre D κ then K * (T.n : ℝ) else 1) D.m,
            Finset.prod_ite, prod_const, prod_const_one, mul_one, rd_f]
  have hM : (M.card : ℝ) ≤ (K * T.n) ^ D.xd := by
    simp only [M, Diagrama.xd]
    by_cases h : D.marca.isSome = true ∧ D.tipo .marca = .campo
    · rw [if_pos h, if_pos h, pow_one]
      obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 h.1
      have : D.lineasMarca T = T.lineas G := by simp [Diagrama.lineasMarca, hG]
      rw [this]
      exact hK G
    · rw [if_neg h, if_neg h]
      simp
  calc (S.card : ℝ) ≤ ((Pos.card * (Λ.card * M.card) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (Pos.card : ℝ) * ((Λ.card : ℝ) * M.card) := by push_cast; ring
    _ ≤ (T.n : ℝ) ^ (2 * D.q - D.rango) * ((K * T.n) ^ D.f * (K * T.n) ^ D.xd) := by
        apply mul_le_mul hPc (mul_le_mul hΛ hM (by positivity) (pow_nonneg hKn _)) (by positivity)
          (by positivity)
    _ = (T.n : ℝ) ^ (2 * D.q - D.rango) * (K * T.n) ^ (D.f + D.xd) := by rw [pow_add]

/-! ## Cada diagrama es una red normalizada -/

/-- La división de una suma. -/
theorem rd_sum_div {α : Type} (s : Finset α) (f : α → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- La suma sobre el producto de tres conjuntos es la suma triple de `valor`. -/
theorem rd_suma_triple {A B C : Type} (X : Finset A) (Y : Finset B) (Z : Finset C) (F : A × B × C → ℝ) :
    ∑ i ∈ X ×ˢ Y ×ˢ Z, F i = ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, F (a, b, c) := by
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product]

/-- La cuenta de potencias: n^j / n^q = n^e / n^d si j + d = q + e. -/
theorem rd_pot {x : ℝ} (hx : x ≠ 0) {j d q e : ℕ} (h : j + d = q + e) :
    x ^ j / x ^ q = x ^ e / x ^ d := by
  rw [div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx), ← pow_add, ← pow_add, h, add_comm]

/-- `LeyRed` con `LeyConteo` como hipótesis. -/
theorem redCond (hc : LeyConteo) : LeyRed := by
  intro D hv hcx K L P dd σ hF
  classical
  obtain ⟨hK, hF'⟩ := hF
  have hK0 : (0 : ℝ) ≤ K := le_trans zero_le_one hK
  obtain ⟨J, hJ⟩ : ∃ J, D.coste.toNat = J := ⟨_, rfl⟩
  have hjd : J + (2 * D.q - D.rango + D.f + D.xd) = D.q + (D.k + D.xb + D.xd) := by
    have h0 := (costeCeroFinal D hv hcx).1
    have h1 : (J : ℤ) = D.coste := by rw [← hJ]; exact Int.toNat_of_nonneg h0
    have h2 : D.coste = (D.rango : ℤ) - D.q - D.f + D.k + D.xb := rfl
    have hr := rd_rango_le D
    omega
  rw [hJ]
  refine ⟨fun n => (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ,
    fun n => (univ ×ˢ (Fintype.piFinset fun κ : Fin D.m => L n (D.fam κ)) ×ˢ
      D.lineasMarca (tableroDe n (L n) (P n) (dd n) (σ n))).filter
      (fun i => rd_Id D (tableroDe n (L n) (P n) (dd n) (σ n)) i.1 i.2.1 i.2.2),
    2 * D.q - D.rango + D.f + D.xd, fun n i k => i.1 k,
    fun n i => (n : ℝ) ^ (D.k + D.xb + D.xd) *
      ((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca (tableroDe n (L n) (P n) (dd n) (σ n)) *
        ∏ pp ∈ D.primeros, D.entrada (tableroDe n (L n) (P n) (dd n) (σ n)) i.1 i.2.1 i.2.2 pp) /
      ((D.q.factorial : ℝ) * D.m.factorial),
    K ^ (D.k + 1), K ^ (D.f + D.xd), ?_, ?_, ?_⟩
  · -- la ecuación
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [normalizada, red]
    set T := tableroDe n (L n) (P n) (dd n) (σ n) with hT
    have key : ∀ X a b c : ℝ, (n : ℝ) ^ J * (1 / ((D.q.factorial : ℝ) * D.m.factorial)) *
        (X / (n : ℝ) ^ D.q * a * b * c) = (n : ℝ) ^ (D.k + D.xb + D.xd) * (a * b * c) /
          ((D.q.factorial : ℝ) * D.m.factorial) * X / (n : ℝ) ^ (2 * D.q - D.rango + D.f + D.xd) := by
      intro X a b c
      have h2 := rd_pot hn' hjd
      calc _ = ((n : ℝ) ^ J / (n : ℝ) ^ D.q) * (X * (a * b * c) / ((D.q.factorial : ℝ) * D.m.factorial)) := by
            ring
        _ = ((n : ℝ) ^ (D.k + D.xb + D.xd) / (n : ℝ) ^ (2 * D.q - D.rango + D.f + D.xd)) *
              (X * (a * b * c) / ((D.q.factorial : ℝ) * D.m.factorial)) := by rw [h2]
        _ = _ := by ring
    rw [Finset.sum_filter_of_ne, rd_suma_triple]
    · unfold valor
      rw [← mul_assoc, Finset.mul_sum]
      simp_rw [Finset.mul_sum, rd_sum_div]
      apply Finset.sum_congr rfl
      intro pos _
      apply Finset.sum_congr rfl
      intro lam _
      apply Finset.sum_congr rfl
      intro mu _
      have hx : ∏ i, T.x (pos i).1 (pos i).2 = (∏ i, P n (pos i).1 (pos i).2) / (n : ℝ) ^ D.q := by
        simp only [T, tableroDe]
        rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [hx]
      exact key _ _ _ _
    · intro i _ hne
      by_contra hid
      apply hne
      rw [rd_prod_cero D hv hid]
      simp
  · -- los pesos
    intro n hn i _
    set T := tableroDe n (L n) (P n) (dd n) (σ n) with hT
    obtain ⟨hσ, hLc, hdd⟩ := hF' n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hE : |∏ pp ∈ D.primeros, D.entrada T i.1 i.2.1 i.2.2 pp| ≤ (K / n) ^ D.k :=
      rd_prod_entrada D hdd
    have hM : (n : ℝ) ^ (D.xb + D.xd) * |D.pesoMarca T| ≤ K := rd_pesoMarca D T hK hn hσ
    have hN : |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun κ _ => rd_pesoNudo _)
    have hfact : (1 : ℝ) ≤ (D.q.factorial : ℝ) * D.m.factorial := by
      have : 1 ≤ D.q.factorial * D.m.factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact_mod_cast this
    have hEk : (n : ℝ) ^ D.k * |∏ pp ∈ D.primeros, D.entrada T i.1 i.2.1 i.2.2 pp| ≤ K ^ D.k := by
      calc (n : ℝ) ^ D.k * |∏ pp ∈ D.primeros, D.entrada T i.1 i.2.1 i.2.2 pp|
          ≤ (n : ℝ) ^ D.k * (K / n) ^ D.k := mul_le_mul_of_nonneg_left hE (by positivity)
        _ = K ^ D.k := by rw [← mul_pow, mul_div_cancel₀ _ hn'.ne']
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (D.q.factorial : ℝ) * D.m.factorial),
      div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (n : ℝ) ^ (D.k + D.xb + D.xd) * (|∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * |D.pesoMarca T| *
          |∏ pp ∈ D.primeros, D.entrada T i.1 i.2.1 i.2.2 pp|)
        = ((n : ℝ) ^ D.k * |∏ pp ∈ D.primeros, D.entrada T i.1 i.2.1 i.2.2 pp|) *
          ((n : ℝ) ^ (D.xb + D.xd) * |D.pesoMarca T|) * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| := by
          ring
      _ ≤ K ^ D.k * K * 1 := by
          apply mul_le_mul (mul_le_mul hEk hM (by positivity) (pow_nonneg hK0 _)) hN (abs_nonneg _)
            (mul_nonneg (pow_nonneg hK0 _) hK0)
      _ ≤ K ^ (D.k + 1) * ((D.q.factorial : ℝ) * D.m.factorial) := by
          rw [mul_one, ← pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hK0 _) hfact
  · -- el tamaño
    intro n hn
    set T := tableroDe n (L n) (P n) (dd n) (σ n) with hT
    obtain ⟨hσ, hLc, hdd⟩ := hF' n hn
    refine le_trans (rd_card hc hv T hK0 hLc _ ?_) (le_of_eq ?_)
    · intro i hi
      rw [mem_filter, mem_product, mem_product] at hi
      exact ⟨hi.1.2.1, hi.1.2.2, hi.2⟩
    · show (n : ℝ) ^ (2 * D.q - D.rango) * (K * n) ^ (D.f + D.xd) = _
      rw [mul_pow, pow_add (n : ℝ) (2 * D.q - D.rango + D.f), pow_add (n : ℝ) (2 * D.q - D.rango),
        pow_add K, pow_add (n : ℝ) D.f]
      ring

/-! ## 𝓑_j como suma finita de redes -/

/-- Las composiciones de j suman j. -/
theorem rd_comp_sum : ∀ (v j : ℕ), ∀ c ∈ composiciones v j, c.sum = j
  | 0, j, c, hc => by
      simp only [composiciones] at hc
      split_ifs at hc with h
      · simp only [List.mem_singleton] at hc
        subst hc
        simp [h]
      · simp at hc
  | v + 1, j, c, hc => by
      simp only [composiciones, List.mem_flatMap, List.mem_range, List.mem_map] at hc
      obtain ⟨i, hi, c', hc', rfl⟩ := hc
      have := rd_comp_sum v (j - (i + 1)) c' hc'
      simp only [List.sum_cons, this]
      omega

/-- n^{Σ c} ∏ f(c_t) = ∏ n^{c_t} f(c_t). -/
theorem rd_pow_prod (x : ℝ) (f : ℕ → ℝ) : ∀ c : List ℕ,
    x ^ c.sum * (c.map f).prod = (c.map fun i => x ^ i * f i).prod
  | [] => by simp
  | a :: c => by
      simp only [List.sum_cons, List.map_cons, List.prod_cons, pow_add]
      rw [← rd_pow_prod x f c]
      ring

/-- U_j es la suma de `valor` sobre un conjunto finito de diagramas que no depende del tablero. -/
theorem rd_U (j : ℕ) : ∃ s : Finset Diagrama,
    (∀ D, D ∈ s ↔ D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = j) ∧
      ∀ T, U j T = ∑ D ∈ s, valor T D := by
  obtain ⟨s, hs, -⟩ := (sumasFinitas j ⟨0, fun _ => ∅, fun _ _ => 0, fun _ _ => 0, 1⟩).1
  refine ⟨s, hs, fun T => ?_⟩
  obtain ⟨s', hs', hU⟩ := (sumasFinitas j T).1
  have : s' = s := Finset.ext fun D => (hs' D).trans (hs D).symm
  rw [hU, this]

/-- Lo mismo para V_j. -/
theorem rd_V (j : ℕ) : ∃ s : Finset Diagrama,
    (∀ D, D ∈ s ↔ D.Valido ∧ D.Conexo ∧ D.marca ≠ none ∧ D.coste = j) ∧
      ∀ T, V j T = ∑ D ∈ s, valor T D := by
  obtain ⟨s, hs, -⟩ := (sumasFinitas j ⟨0, fun _ => ∅, fun _ _ => 0, fun _ _ => 0, 1⟩).2
  refine ⟨s, hs, fun T => ?_⟩
  obtain ⟨s', hs', hV⟩ := (sumasFinitas j T).2
  have : s' = s := Finset.ext fun D => (hs' D).trans (hs D).symm
  rw [hV, this]

/-- `LeyRedB` con `LeyConteo` como hipótesis. -/
theorem redBCond (hc : LeyConteo) : LeyRedB := by
  intro j _ K L P dd σ hF
  apply rd_suma_final
  have hD : ∀ (i : ℕ) (D : Diagrama), D.Valido → D.Conexo → D.coste = i →
      rd_Suma P (fun n => (n : ℝ) ^ i * valor (tableroDe n (L n) (P n) (dd n) (σ n)) D) := by
    intro i D hv hcx hco
    have h := redCond hc D hv hcx K L P dd σ hF
    have hi : D.coste.toNat = i := by rw [hco]; rfl
    rw [hi] at h
    exact rd_suma_red h
  have hU : rd_Suma P (fun n => (n : ℝ) ^ j * U j (tableroDe n (L n) (P n) (dd n) (σ n))) := by
    obtain ⟨s, hs, hsU⟩ := rd_U j
    refine rd_suma_congr (rd_suma_finset P s _ fun D hD' =>
      hD j D ((hs D).1 hD').1 ((hs D).1 hD').2.1 ((hs D).1 hD').2.2.2) (fun n _ => ?_)
    dsimp only
    rw [hsU, Finset.mul_sum]
  have hV : ∀ i, rd_Suma P (fun n => (n : ℝ) ^ i * V i (tableroDe n (L n) (P n) (dd n) (σ n))) := by
    intro i
    obtain ⟨s, hs, hsV⟩ := rd_V i
    refine rd_suma_congr (rd_suma_finset P s _ fun D hD' =>
      hD i D ((hs D).1 hD').1 ((hs D).1 hD').2.1 ((hs D).1 hD').2.2.2) (fun n _ => ?_)
    dsimp only
    rw [hsV, Finset.mul_sum]
  refine rd_suma_congr (rd_suma_add hU (rd_suma_finset P (Icc 1 j) _ fun v _ =>
    rd_suma_smul ((-1) ^ (v - 1) / (v : ℝ)) (rd_suma_list P (composiciones v j) _ fun c _ =>
      rd_suma_prod_list P c _ fun i _ => hV i))) (fun n _ => ?_)
  dsimp only
  symm
  unfold B
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_left_comm, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro c hc
  rw [← rd_comp_sum v j c hc, rd_pow_prod]

end ReinasCoste
