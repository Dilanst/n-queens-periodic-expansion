import ReinasRedes.RedesMeta

/-!
# Pruebas de las redes de casillas de coste uno

Las cuatro identidades se cierran con `omega` y testigos explícitos; los dominios y las casillas leídas, con
lemas de lectura de cada red; la escala, desplegando `normalizada` y `red`; los controles, con `decide`.
-/

namespace ReinasRedes
open Finset ReinasExistencia ReinasOperador

theorem una : LeyUna := by
  intro r₁ c₁ r₂ c₂ r₃ c₃
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨r₁, c₁, rfl, rfl, by omega, by omega, by omega, by omega⟩
  · rintro ⟨a, x, h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem doble : LeyDoble := by
  intro α β hαβ r₁ c₁ r₂ c₂ r₃ c₃ r₄ c₄
  rcases hαβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨r₁, c₁, c₁ - c₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨a, x, h, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨r₁, c₁, r₃ - r₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨a, x, h, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨r₁, c₁, r₁ - r₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨a, x, h, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨r₁, c₁, r₃ - r₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨a, x, h, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem cuadrado : LeyCuadrado := by
  intro r₁ c₁ r₂ c₂ r₃ c₃ r₄ c₄
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨r₁, c₁, r₃ - r₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨a, x, h, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem rombo : LeyRombo := by
  intro r₁ c₁ r₂ c₂ r₃ c₃ r₄ c₄
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨r₁, c₁, r₁ - r₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨a, x, h, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma mem_cuadrado {n : ℕ} {y : Fin n × Fin n × Fin n} :
    y ∈ indicesCuadrado n ↔ (y.1 : ℕ) ≤ y.2.1 + y.2.2 ∧ (y.2.1 : ℕ) + y.2.2 < n + y.1 := by
  simp [indicesCuadrado]

theorem dominioCuadrado : LeyDominioCuadrado := by
  intro n a x h
  constructor
  · rintro ⟨ha0, ha1, hx0, hx1, hb0, hb1, hy0, hy1⟩
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    obtain ⟨b', hb⟩ := Int.eq_ofNat_of_zero_le hb0
    refine ⟨(⟨a', by omega⟩, ⟨x', by omega⟩, ⟨b', by omega⟩), ?_, rfl, rfl, by simp; omega⟩
    rw [mem_cuadrado]
    simp only
    omega
  · rintro ⟨y, hy, h1, h2, h3⟩
    rw [mem_cuadrado] at hy
    have := y.1.isLt; have := y.2.1.isLt; have := y.2.2.isLt
    omega

lemma casCuad0 {n : ℕ} (y : Fin n × Fin n × Fin n) : casillaCuadrado n y 0 = (y.1, y.2.1) := by
  simp only [casillaCuadrado]; rw [if_pos (by decide)]

lemma casCuad1 {n : ℕ} (y : Fin n × Fin n × Fin n) :
    casillaCuadrado n y 1 = (y.1, columnaOpuesta n y) := by
  simp only [casillaCuadrado]; rw [if_neg (by decide), if_pos (by decide)]

lemma casCuad2 {n : ℕ} (y : Fin n × Fin n × Fin n) : casillaCuadrado n y 2 = (y.2.2, y.2.1) := by
  simp only [casillaCuadrado]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]

lemma casCuad3 {n : ℕ} (y : Fin n × Fin n × Fin n) :
    casillaCuadrado n y 3 = (y.2.2, columnaOpuesta n y) := by
  simp only [casillaCuadrado]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]

lemma colOp {n : ℕ} (y : Fin n × Fin n × Fin n)
    (hy : (y.1 : ℕ) ≤ y.2.1 + y.2.2 ∧ (y.2.1 : ℕ) + y.2.2 < n + y.1) :
    ((columnaOpuesta n y : Fin n) : ℕ) = y.2.1 + y.2.2 - y.1 := by
  simp [columnaOpuesta, dif_pos hy]

theorem esquinasCuadrado : LeyEsquinasCuadrado := by
  intro n y hy
  rw [mem_cuadrado] at hy
  have hc := colOp y hy
  dsimp only
  rw [casCuad0, casCuad1, casCuad2, casCuad3]
  dsimp only
  rw [hc]
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩ <;> omega

lemma mem_rombo {n : ℕ} {y : Fin n × Fin n × Fin n} :
    y ∈ indicesRombo n ↔ (y.1 : ℕ) % 2 = (y.2.2 : ℕ) % 2 ∧ semi y ≤ y.2.1 ∧ (y.2.1 : ℕ) + semi y < n := by
  simp [indicesRombo]

lemma semi_eq {n : ℕ} (y : Fin n × Fin n × Fin n) :
    semi y = (if (y.1 : ℕ) ≤ y.2.2 then ((y.2.2 : ℕ) - y.1) / 2 else ((y.1 : ℕ) - y.2.2) / 2) := by
  unfold semi
  split_ifs with h
  · rw [max_eq_right h, min_eq_left h]
  · rw [max_eq_left (by omega), min_eq_right (by omega)]

lemma mitad_eq {n : ℕ} (y : Fin n × Fin n × Fin n) : mitad y = ((y.1 : ℕ) + y.2.2) / 2 := rfl

theorem dominioRombo : LeyDominioRombo := by
  intro n a x h
  constructor
  · rintro ⟨ha0, ha1, hx0, hx1, hb0, hb1, hm0, hm1, hp0, hp1⟩
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨x', rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    obtain ⟨b', hb⟩ := Int.eq_ofNat_of_zero_le hb0
    refine ⟨(⟨a', by omega⟩, ⟨x', by omega⟩, ⟨b', by omega⟩), ?_, rfl, rfl, by simp; omega⟩
    rw [mem_rombo, semi_eq]
    simp only
    split_ifs <;> omega
  · rintro ⟨y, hy, h1, h2, h3⟩
    rw [mem_rombo, semi_eq] at hy
    have := y.1.isLt; have := y.2.1.isLt; have := y.2.2.isLt
    split_ifs at hy <;> omega

section Lecturas
variable {n : ℕ} (y : Fin n × Fin n × Fin n) (hc : semi y ≤ y.2.1 ∧ (y.2.1 : ℕ) + semi y < n)
include hc

lemma casRombo0 : casillaRombo n y 0 = (y.1, y.2.1) := by
  unfold casillaRombo; rw [dif_pos hc, if_pos (by decide)]

lemma casRombo1 : casillaRombo n y 1 = (y.2.2, y.2.1) := by
  unfold casillaRombo; rw [dif_pos hc, if_neg (by decide), if_pos (by decide)]

lemma casRombo2 :
    ((casillaRombo n y 2).1 : ℕ) = mitad y ∧ ((casillaRombo n y 2).2 : ℕ) = y.2.1 - semi y := by
  unfold casillaRombo; rw [dif_pos hc, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  exact ⟨rfl, rfl⟩

lemma casRombo3 :
    ((casillaRombo n y 3).1 : ℕ) = mitad y ∧ ((casillaRombo n y 3).2 : ℕ) = y.2.1 + semi y := by
  unfold casillaRombo; rw [dif_pos hc, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  exact ⟨rfl, rfl⟩

end Lecturas

theorem esquinasRombo : LeyEsquinasRombo := by
  intro n y hy
  rw [mem_rombo] at hy
  have hc : semi y ≤ y.2.1 ∧ (y.2.1 : ℕ) + semi y < n := hy.2
  have hs := semi_eq y
  have hm := mitad_eq y
  have hp := hy.1
  obtain ⟨h21, h22⟩ := casRombo2 y hc
  obtain ⟨h31, h32⟩ := casRombo3 y hc
  dsimp only
  rw [casRombo0 y hc, casRombo1 y hc, h21, h22, h31, h32]
  rcases le_total ((y.1 : ℕ) : ℤ) ((y.2.2 : ℕ) : ℤ) with hab | hab
  · rw [abs_of_nonpos (by omega)]
    split_ifs at hs <;> refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [abs_of_nonneg (by omega)]
    split_ifs at hs <;> refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem dominioDoble : LeyDominioDoble := by
  intro F n y hy
  simp only [indicesDoble, Finset.mem_filter, Finset.mem_univ, true_and, admisible] at hy
  dsimp only
  fin_cases F
  · simp [segundaDoble]
  · simp [segundaDoble]
  · have h := hy.1 rfl
    simp only [segundaDoble, dif_pos h]
    simp
    omega
  · have h := hy.2 rfl
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [segundaDoble, dif_pos h]
    simp [h3]
    omega

theorem biyeccionDoble : LeyBiyeccionDoble := by
  intro F n i j e
  have hi := i.isLt; have hj := j.isLt; have h1 := e.1.isLt; have h2 := e.2.isLt
  fin_cases F
  all_goals simp [indicesDoble, admisible, segundaDoble]
  · constructor
    · intro h
      refine ⟨e.2, Prod.ext h.symm rfl, ?_⟩
      intro t ht
      rw [← ht]
    · rintro ⟨t, ht, -⟩
      rw [← ht]
  · constructor
    · intro h
      refine ⟨e.1, Prod.ext rfl h.symm, ?_⟩
      intro t ht
      rw [← ht]
    · rintro ⟨t, ht, -⟩
      rw [← ht]
  · constructor
    · intro h
      have hb : (i : ℕ) ≤ e.1 + j ∧ (e.1 : ℕ) + j < n + i := by omega
      refine ⟨e.1, ⟨hb, ?_⟩, ?_⟩
      · rw [dif_pos hb]
        refine Prod.ext rfl (Fin.ext ?_)
        simp only [Fin.val_mk]
        omega
      · rintro t ⟨ht1, ht2⟩
        rw [dif_pos ht1] at ht2
        rw [← ht2]
    · rintro ⟨t, ⟨ht1, ht2⟩, -⟩
      rw [dif_pos ht1] at ht2
      rw [← ht2]
      simp only [Fin.val_mk]
      omega
  · constructor
    · intro h
      have hb : (e.1 : ℕ) ≤ i + j ∧ (i : ℕ) + j < n + e.1 := by omega
      refine ⟨e.1, ⟨hb, ?_⟩, ?_⟩
      · rw [dif_pos hb]
        refine Prod.ext rfl (Fin.ext ?_)
        simp only [Fin.val_mk]
        omega
      · rintro t ⟨ht1, ht2⟩
        rw [dif_pos ht1] at ht2
        rw [← ht2]
    · rintro ⟨t, ⟨ht1, ht2⟩, -⟩
      rw [dif_pos ht1] at ht2
      rw [← ht2]
      simp only [Fin.val_mk]
      omega

lemma escala_general {ι : ℕ → Type} {k : ℕ} (S : ∀ n, Finset (ι n)) (d : ℕ) (w : ℝ)
    (f : ∀ n, ι n → Fin k → ℝ) (n : ℕ) (hn : 0 < n) (hd : k = d + 1) :
    normalizada S d (red univ (fun _ _ => w) f) n =
      (n:ℝ) * (w * ∑ y ∈ S n, ∏ j : Fin k, f n y j / n) := by
  unfold normalizada red
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  subst hd
  field_simp
  ring

theorem escala : LeyEscala := by
  intro V n hn
  refine ⟨escala_general _ _ _ _ n hn rfl, fun F => escala_general _ _ _ _ n hn rfl,
    escala_general _ _ _ _ n hn rfl, escala_general _ _ _ _ n hn rfl⟩

lemma cota_tres {n : ℕ} (s : Finset (Fin n × Fin n × Fin n)) : (s.card : ℝ) ≤ 1 * (n:ℝ) ^ 3 := by
  have : s.card ≤ n ^ 3 := by
    calc s.card ≤ (univ : Finset (Fin n × Fin n × Fin n)).card := Finset.card_le_univ s
      _ = n ^ 3 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  rw [one_mul]; exact_mod_cast this

theorem cotas : LeyCotas := by
  intro n
  refine ⟨?_, fun F => cota_tres _, cota_tres _, cota_tres _⟩
  have : (indicesUna n).card = n ^ 2 := by simp [indicesUna, Finset.card_univ, sq]
  rw [this, one_mul]; push_cast; exact le_refl _

set_option maxRecDepth 20000 in
theorem controlCardinales : ControlCardinales := by
  unfold ControlCardinales
  decide

set_option maxRecDepth 20000 in
theorem controlRefutado : ControlRefutado := by
  unfold ControlRefutado
  decide

end ReinasRedes
