import ReinasCoste.FilasA
import ReinasCoste.FilasB
import ReinasCoste.FilasC

/-!
# Pruebas: la mayorante (B.10) en forma diádica (`LeyMayoranteDiadica`)

Se demuestra `mayoranteDiadica : LeyMayoranteDiadica` sin la infraestructura de operadores de la parte del predictor:
cada capa de la serie de B.6 cambia en O((1 + S)³ ρ^S / n) al pasar del lado n al lado 2n.

1. Núcleo. Cada línea del tablero doble tiene una línea madre en el simple (`md_pi`), de la misma paridad en las
   oblicuas. Los cruces se leen en su punto doble (`md_cr`), lineal en las dos líneas; una fila de H en el
   tablero doble difiere en O(1/n) en ℓ¹ de la mitad de la fila madre (`md_D2`, `md_D1`): las masas de casillas
   cercanas difieren en O(1/n) por el perfil lipschitziano y sólo O(1) cruces existen en un solo tablero.
2. Las potencias de R están acotadas entrada a entrada por ρ^t + 3θA t ρ^{t−1} (`md_inf`), con la contracción
   en ℓ² de la brecha. El conmutador R'^s J − J R^s (`md_conm`) da la comparación de n (H R^s H) entre
   líneas que se corresponden (`md_Ycmp`), con error md_Gam(s)/n y md_Gam(s) ≤ C (1 + s)³ ρ^s.
3. Suma exterior. `fb_valor_base` escribe n^j por el valor como suma sobre la red base; las posiciones de los
   sitios forman una red entera con base (`md_Lat`, rango ≤ 2q − 𝔯) y la capa es una suma sobre puntos enteros
   (`md_capa_suma`). Cada punto del lado 2n es una hija 2y − (y mod 2) + 2e de su madre y (`md_abstracta`): en
   las madres lejos de las paredes (sitios, variables y cruces) las ranuras se corresponden y los sumandos
   difieren en O((1 + S)³ ρ^S / n) (`md_g_cmp`); las madres malas son O(n^{d−1}) (`md_franja`, `md_malos`).
-/

namespace ReinasCoste

open Finset

/-! ## 1. El cruce doble de dos líneas -/

/-- Coeficientes del cruce doble respecto a la primera línea. -/
def md_al : Fam → Fam → ℤ × ℤ
  | .R, .C => (2, 0)
  | .R, .D => (2, 2)
  | .R, .A => (2, -2)
  | .C, .R => (0, 2)
  | .C, .D => (2, 2)
  | .C, .A => (-2, 2)
  | .D, .R => (0, -2)
  | .D, .C => (2, 0)
  | .D, .A => (1, -1)
  | .A, .R => (0, 2)
  | .A, .C => (2, 0)
  | .A, .D => (1, 1)
  | _, _ => (0, 0)

/-- Coeficientes del cruce doble respecto a la segunda línea. -/
def md_ga : Fam → Fam → ℤ × ℤ
  | .R, .C => (0, 2)
  | .R, .D => (0, -2)
  | .R, .A => (0, 2)
  | .C, .R => (2, 0)
  | .C, .D => (2, 0)
  | .C, .A => (2, 0)
  | .D, .R => (2, 2)
  | .D, .C => (2, 2)
  | .D, .A => (1, 1)
  | .A, .R => (2, -2)
  | .A, .C => (-2, 2)
  | .A, .D => (1, -1)
  | _, _ => (0, 0)

/-- El doble del punto donde se cortan la línea b de F y la línea c de G. -/
def md_cr (F G : Fam) (b c : ℤ) : ℤ × ℤ :=
  ((md_al F G).1 * b + (md_ga F G).1 * c, (md_al F G).2 * b + (md_ga F G).2 * c)

theorem md_cr_iff {F G : Fam} (h : F ≠ G) (i j b c : ℤ) :
    (idx F i j = b ∧ idx G i j = c) ↔ md_cr F G b c = (2 * i, 2 * j) := by
  cases F <;> cases G <;> simp [md_cr, md_al, md_ga, idx, Prod.ext_iff] at h ⊢ <;> omega

theorem md_cr_add (F G : Fam) (b c b' c' : ℤ) :
    md_cr F G (b + b') (c + c') = md_cr F G b c + md_cr F G b' c' := by
  simp only [md_cr, Prod.mk_add_mk]
  congr 1 <;> ring

/-- Los coeficientes valen a lo sumo 2. -/
theorem md_coef (F G : Fam) :
    -2 ≤ (md_al F G).1 ∧ (md_al F G).1 ≤ 2 ∧ -2 ≤ (md_al F G).2 ∧ (md_al F G).2 ≤ 2 ∧
    -2 ≤ (md_ga F G).1 ∧ (md_ga F G).1 ≤ 2 ∧ -2 ≤ (md_ga F G).2 ∧ (md_ga F G).2 ≤ 2 := by
  cases F <;> cases G <;> simp [md_al, md_ga]

/-- Si un coeficiente de la segunda línea es nulo, la familia es axial y la coordenada es la suya. -/
theorem md_ga_cero {F G : Fam} (h : F ≠ G) (k : Bool)
    (hk : (if k then (md_ga F G).2 else (md_ga F G).1) = 0) :
    (F = .R ∧ k = false ∧ (md_al F G).1 = 2) ∨ (F = .C ∧ k = true ∧ (md_al F G).2 = 2) := by
  cases F <;> cases G <;> cases k <;> simp [md_al, md_ga] at h hk ⊢

/-- La tabla extendida por cero fuera del tablero. -/
noncomputable def md_P {m : ℕ} (P : Fin m → Fin m → ℝ) (i j : ℤ) : ℝ :=
  if h : 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m then P ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ else 0

/-- El punto doble V es el doble de una casilla del tablero de lado m. -/
def md_ok (m : ℕ) (V : ℤ × ℤ) : Prop :=
  V.1 % 2 = 0 ∧ V.2 % 2 = 0 ∧ 0 ≤ V.1 ∧ V.1 < 2 * m ∧ 0 ≤ V.2 ∧ V.2 < 2 * m

instance md_ok_dec (m : ℕ) : DecidablePred (md_ok m) := fun V => by unfold md_ok; infer_instance

theorem md_P_fin {m : ℕ} (P : Fin m → Fin m → ℝ) (e : Fin m × Fin m) :
    md_P P (e.1 : ℤ) (e.2 : ℤ) = P e.1 e.2 := by
  unfold md_P
  rw [dif_pos (by have := e.1.isLt; have := e.2.isLt; omega)]
  congr 1

/-- El cruce de dos líneas de familias distintas leído en su punto doble. -/
theorem md_cruce {m : ℕ} (P : Fin m → Fin m → ℝ) {F G : Fam} (h : F ≠ G) (b c : ℤ) :
    cruceFis m (fun i j => P i j / m) (F, b) (G, c) =
      if md_ok m (md_cr F G b c) then
        md_P P ((md_cr F G b c).1 / 2) ((md_cr F G b c).2 / 2) / m else 0 := by
  classical
  unfold cruceFis
  rw [if_neg h]
  dsimp only
  simp only [fc_delta_linea]
  have hterm : ∀ e : Fin m × Fin m, P e.1 e.2 / m * (if idx F (e.1 : ℤ) (e.2 : ℤ) = b then (1 : ℝ) else 0) *
      (if idx G (e.1 : ℤ) (e.2 : ℤ) = c then (1 : ℝ) else 0) =
      if md_cr F G b c = (2 * ((e.1 : ℕ) : ℤ), 2 * ((e.2 : ℕ) : ℤ)) then P e.1 e.2 / m else 0 := by
    intro e
    have key := md_cr_iff h ((e.1 : ℕ) : ℤ) ((e.2 : ℕ) : ℤ) b c
    by_cases h1 : idx F ((e.1 : ℕ) : ℤ) ((e.2 : ℕ) : ℤ) = b <;>
      by_cases h2 : idx G ((e.1 : ℕ) : ℤ) ((e.2 : ℕ) : ℤ) = c
    · rw [if_pos h1, if_pos h2, if_pos (key.mp ⟨h1, h2⟩)]
      ring
    · rw [if_pos h1, if_neg h2, if_neg (fun hh => h2 (key.mpr hh).2)]
      ring
    · rw [if_neg h1, if_pos h2, if_neg (fun hh => h1 (key.mpr hh).1)]
      ring
    · rw [if_neg h1, if_neg h2, if_neg (fun hh => h1 (key.mpr hh).1)]
      ring
  simp only [hterm]
  split_ifs with hok
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    have hi : ((md_cr F G b c).1 / 2).toNat < m := by omega
    have hj : ((md_cr F G b c).2 / 2).toNat < m := by omega
    rw [Finset.sum_eq_single (⟨⟨_, hi⟩, ⟨_, hj⟩⟩ : Fin m × Fin m)]
    · rw [if_pos]
      · have := md_P_fin P (⟨⟨_, hi⟩, ⟨_, hj⟩⟩ : Fin m × Fin m)
        simp only at this
        rw [show (((md_cr F G b c).1 / 2).toNat : ℤ) = (md_cr F G b c).1 / 2 by omega,
          show (((md_cr F G b c).2 / 2).toNat : ℤ) = (md_cr F G b c).2 / 2 by omega] at this
        rw [this]
      · simp only [Prod.ext_iff]
        constructor <;> omega
    · intro e _ hne
      rw [if_neg]
      intro heq
      apply hne
      simp only [Prod.ext_iff] at heq
      ext <;> simp <;> omega
    · intro hn
      exact absurd (mem_univ _) hn
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg]
    intro heq
    apply hok
    have := e.1.isLt
    have := e.2.isLt
    rw [heq]
    unfold md_ok
    simp only
    omega

/-! ## 2. La línea madre en el tablero de lado n -/

/-- La línea madre de una línea del tablero doble: la mitad en los ejes, y en las oblicuas la de la misma
paridad cuya mitad está a menos de una unidad. -/
def md_pi (G : Fam) (t : ℤ) : ℤ :=
  match G with
  | .R => t / 2
  | .C => t / 2
  | .D => 2 * (t / 4) + t % 2
  | .A => 2 * (t / 4) + t % 2

theorem md_pi_cerca (G : Fam) (t : ℤ) : -1 ≤ t - 2 * md_pi G t ∧ t - 2 * md_pi G t ≤ 2 := by
  cases G <;> simp only [md_pi] <;> omega

theorem md_pi_par {G : Fam} (hG : G = .D ∨ G = .A) (t : ℤ) : (t - md_pi G t) % 2 = 0 := by
  rcases hG with rfl | rfl <;> simp only [md_pi] <;> omega

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 3. Dos tableros de lados n y 2n -/

/-- Hipótesis sobre dos tablas de lados n y N = 2n: masas entre 0 y K, muestras del perfil p con error ε/m
y p lipschitziano de constante Lp en el cuadrado cerrado. -/
structure md_Dos (n N : ℕ) (Pn : Fin n → Fin n → ℝ) (PN : Fin N → Fin N → ℝ) (p : ℝ → ℝ → ℝ)
    (K Lp ε : ℝ) : Prop where
  hN : N = 2 * n
  hn : 0 < n
  K0 : 0 ≤ K
  L0 : 0 ≤ Lp
  e0 : 0 ≤ ε
  bn : ∀ i j, 0 ≤ Pn i j ∧ Pn i j ≤ K
  bN : ∀ i j, 0 ≤ PN i j ∧ PN i j ≤ K
  sn : ∀ i j : Fin n, |Pn i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| ≤ ε / n
  sN : ∀ i j : Fin N, |PN i j - p ((((i : ℕ) : ℝ) + 1 / 2) / N) ((((j : ℕ) : ℝ) + 1 / 2) / N)| ≤ ε / N
  lip : ∀ x y x' y' : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x' ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 → |p x y - p x' y'| ≤ Lp * (|x - x'| + |y - y'|)

theorem md_P_cota {m : ℕ} {P : Fin m → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i j, 0 ≤ P i j ∧ P i j ≤ K)
    (i j : ℤ) : 0 ≤ md_P P i j ∧ md_P P i j ≤ K := by
  unfold md_P
  split_ifs
  · exact h _ _
  · exact ⟨le_rfl, hK⟩

/-- El centro de la casilla i en el lado m está en [0, 1]. -/
theorem md_centro {m : ℕ} {i : ℤ} (h0 : 0 ≤ i) (h1 : i < m) :
    ((i : ℝ) + 1 / 2) / m ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show (0 : ℤ) < m by omega)
  have a1 : (0 : ℝ) ≤ i := by exact_mod_cast h0
  have a2 : (i : ℝ) + 1 ≤ m := by exact_mod_cast (show i + 1 ≤ m by omega)
  constructor
  · positivity
  · rw [div_le_one hm]
    linarith

theorem md_P_muestra {m : ℕ} {P : Fin m → Fin m → ℝ} {p : ℝ → ℝ → ℝ} {ε : ℝ}
    (hs : ∀ i j : Fin m, |P i j - p ((((i : ℕ) : ℝ) + 1 / 2) / m) ((((j : ℕ) : ℝ) + 1 / 2) / m)| ≤ ε / m)
    {i j : ℤ} (hi0 : 0 ≤ i) (hi1 : i < m) (hj0 : 0 ≤ j) (hj1 : j < m) :
    |md_P P i j - p (((i : ℝ) + 1 / 2) / m) (((j : ℝ) + 1 / 2) / m)| ≤ ε / m := by
  unfold md_P
  rw [dif_pos ⟨hi0, hi1, hj0, hj1⟩]
  have h := hs ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩
  have e1 : (((i.toNat : ℕ) : ℝ)) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi0
  have e2 : (((j.toNat : ℕ) : ℝ)) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
  simp only [e1, e2] at h
  exact h

/-- Comparación de masas: casillas i' ≈ 2 i del tablero doble y del simple. -/
theorem md_masa_cmp {n N : ℕ} {Pn PN p K Lp ε} (H : md_Dos n N Pn PN p K Lp ε) (L : ℤ)
    {i' j' i j : ℤ} (hi' : 0 ≤ i' ∧ i' < N) (hj' : 0 ≤ j' ∧ j' < N) (hi : 0 ≤ i ∧ i < n)
    (hj : 0 ≤ j ∧ j < n) (hdi : -L ≤ i' - 2 * i ∧ i' - 2 * i ≤ L)
    (hdj : -L ≤ j' - 2 * j ∧ j' - 2 * j ≤ L) :
    |md_P PN i' j' - md_P Pn i j| ≤ (3 * ε + Lp * (2 * L + 1)) / N := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have s1 := md_P_muestra H.sN hi'.1 hi'.2 hj'.1 hj'.2
  have s2 := md_P_muestra H.sn hi.1 hi.2 hj.1 hj.2
  have l := H.lip _ _ _ _ (md_centro hi'.1 hi'.2) (md_centro hj'.1 hj'.2) (md_centro hi.1 hi.2)
    (md_centro hj.1 hj.2)
  have d1 : |((i' : ℝ) + 1 / 2) / N - ((i : ℝ) + 1 / 2) / n| ≤ ((L : ℝ) + 1 / 2) / N := by
    rw [show ((i' : ℝ) + 1 / 2) / N - ((i : ℝ) + 1 / 2) / n = ((i' : ℝ) - 2 * i - 1 / 2) / N by
      rw [hNr]; field_simp; ring]
    rw [abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    have a1 : (-(L : ℝ)) ≤ (i' : ℝ) - 2 * i := by exact_mod_cast hdi.1
    have a2 : (i' : ℝ) - 2 * i ≤ L := by exact_mod_cast hdi.2
    rw [abs_le]
    constructor <;> linarith
  have d2 : |((j' : ℝ) + 1 / 2) / N - ((j : ℝ) + 1 / 2) / n| ≤ ((L : ℝ) + 1 / 2) / N := by
    rw [show ((j' : ℝ) + 1 / 2) / N - ((j : ℝ) + 1 / 2) / n = ((j' : ℝ) - 2 * j - 1 / 2) / N by
      rw [hNr]; field_simp; ring]
    rw [abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    have a1 : (-(L : ℝ)) ≤ (j' : ℝ) - 2 * j := by exact_mod_cast hdj.1
    have a2 : (j' : ℝ) - 2 * j ≤ L := by exact_mod_cast hdj.2
    rw [abs_le]
    constructor <;> linarith
  have hεn : ε / n = 2 * ε / N := by rw [hNr]; field_simp; ring
  have hL0 := H.L0
  have hlip : Lp * (|((i' : ℝ) + 1 / 2) / N - ((i : ℝ) + 1 / 2) / n| +
      |((j' : ℝ) + 1 / 2) / N - ((j : ℝ) + 1 / 2) / n|) ≤ Lp * (2 * L + 1) / N := by
    calc _ ≤ Lp * (((L : ℝ) + 1 / 2) / N + ((L : ℝ) + 1 / 2) / N) :=
          mul_le_mul_of_nonneg_left (add_le_add d1 d2) hL0
      _ = Lp * (2 * L + 1) / N := by field_simp; ring
  calc |md_P PN i' j' - md_P Pn i j|
      ≤ |md_P PN i' j' - p (((i' : ℝ) + 1 / 2) / N) (((j' : ℝ) + 1 / 2) / N)| +
        |p (((i' : ℝ) + 1 / 2) / N) (((j' : ℝ) + 1 / 2) / N) -
          p (((i : ℝ) + 1 / 2) / n) (((j : ℝ) + 1 / 2) / n)| +
        |p (((i : ℝ) + 1 / 2) / n) (((j : ℝ) + 1 / 2) / n) - md_P Pn i j| := by
        have := abs_sub_le (md_P PN i' j') (p (((i' : ℝ) + 1 / 2) / N) (((j' : ℝ) + 1 / 2) / N))
          (md_P Pn i j)
        have := abs_sub_le (p (((i' : ℝ) + 1 / 2) / N) (((j' : ℝ) + 1 / 2) / N))
          (p (((i : ℝ) + 1 / 2) / n) (((j : ℝ) + 1 / 2) / n)) (md_P Pn i j)
        linarith
    _ ≤ ε / N + Lp * (2 * L + 1) / N + 2 * ε / N := by
        rw [abs_sub_comm (p _ _) (md_P Pn i j)]
        linarith [l.trans hlip]
    _ = (3 * ε + Lp * (2 * L + 1)) / N := by ring

/-! ## 4. Comparación de una fila de H entre los dos tableros -/

/-- El cruce doble es lineal. -/
theorem md_cr_dos (F G : Fam) (b c : ℤ) : md_cr F G (2 * b) (2 * c) = (2 * (md_cr F G b c).1,
    2 * (md_cr F G b c).2) := by
  simp only [md_cr]
  congr 1 <;> ring

/-- Contar enteros u con |γ u − c| ≤ L. -/
theorem md_card_lin (s : Finset ℤ) {γ : ℤ} (hγ : γ ≠ 0) (c : ℤ) (L : ℕ) :
    (s.filter fun u => -(L : ℤ) ≤ γ * u - c ∧ γ * u - c ≤ L).card ≤ 2 * L + 1 := by
  classical
  have h : (s.filter fun u => -(L : ℤ) ≤ γ * u - c ∧ γ * u - c ≤ L).card ≤ (Icc (-(L : ℤ)) L).card := by
    apply Finset.card_le_card_of_injOn (fun u => γ * u - c)
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_Icc]
      exact hu.2
    · intro u _ v _ huv
      have : γ * u = γ * v := by simpa using huv
      exact mul_left_cancel₀ hγ this
  rw [Int.card_Icc] at h
  omega

/-- La coordenada k de un par. -/
def md_k : Bool → ℤ × ℤ → ℤ
  | false, V => V.1
  | true, V => V.2

theorem md_ok_iff (m : ℕ) (V : ℤ × ℤ) :
    md_ok m V ↔ (V.1 % 2 = 0 ∧ V.2 % 2 = 0) ∧ ∀ k, 0 ≤ md_k k V ∧ md_k k V < 2 * m := by
  unfold md_ok md_k
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2⟩, fun k => by cases k <;> simp <;> omega⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    have a := h false
    have b := h true
    simp at a b
    exact ⟨h1, h2, a.1, a.2, b.1, b.2⟩

/-- Las paridades de los dos puntos dobles coinciden. -/
theorem md_par_cr {F G : Fam} (hFG : F ≠ G) (a' a u' : ℤ)
    (hpar : F = .D ∨ F = .A → (a' - a) % 2 = 0) :
    ((md_cr F G a' u').1 % 2 = 0 ∧ (md_cr F G a' u').2 % 2 = 0) ↔
      ((md_cr F G a (md_pi G u')).1 % 2 = 0 ∧ (md_cr F G a (md_pi G u')).2 % 2 = 0) := by
  cases F <;> cases G <;> simp [md_cr, md_al, md_ga, md_pi] at hFG hpar ⊢ <;> omega

/-- Los dos puntos dobles: V' = 2 V + D con D pequeño. -/
theorem md_cr_rel (F G : Fam) (β : ℕ) (a' a u' : ℤ) (hβ : -(β : ℤ) ≤ a' - 2 * a ∧ a' - 2 * a ≤ β) (k : Bool) :
    -(2 * (β : ℤ) + 4) ≤ md_k k (md_cr F G a' u') - 2 * md_k k (md_cr F G a (md_pi G u')) ∧
      md_k k (md_cr F G a' u') - 2 * md_k k (md_cr F G a (md_pi G u')) ≤ 2 * β + 4 := by
  have hc := md_coef F G
  have hp := md_pi_cerca G u'
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  set π := md_pi G u'
  have e1 : (md_cr F G a' u').1 - 2 * (md_cr F G a π).1 = (md_al F G).1 * (a' - 2 * a) +
      (md_ga F G).1 * (u' - 2 * π) := by simp only [md_cr]; ring
  have e2 : (md_cr F G a' u').2 - 2 * (md_cr F G a π).2 = (md_al F G).2 * (a' - 2 * a) +
      (md_ga F G).2 * (u' - 2 * π) := by simp only [md_cr]; ring
  have b1 : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -(β : ℤ) ≤ y → y ≤ β → -(2 * (β : ℤ)) ≤ x * y ∧ x * y ≤ 2 * β := by
    intro x y hx1 hx2 hy1 hy2
    constructor <;> nlinarith
  have b2 : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -1 ≤ y → y ≤ 2 → -4 ≤ x * y ∧ x * y ≤ 4 := by
    intro x y hx1 hx2 hy1 hy2
    constructor <;> nlinarith
  cases k
  · simp only [md_k]
    rw [e1]
    have := b1 _ _ c1 c2 hβ.1 hβ.2
    have := b2 _ _ c5 c6 hp.1 hp.2
    constructor <;> linarith
  · simp only [md_k]
    rw [e2]
    have := b1 _ _ c3 c4 hβ.1 hβ.2
    have := b2 _ _ c7 c8 hp.1 hp.2
    constructor <;> linarith

/-- Fuera de una franja junto a las paredes, el cruce existe a la vez en los dos tableros. -/
theorem md_xor_cerca {F G : Fam} (hFG : F ≠ G) (n : ℕ) (β : ℕ) (a' a u' : ℤ)
    (hβ : -(β : ℤ) ≤ a' - 2 * a ∧ a' - 2 * a ≤ β)
    (hpar : F = .D ∨ F = .A → (a' - a) % 2 = 0)
    (hax : F = .R ∨ F = .C → 0 ≤ a ∧ a < n ∧ 0 ≤ a' ∧ a' < 2 * n)
    (hx : ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))) :
    ∃ k : Bool, md_k k (md_ga F G) ≠ 0 ∧
      ((-(2 * (β : ℤ) + 4) ≤ md_k k (md_cr F G a (md_pi G u')) ∧
          md_k k (md_cr F G a (md_pi G u')) ≤ 2 * β + 4) ∨
        (2 * (n : ℤ) - 2 * β - 5 ≤ md_k k (md_cr F G a (md_pi G u')) ∧
          md_k k (md_cr F G a (md_pi G u')) ≤ 2 * n + 2 * β + 4)) := by
  rw [md_ok_iff, md_ok_iff, md_par_cr hFG a' a u' hpar] at hx
  by_cases hp : (md_cr F G a (md_pi G u')).1 % 2 = 0 ∧ (md_cr F G a (md_pi G u')).2 % 2 = 0
  · simp only [hp, true_and] at hx
    have hk : ∃ k : Bool, ¬ ((0 ≤ md_k k (md_cr F G a' u') ∧ md_k k (md_cr F G a' u') < 2 * ((2 * n : ℕ) : ℤ)) ↔
        (0 ≤ md_k k (md_cr F G a (md_pi G u')) ∧ md_k k (md_cr F G a (md_pi G u')) < 2 * (n : ℤ))) := by
      by_contra hc
      push_neg at hc
      apply hx
      constructor
      · intro h k; exact (hc k).mp (h k)
      · intro h k; exact (hc k).mpr (h k)
    obtain ⟨k, hk⟩ := hk
    refine ⟨k, ?_, ?_⟩
    · intro h0
      have hk' : (if k then (md_ga F G).2 else (md_ga F G).1) = 0 := by
        cases k <;> simpa [md_k] using h0
      rcases md_ga_cero hFG k hk' with ⟨rfl, rfl, hal⟩ | ⟨rfl, rfl, hal⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hax (Or.inl rfl)
        apply hk
        have e0 : (md_ga Fam.R G).1 = 0 := by simpa [md_k] using h0
        simp only [md_k, md_cr, e0, hal, Bool.false_eq_true, if_false, zero_mul, add_zero]
        push_cast
        constructor <;> intro <;> constructor <;> omega
      · obtain ⟨h1, h2, h3, h4⟩ := hax (Or.inr rfl)
        apply hk
        have e0 : (md_ga Fam.C G).2 = 0 := by simpa [md_k] using h0
        simp only [md_k, md_cr, e0, hal, if_true, zero_mul, add_zero]
        push_cast
        constructor <;> intro <;> constructor <;> omega
    · have hr := md_cr_rel F G β a' a u' hβ k
      push_cast at hk
      by_contra hc
      push_neg at hc
      apply hk
      constructor
      · intro h; constructor <;> omega
      · intro h; constructor <;> omega
  · exfalso
    apply hx
    constructor
    · intro h; exact absurd h.1 hp
    · intro h; exact absurd h.1 hp

/-- Hay pocas líneas u' cuyo cruce existe en un solo tablero. -/
theorem md_xor_card {F G : Fam} (hFG : F ≠ G) (n : ℕ) (β : ℕ) (a' a : ℤ)
    (hβ : -(β : ℤ) ≤ a' - 2 * a ∧ a' - 2 * a ≤ β)
    (hpar : F = .D ∨ F = .A → (a' - a) % 2 = 0)
    (hax : F = .R ∨ F = .C → 0 ≤ a ∧ a < n ∧ 0 ≤ a' ∧ a' < 2 * n) (s : Finset ℤ) :
    (s.filter fun u' => ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))).card ≤
      4 * (2 * (4 * β + 13) + 1) := by
  classical
  set L : ℕ := 4 * β + 13 with hL
  let Q : Bool → ℤ → ℤ → Prop := fun k c u' =>
    -(L : ℤ) ≤ md_k k (md_ga F G) * u' - c ∧ md_k k (md_ga F G) * u' - c ≤ L
  have hcard : ∀ k c, md_k k (md_ga F G) ≠ 0 → (s.filter (Q k c)).card ≤ 2 * L + 1 :=
    fun k c h => md_card_lin s h c L
  have hcard0 : ∀ k c, md_k k (md_ga F G) = 0 →
      (s.filter fun u' => md_k k (md_ga F G) ≠ 0 ∧ Q k c u').card = 0 := by
    intro k c h
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u' _ hc
    exact hc.1 h
  have hb : ∀ k c, (s.filter fun u' => md_k k (md_ga F G) ≠ 0 ∧ Q k c u').card ≤ 2 * L + 1 := by
    intro k c
    by_cases h : md_k k (md_ga F G) = 0
    · rw [hcard0 k c h]; omega
    · refine le_trans (card_le_card ?_) (hcard k c h)
      intro u' hu'
      rw [mem_filter] at hu' ⊢
      exact ⟨hu'.1, hu'.2.2⟩
  let c1 : Bool → ℤ := fun k => -2 * md_k k (md_al F G) * a
  let c2 : Bool → ℤ := fun k => 4 * n - 1 - 2 * md_k k (md_al F G) * a
  have hsub : (s.filter fun u' => ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))) ⊆
      ((s.filter fun u' => md_k false (md_ga F G) ≠ 0 ∧ Q false (c1 false) u') ∪
        (s.filter fun u' => md_k false (md_ga F G) ≠ 0 ∧ Q false (c2 false) u')) ∪
      ((s.filter fun u' => md_k true (md_ga F G) ≠ 0 ∧ Q true (c1 true) u') ∪
        (s.filter fun u' => md_k true (md_ga F G) ≠ 0 ∧ Q true (c2 true) u')) := by
    intro u' hu'
    rw [mem_filter] at hu'
    obtain ⟨k, hk0, hk⟩ := md_xor_cerca hFG n β a' a u' hβ hpar hax hu'.2
    have hp := md_pi_cerca G u'
    have hcoef := md_coef F G
    have ec : md_k k (md_cr F G a (md_pi G u')) =
        md_k k (md_al F G) * a + md_k k (md_ga F G) * md_pi G u' := by
      cases k <;> simp [md_k, md_cr]
    have hg : -2 ≤ md_k k (md_ga F G) ∧ md_k k (md_ga F G) ≤ 2 := by
      cases k <;> simp only [md_k] <;> simp at hcoef ⊢ <;> omega
    have hgu : -4 ≤ md_k k (md_ga F G) * (u' - 2 * md_pi G u') ∧
        md_k k (md_ga F G) * (u' - 2 * md_pi G u') ≤ 4 := by
      constructor <;> nlinarith [hg.1, hg.2, hp.1, hp.2]
    rw [ec] at hk
    have e2 : md_k k (md_ga F G) * u' = md_k k (md_ga F G) * (2 * md_pi G u') +
        md_k k (md_ga F G) * (u' - 2 * md_pi G u') := by ring
    simp only [mem_union, mem_filter]
    rcases hk with hk | hk
    · cases k
      · left; left
        refine ⟨hu'.1, hk0, ?_, ?_⟩ <;> simp only [c1] <;> nlinarith
      · right; left
        refine ⟨hu'.1, hk0, ?_, ?_⟩ <;> simp only [c1] <;> nlinarith
    · cases k
      · left; right
        refine ⟨hu'.1, hk0, ?_, ?_⟩ <;> simp only [c2] <;> nlinarith
      · right; right
        refine ⟨hu'.1, hk0, ?_, ?_⟩ <;> simp only [c2] <;> nlinarith
  refine le_trans (card_le_card hsub) ?_
  refine le_trans (card_union_le _ _) ?_
  have h1 := card_union_le (s.filter fun u' => md_k false (md_ga F G) ≠ 0 ∧ Q false (c1 false) u')
    (s.filter fun u' => md_k false (md_ga F G) ≠ 0 ∧ Q false (c2 false) u')
  have h2 := card_union_le (s.filter fun u' => md_k true (md_ga F G) ≠ 0 ∧ Q true (c1 true) u')
    (s.filter fun u' => md_k true (md_ga F G) ≠ 0 ∧ Q true (c2 true) u')
  have := hb false (c1 false)
  have := hb false (c2 false)
  have := hb true (c1 true)
  have := hb true (c2 true)
  omega

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 5. La fila de H en el tablero doble frente a la mitad de la fila madre -/

/-- La constante de la comparación de filas. -/
noncomputable def md_C2 (K Lp ε : ℝ) (β : ℕ) : ℝ :=
  2 * (3 * ε + Lp * (2 * ((β : ℝ) + 2) + 1)) + K * (4 * (2 * (4 * (β : ℝ) + 13) + 1))

theorem md_C2_nonneg {K Lp ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (β : ℕ) : 0 ≤ md_C2 K Lp ε β := by
  unfold md_C2
  positivity

theorem md_proy_dos (n : ℕ) (hn : 0 < n) (l l' m m' : Fam × ℤ) (h1 : l.1 = m.1) (h2 : l'.1 = m'.1) :
    proyFis (2 * n) l l' = (1 / 2) * proyFis n m m' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold proyFis
  rw [h1, h2]
  push_cast
  field_simp

/-- Un término de la comparación de filas. -/
theorem md_D2_term {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) {F G : Fam} (hFG : F ≠ G) (β : ℕ) (a' a u' : ℤ)
    (hβ : -(β : ℤ) ≤ a' - 2 * a ∧ a' - 2 * a ≤ β) :
    |HFis N (fun i j => PN i j / N) (F, a') (G, u') -
        (1 / 2) * HFis n (fun i j => Pn i j / n) (F, a) (G, md_pi G u')| ≤
      (3 * ε + Lp * (2 * ((β : ℝ) + 2) + 1)) / N / N +
        (if ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))
          then K / N else 0) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have hC10 : 0 ≤ (3 * ε + Lp * (2 * ((β : ℝ) + 2) + 1)) / N / N := by
    have := H.e0; have := H.L0; positivity
  have hp : proyFis N (F, a') (G, u') = (1 / 2) * proyFis n (F, a) (G, md_pi G u') := by
    rw [H.hN]; exact md_proy_dos n H.hn _ _ _ _ rfl rfl
  have e : HFis N (fun i j => PN i j / N) (F, a') (G, u') -
      (1 / 2) * HFis n (fun i j => Pn i j / n) (F, a) (G, md_pi G u') =
      cruceFis N (fun i j => PN i j / N) (F, a') (G, u') -
        (1 / 2) * cruceFis n (fun i j => Pn i j / n) (F, a) (G, md_pi G u') := by
    simp only [HFis]
    rw [hp]
    ring
  rw [e, md_cruce PN hFG, md_cruce Pn hFG]
  have hr0 := md_cr_rel F G β a' a u' hβ false
  have hr1 := md_cr_rel F G β a' a u' hβ true
  simp only [md_k] at hr0 hr1
  have hb1 := md_P_cota H.K0 H.bN ((md_cr F G a' u').1 / 2) ((md_cr F G a' u').2 / 2)
  have hb2 := md_P_cota H.K0 H.bn ((md_cr F G a (md_pi G u')).1 / 2) ((md_cr F G a (md_pi G u')).2 / 2)
  have hhalf : (1 / 2 : ℝ) * (1 / n) = 1 / N := by rw [hNr]; field_simp
  by_cases h1 : md_ok (2 * n) (md_cr F G a' u') <;> by_cases h2 : md_ok n (md_cr F G a (md_pi G u'))
  · have h1' : md_ok N (md_cr F G a' u') := by rw [H.hN]; exact h1
    rw [if_pos h1', if_pos h2, if_neg (not_not.mpr (iff_of_true h1 h2)), add_zero]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1'
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
    have hNz : (N : ℤ) = 2 * n := by rw [H.hN]; push_cast; ring
    have hm := md_masa_cmp H ((β : ℤ) + 2) (i' := (md_cr F G a' u').1 / 2)
      (j' := (md_cr F G a' u').2 / 2) (i := (md_cr F G a (md_pi G u')).1 / 2)
      (j := (md_cr F G a (md_pi G u')).2 / 2)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    rw [show md_P PN ((md_cr F G a' u').1 / 2) ((md_cr F G a' u').2 / 2) / N -
        1 / 2 * (md_P Pn ((md_cr F G a (md_pi G u')).1 / 2) ((md_cr F G a (md_pi G u')).2 / 2) / n) =
        (md_P PN ((md_cr F G a' u').1 / 2) ((md_cr F G a' u').2 / 2) -
          md_P Pn ((md_cr F G a (md_pi G u')).1 / 2) ((md_cr F G a (md_pi G u')).2 / 2)) / N by
      rw [hNr]; field_simp]
    rw [abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    refine hm.trans (le_of_eq ?_)
    push_cast
    ring
  · have h1' : md_ok N (md_cr F G a' u') := by rw [H.hN]; exact h1
    rw [if_pos h1', if_neg h2, if_pos (fun h => h2 (h.mp h1)), mul_zero, sub_zero]
    rw [abs_div, abs_of_pos hN, abs_of_nonneg hb1.1]
    have : md_P PN ((md_cr F G a' u').1 / 2) ((md_cr F G a' u').2 / 2) / N ≤ K / N :=
      div_le_div_of_nonneg_right hb1.2 hN.le
    linarith
  · have h1' : ¬ md_ok N (md_cr F G a' u') := by rw [H.hN]; exact h1
    rw [if_neg h1', if_pos h2, if_pos (fun h => h1 (h.mpr h2)), zero_sub, abs_neg]
    rw [show 1 / 2 * (md_P Pn ((md_cr F G a (md_pi G u')).1 / 2) ((md_cr F G a (md_pi G u')).2 / 2) / n) =
        md_P Pn ((md_cr F G a (md_pi G u')).1 / 2) ((md_cr F G a (md_pi G u')).2 / 2) / N by
      rw [hNr]; field_simp]
    rw [abs_div, abs_of_pos hN, abs_of_nonneg hb2.1]
    have : md_P Pn ((md_cr F G a (md_pi G u')).1 / 2) ((md_cr F G a (md_pi G u')).2 / 2) / N ≤ K / N :=
      div_le_div_of_nonneg_right hb2.2 hN.le
    linarith
  · have h1' : ¬ md_ok N (md_cr F G a' u') := by rw [H.hN]; exact h1
    rw [if_neg h1', if_neg h2, mul_zero, sub_zero, abs_zero]
    have := H.K0
    split_ifs <;> positivity

/-- (D2): la fila a' del tablero doble frente a la mitad de la fila a, leída en las líneas madre. -/
theorem md_D2 {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ} {K Lp ε : ℝ}
    (H : md_Dos n N Pn PN p K Lp ε) (F G : Fam) (β : ℕ) (a' a : ℤ)
    (hβ : -(β : ℤ) ≤ a' - 2 * a ∧ a' - 2 * a ≤ β)
    (hpar : F = .D ∨ F = .A → (a' - a) % 2 = 0)
    (hax : F = .R ∨ F = .C → 0 ≤ a ∧ a < n ∧ 0 ≤ a' ∧ a' < 2 * n) :
    ∑ u' ∈ lineasFis N G, |HFis N (fun i j => PN i j / N) (F, a') (G, u') -
        (1 / 2) * HFis n (fun i j => Pn i j / n) (F, a) (G, md_pi G u')| ≤ md_C2 K Lp ε β / N := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have hC2 := md_C2_nonneg H.K0 H.L0 H.e0 β
  by_cases hFG : F = G
  · subst hFG
    have h0 : ∀ u', HFis N (fun i j => PN i j / N) (F, a') (F, u') -
        (1 / 2) * HFis n (fun i j => Pn i j / n) (F, a) (F, md_pi F u') = 0 := by
      intro u'
      simp only [HFis, cruceFis, if_true, zero_add]
      rw [H.hN, md_proy_dos n H.hn (F, a') (F, u') (F, a) (F, md_pi F u') rfl rfl]
      ring
    simp only [h0, abs_zero, sum_const_zero]
    positivity
  · set C1 : ℝ := 3 * ε + Lp * (2 * ((β : ℝ) + 2) + 1) with hC1
    have hC10 : 0 ≤ C1 := by have := H.e0; have := H.L0; positivity
    have hcard : ((lineasFis N G).card : ℝ) ≤ 2 * N := by exact_mod_cast fa_card_le N G
    have hx := md_xor_card hFG n β a' a hβ hpar hax (lineasFis N G)
    calc ∑ u' ∈ lineasFis N G, |HFis N (fun i j => PN i j / N) (F, a') (G, u') -
          (1 / 2) * HFis n (fun i j => Pn i j / n) (F, a) (G, md_pi G u')|
        ≤ ∑ u' ∈ lineasFis N G, (C1 / N / N +
          (if ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))
            then K / N else 0)) := sum_le_sum fun u' _ => md_D2_term H hFG β a' a u' hβ
      _ = (lineasFis N G).card * (C1 / N / N) + ((lineasFis N G).filter fun u' =>
            ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))).card * (K / N) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (2 * N) * (C1 / N / N) + ((4 * (2 * (4 * β + 13) + 1) : ℕ) : ℝ) * (K / N) := by
          have h1 : ((lineasFis N G).card : ℝ) * (C1 / N / N) ≤ (2 * N) * (C1 / N / N) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          have h2 : (((lineasFis N G).filter fun u' =>
              ¬ (md_ok (2 * n) (md_cr F G a' u') ↔ md_ok n (md_cr F G a (md_pi G u')))).card : ℝ) * (K / N) ≤
              ((4 * (2 * (4 * β + 13) + 1) : ℕ) : ℝ) * (K / N) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (by have := H.K0; positivity)
          linarith
      _ = md_C2 K Lp ε β / N := by
          rw [hC1]
          unfold md_C2
          push_cast
          field_simp
          ring

/-! ## 6. Las fibras de la línea madre -/

theorem md_fib_le (N : ℕ) (G : Fam) (u : ℤ) :
    ((lineasFis N G).filter fun u' => md_pi G u' = u).card ≤ 2 := by
  classical
  have hsub : ((lineasFis N G).filter fun u' => md_pi G u' = u) ⊆
      (if G = .R ∨ G = .C then {2 * u, 2 * u + 1} else {2 * u - u % 2, 2 * u + 2 - u % 2}) := by
    intro u' hu'
    rw [mem_filter] at hu'
    obtain ⟨-, h⟩ := hu'
    cases G <;> simp only [md_pi] at h <;> simp <;> omega
  refine (card_le_card hsub).trans ?_
  split_ifs <;> exact card_le_two

theorem md_fib_dos (n N : ℕ) (hN : N = 2 * n) (G : Fam) (u : ℤ) (hu : u ∈ lineasFis n G)
    (hD : G = .D → u ≠ n - 1) :
    ((lineasFis N G).filter fun u' => md_pi G u' = u).card = 2 := by
  classical
  subst hN
  have key : ∀ x y : ℤ, x ≠ y → x ∈ lineasFis (2 * n) G → y ∈ lineasFis (2 * n) G → md_pi G x = u →
      md_pi G y = u → 2 ≤ ((lineasFis (2 * n) G).filter fun u' => md_pi G u' = u).card := by
    intro x y hxy hx hy hpx hpy
    have : ({x, y} : Finset ℤ) ⊆ (lineasFis (2 * n) G).filter fun u' => md_pi G u' = u := by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hx, hpx⟩
      · exact mem_filter.mpr ⟨hy, hpy⟩
    have h2 := card_le_card this
    rwa [card_pair hxy] at h2
  refine le_antisymm (md_fib_le (2 * n) G u) ?_
  cases G with
  | R =>
    simp only [lineasFis, mem_Ico] at hu
    exact key (2 * u) (2 * u + 1) (by omega) (by simp [lineasFis]; omega) (by simp [lineasFis]; omega)
      (by simp only [md_pi]; omega) (by simp only [md_pi]; omega)
  | C =>
    simp only [lineasFis, mem_Ico] at hu
    exact key (2 * u) (2 * u + 1) (by omega) (by simp [lineasFis]; omega) (by simp [lineasFis]; omega)
      (by simp only [md_pi]; omega) (by simp only [md_pi]; omega)
  | D =>
    simp only [lineasFis, mem_Ioo] at hu
    have hD' := hD rfl
    exact key (2 * u - u % 2) (2 * u + 2 - u % 2) (by omega) (by simp [lineasFis]; omega)
      (by simp [lineasFis]; omega) (by simp only [md_pi]; omega) (by simp only [md_pi]; omega)
  | A =>
    simp only [lineasFis, mem_Ico] at hu
    exact key (2 * u - u % 2) (2 * u + 2 - u % 2) (by omega) (by simp [lineasFis]; omega)
      (by simp [lineasFis]; omega) (by simp only [md_pi]; omega) (by simp only [md_pi]; omega)

end ReinasCoste

namespace ReinasCoste

open Finset Matrix

/-! ## 7. (D1): la fila del tablero doble sumada sobre cada fibra -/

theorem md_HFis_cota {m : ℕ} (hm : 0 < m) {P : Fin m → Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ K) (l l' : Fam × ℤ) :
    |HFis m (fun i j => P i j / m) l l'| ≤ (K + 1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp := fa_proy_cota m l l' hm
  have hc : |cruceFis m (fun i j => P i j / m) l l'| ≤ K / m := by
    obtain ⟨F, b⟩ := l
    obtain ⟨G, c⟩ := l'
    by_cases hFG : F = G
    · unfold cruceFis
      rw [if_pos hFG, abs_zero]
      positivity
    · rw [md_cruce P hFG]
      split_ifs
      · have := md_P_cota hK hP ((md_cr F G b c).1 / 2) ((md_cr F G b c).2 / 2)
        rw [abs_div, abs_of_pos hm', abs_of_nonneg this.1]
        exact div_le_div_of_nonneg_right this.2 hm'.le
      · rw [abs_zero]
        positivity
  unfold HFis
  calc |cruceFis m (fun i j => P i j / m) l l' + proyFis m l l'|
      ≤ K / m + 1 / 2 / m := (abs_add _ _).trans (add_le_add hc hp)
    _ ≤ (K + 1) / m := by
        rw [div_add_div_same]
        exact div_le_div_of_nonneg_right (by linarith) hm'.le

/-- (D1): la suma de la fila del tablero doble sobre las fibras de la línea madre frente a la fila simple. -/
theorem md_D1 {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ} {K Lp ε : ℝ}
    (H : md_Dos n N Pn PN p K Lp ε) (F G : Fam) (β : ℕ) (a' a : ℤ)
    (hβ : -(β : ℤ) ≤ a' - 2 * a ∧ a' - 2 * a ≤ β)
    (hpar : F = .D ∨ F = .A → (a' - a) % 2 = 0)
    (hax : F = .R ∨ F = .C → 0 ≤ a ∧ a < n ∧ 0 ≤ a' ∧ a' < 2 * n) :
    ∑ u ∈ lineasFis n G, |∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u),
        HFis N (fun i j => PN i j / N) (F, a') (G, u') - HFis n (fun i j => Pn i j / n) (F, a) (G, u)| ≤
      (md_C2 K Lp ε β + 2 * K + 2) / N := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  set X' : ℤ → ℝ := fun u' => HFis N (fun i j => PN i j / N) (F, a') (G, u') with hX'
  set X : ℤ → ℝ := fun u => HFis n (fun i j => Pn i j / n) (F, a) (G, u) with hX
  set f : ℤ → ℝ := fun u' => |X' u' - (1 / 2) * X (md_pi G u')| with hf
  have hXb : ∀ u, |X u| ≤ (K + 1) / n := fun u => md_HFis_cota H.hn H.K0 H.bn _ _
  have hfib : ∀ u, ((lineasFis N G).filter fun u' => md_pi G u' = u).card ≤ 2 := md_fib_le N G
  have hterm : ∀ u ∈ lineasFis n G, |∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u), X' u' - X u| ≤
      ∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u), f u' +
        (if G = .D ∧ u = n - 1 then (K + 1) / n else 0) := by
    intro u hu
    set s := (lineasFis N G).filter (fun u' => md_pi G u' = u) with hs
    have e : ∑ u' ∈ s, X' u' - X u = ∑ u' ∈ s, (X' u' - (1 / 2) * X (md_pi G u')) +
        ((s.card : ℝ) / 2 - 1) * X u := by
      have : ∑ u' ∈ s, (1 / 2) * X (md_pi G u') = (s.card : ℝ) / 2 * X u := by
        rw [sum_congr rfl fun u' hu' => by rw [(mem_filter.mp hu').2], sum_const, nsmul_eq_mul]
        ring
      rw [sum_sub_distrib, this]
      ring
    rw [e]
    refine (abs_add _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
    split_ifs with hD
    · rw [abs_mul]
      have h2 : |(s.card : ℝ) / 2 - 1| ≤ 1 := by
        have := hfib u
        have h0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
        have h1 : (s.card : ℝ) ≤ 2 := by exact_mod_cast this
        rw [abs_le]
        constructor <;> linarith
      calc |(s.card : ℝ) / 2 - 1| * |X u| ≤ 1 * ((K + 1) / n) :=
            mul_le_mul h2 (hXb u) (abs_nonneg _) zero_le_one
        _ = (K + 1) / n := one_mul _
    · have hc : s.card = 2 := md_fib_dos n N H.hN G u hu (fun hG hu' => hD ⟨hG, hu'⟩)
      rw [hc]
      norm_num
  have hfw : ∑ u ∈ lineasFis n G, ∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u), f u' ≤
      ∑ u' ∈ lineasFis N G, f u' := by
    have hmaps : ∀ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' ∈ lineasFis n G),
        md_pi G u' ∈ lineasFis n G := fun u' hu' => (mem_filter.mp hu').2
    have h1 := sum_fiberwise_of_maps_to hmaps f
    have h2 : ∀ u ∈ lineasFis n G, ((lineasFis N G).filter fun u' => md_pi G u' = u) =
        ((lineasFis N G).filter (fun u' => md_pi G u' ∈ lineasFis n G)).filter (fun u' => md_pi G u' = u) := by
      intro u hu
      rw [filter_filter]
      refine filter_congr fun u' _ => ?_
      constructor
      · intro h; exact ⟨h ▸ hu, h⟩
      · intro h; exact h.2
    rw [sum_congr rfl fun u hu => by rw [h2 u hu], h1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u' _ _ => abs_nonneg _
  have hD2 := md_D2 H F G β a' a hβ hpar hax
  have hite : ∑ u ∈ lineasFis n G, (if G = .D ∧ u = n - 1 then (K + 1) / n else 0) ≤ (K + 1) / n := by
    have hK1 : 0 ≤ (K + 1) / n := by have := H.K0; positivity
    calc ∑ u ∈ lineasFis n G, (if G = .D ∧ u = n - 1 then (K + 1) / n else 0)
        ≤ ∑ u ∈ lineasFis n G, (if u = n - 1 then (K + 1) / n else 0) := by
          refine sum_le_sum fun u _ => ?_
          split_ifs with h1 h2 <;> first | exact le_rfl | exact absurd h1.2 h2 | exact hK1
      _ ≤ (K + 1) / n := by
          rw [sum_ite_eq']
          split_ifs <;> first | exact le_rfl | exact hK1
  calc ∑ u ∈ lineasFis n G, |∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u), X' u' - X u|
      ≤ ∑ u ∈ lineasFis n G, (∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u), f u' +
          (if G = .D ∧ u = n - 1 then (K + 1) / n else 0)) := sum_le_sum hterm
    _ = ∑ u ∈ lineasFis n G, ∑ u' ∈ (lineasFis N G).filter (fun u' => md_pi G u' = u), f u' +
          ∑ u ∈ lineasFis n G, (if G = .D ∧ u = n - 1 then (K + 1) / n else 0) := sum_add_distrib
    _ ≤ md_C2 K Lp ε β / N + (K + 1) / n := add_le_add (hfw.trans hD2) hite
    _ = (md_C2 K Lp ε β + 2 * K + 2) / N := by
        rw [hNr]
        field_simp
        ring

/-! ## 8. Cota uniforme de las potencias de R -/

/-- La cota de las potencias de R entrada a entrada: ρ^t + 3θA t ρ^{t−1}. -/
noncomputable def md_B (c₀ θ A : ℝ) (t : ℕ) : ℝ := (1 - θ * c₀) ^ t + 3 * θ * A * t * (1 - θ * c₀) ^ (t - 1)

theorem md_l2 {m : ℕ} {x : Fin m → Fin m → ℝ} {c₀ θ : ℝ} (hB : BrechaFis c₀ 5 m x) (hθ : 0 < θ)
    (hθ5 : θ ≤ 1 / 5) (t : ℕ) (w : LinFis m → ℝ) :
    (matR m x θ ^ t *ᵥ w) ⬝ᵥ (matR m x θ ^ t *ᵥ w) ≤ ((1 - θ * c₀) ^ t) ^ 2 * (w ⬝ᵥ w) := by
  obtain ⟨hc₀, hcC, hq⟩ := hB
  set H := matH m x with hHdef
  set R := matR m x θ with hRdef
  have hHt : Hᵀ = H := fa_matH_simetrica m x
  have hKt : (1 + H)ᵀ = 1 + H := by rw [transpose_add, transpose_one, hHt]
  have hRt : Rᵀ = R := by rw [hRdef, matR, transpose_sub, transpose_one, transpose_smul, hKt]
  have hlow : ∀ w, c₀ * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((1 + H) *ᵥ w) := fun w => by
    have := (hq w).1
    rwa [fa_sq_dot, fa_forma_dot] at this
  have hup : ∀ w, w ⬝ᵥ ((1 + H) *ᵥ w) ≤ 5 * (w ⬝ᵥ w) := fun w => by
    have := (hq w).2
    rwa [fa_sq_dot, fa_forma_dot] at this
  have hRq : ∀ w, w ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ w - θ * (w ⬝ᵥ ((1 + H) *ᵥ w)) := by
    intro w
    rw [hRdef, matR, sub_mulVec, one_mulVec, smul_mulVec_assoc, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith
  have hRpos : ∀ w, 0 ≤ w ⬝ᵥ (R *ᵥ w) := fun w => by
    rw [hRq]
    have := hup w
    have := fa_dot_nonneg w
    nlinarith
  have hRle : ∀ w, w ⬝ᵥ (R *ᵥ w) ≤ (1 - θ * c₀) * (w ⬝ᵥ w) := fun w => by
    rw [hRq]
    have := hlow w
    nlinarith
  have := fa_contrae_pow hRt hρ0 hRpos hRle t w
  rwa [← pow_mul, mul_comm 2 t, pow_mul] at this

theorem md_card_LinFis (m : ℕ) (hm : 0 < m) : (Fintype.card (LinFis m) : ℝ) ≤ 6 * m := by
  have h := controlLineas m hm
  rw [Fintype.card_coe, h]
  have : 6 * m - 2 ≤ 6 * m := Nat.sub_le _ _
  exact_mod_cast this

theorem md_inf {m : ℕ} {x : Fin m → Fin m → ℝ} {c₀ θ A : ℝ} (hm : 0 < m) (hB : BrechaFis c₀ 5 m x)
    (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5) (hrow : ∀ a, ∑ b, |matH m x a b| ≤ A)
    (hent : ∀ a b, |matH m x a b| ≤ A / m) (v : LinFis m → ℝ) (V : ℝ) (hv : ∀ a, |v a| ≤ V) :
    ∀ (t : ℕ) (a : LinFis m), |(matR m x θ ^ t *ᵥ v) a| ≤ md_B c₀ θ A t * V := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc₀ := hB.1
  have ha : ((.R, 0) : Fam × ℤ) ∈ todasFis m := by
    rw [fa_mem_todas]
    simp [lineasFis, hm]
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hv ⟨_, ha⟩)
  have hA : 0 ≤ A := by
    have := le_trans (abs_nonneg _) (hent ⟨_, ha⟩ ⟨_, ha⟩)
    have := mul_nonneg this hm'.le
    rwa [div_mul_cancel₀ _ hm'.ne'] at this
  set ρ := 1 - θ * c₀ with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; nlinarith
  have hρθ : 1 - θ ≤ ρ := by rw [hρ]; nlinarith
  have hvv : v ⬝ᵥ v ≤ 6 * m * V ^ 2 := by
    rw [← fa_sq_dot]
    calc ∑ a, v a ^ 2 ≤ ∑ _a : LinFis m, V ^ 2 := by
          refine sum_le_sum fun a _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv a) 2
      _ = Fintype.card (LinFis m) * V ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 6 * m * V ^ 2 := mul_le_mul_of_nonneg_right (md_card_LinFis m hm) (sq_nonneg _)
  -- la fila de H por un vector contraído
  have hHw : ∀ (t : ℕ) (a : LinFis m), |(matH m x *ᵥ (matR m x θ ^ t *ᵥ v)) a| ≤ 3 * A * ρ ^ t * V := by
    intro t a
    apply fa_raiz (by positivity)
    have hcs := fa_cs (fun c => matH m x a c) (matR m x θ ^ t *ᵥ v)
    have hrow2 := fa_fila a (hrow a) (fun c => hent a c)
    have hl2 := md_l2 hB hθ hθ5 t v
    have e : (matH m x *ᵥ (matR m x θ ^ t *ᵥ v)) a = (fun c => matH m x a c) ⬝ᵥ (matR m x θ ^ t *ᵥ v) := rfl
    rw [e]
    calc ((fun c => matH m x a c) ⬝ᵥ (matR m x θ ^ t *ᵥ v)) ^ 2
        ≤ ((fun c => matH m x a c) ⬝ᵥ (fun c => matH m x a c)) *
          ((matR m x θ ^ t *ᵥ v) ⬝ᵥ (matR m x θ ^ t *ᵥ v)) := hcs
      _ ≤ (A / m * A) * ((ρ ^ t) ^ 2 * (6 * m * V ^ 2)) := by
          apply mul_le_mul hrow2 (hl2.trans (mul_le_mul_of_nonneg_left hvv (sq_nonneg _)))
            (fa_dot_nonneg _) (by positivity)
      _ = 6 * (A * ρ ^ t * V) ^ 2 := by field_simp; ring
      _ ≤ (3 * A * ρ ^ t * V) ^ 2 := by nlinarith [sq_nonneg (A * ρ ^ t * V)]
  intro t
  induction t with
  | zero =>
    intro a
    simp [md_B, hv a]
  | succ t ih =>
    intro a
    have e : (matR m x θ ^ (t + 1) *ᵥ v) a = (1 - θ) * (matR m x θ ^ t *ᵥ v) a -
        θ * (matH m x *ᵥ (matR m x θ ^ t *ᵥ v)) a := by
      rw [pow_succ', ← mulVec_mulVec]
      simp only [matR, sub_mulVec, one_mulVec, smul_mulVec_assoc, add_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [e]
    have h1 := ih a
    have h2 := hHw t a
    have hB0 : 0 ≤ md_B c₀ θ A t := by unfold md_B; positivity
    have key : (1 - θ) * md_B c₀ θ A t + θ * (3 * A * ρ ^ t) ≤ md_B c₀ θ A (t + 1) := by
      have hθ1 : 0 ≤ 1 - θ := by linarith
      have hpt := pow_nonneg hρ0 t
      have h3 : (1 - θ) * ρ ^ t ≤ ρ ^ (t + 1) := by
        rw [pow_succ, mul_comm (1 - θ)]
        exact mul_le_mul_of_nonneg_left hρθ hpt
      have h4 : (1 - θ) * ((t : ℝ) * ρ ^ (t - 1)) ≤ (t : ℝ) * ρ ^ t := by
        rcases Nat.eq_zero_or_pos t with ht | ht
        · subst ht; simp
        · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ k := by positivity
          calc (1 - θ) * (((k + 1 : ℕ) : ℝ) * ρ ^ k) = (((k + 1 : ℕ) : ℝ) * ρ ^ k) * (1 - θ) := by ring
            _ ≤ (((k + 1 : ℕ) : ℝ) * ρ ^ k) * ρ := mul_le_mul_of_nonneg_left hρθ hk
            _ = ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1) := by rw [pow_succ]; ring
      have h5 : 0 ≤ 3 * θ * A := by positivity
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      have e1 : md_B c₀ θ A (t + 1) = ρ ^ (t + 1) + 3 * θ * A * ((t : ℝ) * ρ ^ t) + 3 * θ * A * ρ ^ t := by
        unfold md_B
        rw [← hρ]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      have e2 : (1 - θ) * md_B c₀ θ A t + θ * (3 * A * ρ ^ t) =
          (1 - θ) * ρ ^ t + 3 * θ * A * ((1 - θ) * ((t : ℝ) * ρ ^ (t - 1))) + 3 * θ * A * ρ ^ t := by
        unfold md_B
        rw [← hρ]
        ring
      rw [e1, e2]
      linarith
    calc |(1 - θ) * (matR m x θ ^ t *ᵥ v) a - θ * (matH m x *ᵥ (matR m x θ ^ t *ᵥ v)) a|
        ≤ (1 - θ) * |(matR m x θ ^ t *ᵥ v) a| + θ * |(matH m x *ᵥ (matR m x θ ^ t *ᵥ v)) a| := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ), abs_of_pos hθ]
      _ ≤ (1 - θ) * (md_B c₀ θ A t * V) + θ * (3 * A * ρ ^ t * V) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hθ.le)
      _ = ((1 - θ) * md_B c₀ θ A t + θ * (3 * A * ρ ^ t)) * V := by ring
      _ ≤ md_B c₀ θ A (t + 1) * V := mul_le_mul_of_nonneg_right key hV

end ReinasCoste

namespace ReinasCoste

open Finset Matrix

/-! ## 9. Comparación de dos núcleos H R^s H por un operador de paso -/

section Gen

variable {ι' ι : Type*} [Fintype ι'] [Fintype ι] [DecidableEq ι'] [DecidableEq ι]

theorem md_sum_mulVec {κ : Type*} {α β : Type*} [Fintype β] (s : Finset κ) (M : κ → Matrix α β ℝ)
    (v : β → ℝ) : (∑ i ∈ s, M i) *ᵥ v = ∑ i ∈ s, M i *ᵥ v := by
  funext a
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact sum_comm

/-- El conmutador de las potencias: R'^s J − J R^s = Σ_{i<s} R'^i (R' J − J R) R^{s−1−i}. -/
theorem md_conm (R' : Matrix ι' ι' ℝ) (R : Matrix ι ι ℝ) (J : Matrix ι' ι ℝ) (s : ℕ) :
    R' ^ s * J - J * R ^ s = ∑ i ∈ range s, R' ^ i * (R' * J - J * R) * R ^ (s - 1 - i) := by
  have h := sum_range_sub (fun i => R' ^ i * J * R ^ (s - i)) s
  simp only [Nat.sub_self, pow_zero, Matrix.mul_one, Nat.sub_zero, Matrix.one_mul] at h
  rw [← h]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  obtain ⟨k, hk⟩ : ∃ k, s = i + 1 + k := ⟨s - (i + 1), by omega⟩
  rw [hk, show i + 1 + k - (i + 1) = k by omega, show i + 1 + k - i = k + 1 by omega,
    show i + 1 + k - 1 - i = k by omega, pow_succ R' i, pow_succ' R k]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem md_dot_sum {κ : Type*} (s : Finset κ) (x : ι → ℝ) (v : κ → ι → ℝ) :
    x ⬝ᵥ (∑ i ∈ s, v i) = ∑ i ∈ s, x ⬝ᵥ v i := by
  simp only [dotProduct, Finset.sum_apply, mul_sum]
  exact sum_comm

omit [DecidableEq ι] in
theorem md_dot_le (x y : ι → ℝ) (X : ℝ) (hx : ∀ a, |x a| ≤ X) : |x ⬝ᵥ y| ≤ X * ∑ a, |y a| := by
  unfold dotProduct
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx a) (abs_nonneg _)

/-- Comparación genérica de ξ'ᵀ R'^s η' con la mitad de ξᵀ R^s η. -/
theorem md_cmp_gen (H' : Matrix ι' ι' ℝ) (H : Matrix ι ι ℝ) (J : Matrix ι' ι ℝ) (θ : ℝ)
    (hH' : H'ᵀ = H') (B : ℕ → ℝ) (hB0 : ∀ t, 0 ≤ B t)
    (hB' : ∀ t (v : ι' → ℝ) V, (∀ a, |v a| ≤ V) → ∀ a, |((1 - θ • (1 + H')) ^ t *ᵥ v) a| ≤ B t * V)
    (hB : ∀ t (v : ι → ℝ) V, (∀ a, |v a| ≤ V) → ∀ a, |((1 - θ • (1 + H)) ^ t *ᵥ v) a| ≤ B t * V)
    (ξ' η' : ι' → ℝ) (ξ η : ι → ℝ) {e' e δ₁ δ₂ δ₃ : ℝ} (he' : 0 ≤ e') (he : 0 ≤ e)
    (hξ' : ∀ a, |ξ' a| ≤ e') (hη : ∀ a, |η a| ≤ e)
    (h1 : ∑ u, |(Jᵀ *ᵥ ξ') u - ξ u| ≤ δ₁) (h2 : ∑ a, |η' a - (1 / 2) * (J *ᵥ η) a| ≤ δ₂)
    (h3 : ∑ a, ∑ u, |(H' * J - J * H) a u| ≤ δ₃) (s : ℕ) :
    |ξ' ⬝ᵥ ((1 - θ • (1 + H')) ^ s *ᵥ η') - (1 / 2) * (ξ ⬝ᵥ ((1 - θ • (1 + H)) ^ s *ᵥ η))| ≤
      (1 / 2) * (δ₁ * (B s * e)) + B s * e' * δ₂ +
        |θ| / 2 * ∑ i ∈ range s, B i * e' * δ₃ * (B (s - 1 - i) * e) := by
  set R' := 1 - θ • (1 + H') with hR'
  set R := 1 - θ • (1 + H) with hR
  have hR't : R'ᵀ = R' := by
    rw [hR', transpose_sub, transpose_one, transpose_smul, transpose_add, transpose_one, hH']
  have hsym : ∀ (t : ℕ) (x y : ι' → ℝ), x ⬝ᵥ (R' ^ t *ᵥ y) = (R' ^ t *ᵥ x) ⬝ᵥ y := by
    intro t x y
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_pow, hR't]
  have hc : R' * J - J * R = -θ • (H' * J - J * H) := by
    rw [hR', hR]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add, neg_smul]
    abel
  set Δ := H' * J - J * H with hΔ
  set w : ι' → ℝ := η' - (1 / 2 : ℝ) • (J *ᵥ η) with hw
  have hη' : η' = (1 / 2 : ℝ) • (J *ᵥ η) + w := by rw [hw]; abel
  -- descomposición
  have hconm := md_conm R' R J s
  rw [hc] at hconm
  have hsplit : ξ' ⬝ᵥ (R' ^ s *ᵥ η') = (1 / 2) * (ξ ⬝ᵥ (R ^ s *ᵥ η)) +
      (1 / 2) * ((Jᵀ *ᵥ ξ' - ξ) ⬝ᵥ (R ^ s *ᵥ η)) +
      (1 / 2) * ∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η) +
      (R' ^ s *ᵥ ξ') ⬝ᵥ w := by
    have hmat : R' ^ s * J = J * R ^ s + ∑ i ∈ range s, R' ^ i * (-θ • Δ) * R ^ (s - 1 - i) :=
      sub_eq_iff_eq_add'.mp hconm
    have e1 : R' ^ s *ᵥ (J *ᵥ η) = J *ᵥ (R ^ s *ᵥ η) +
        ∑ i ∈ range s, (R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η := by
      rw [mulVec_mulVec, hmat, add_mulVec, md_sum_mulVec, ← mulVec_mulVec]
    have e2 : ξ' ⬝ᵥ (J *ᵥ (R ^ s *ᵥ η)) = (Jᵀ *ᵥ ξ') ⬝ᵥ (R ^ s *ᵥ η) := by
      rw [dotProduct_mulVec, mulVec_transpose]
    rw [hη', mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, e1, dotProduct_add, e2,
      md_dot_sum, hsym, sub_dotProduct, smul_eq_mul]
    ring
  rw [hsplit]
  have t1 : |(1 / 2) * ((Jᵀ *ᵥ ξ' - ξ) ⬝ᵥ (R ^ s *ᵥ η))| ≤ (1 / 2) * (δ₁ * (B s * e)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), dotProduct_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (md_dot_le _ _ _ (hB s η e hη)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using h1) (mul_nonneg (hB0 s) he)
  have t3 : |(R' ^ s *ᵥ ξ') ⬝ᵥ w| ≤ B s * e' * δ₂ := by
    refine (md_dot_le _ _ _ (hB' s ξ' e' hξ')).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hB0 s) he')
    simpa [hw, smul_eq_mul] using h2
  have t2 : |(1 / 2) * ∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η)| ≤
      |θ| / 2 * ∑ i ∈ range s, B i * e' * δ₃ * (B (s - 1 - i) * e) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hterm : ∀ i ∈ range s, |ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η)| ≤
        |θ| * (B i * e' * δ₃ * (B (s - 1 - i) * e)) := by
      intro i _
      set z := R ^ (s - 1 - i) *ᵥ η with hz
      have hzb : ∀ u, |z u| ≤ B (s - 1 - i) * e := hB _ η e hη
      have ee : ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η) =
          -θ * ((R' ^ i *ᵥ ξ') ⬝ᵥ (Δ *ᵥ z)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hsym, smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      rw [ee, abs_mul, abs_neg]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg θ)
      refine (md_dot_le _ _ _ (hB' i ξ' e' hξ')).trans ?_
      have hsum : ∑ a, |(Δ *ᵥ z) a| ≤ δ₃ * (B (s - 1 - i) * e) := by
        calc ∑ a, |(Δ *ᵥ z) a| ≤ ∑ a, ∑ u, |Δ a u| * (B (s - 1 - i) * e) := by
              refine sum_le_sum fun a _ => ?_
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hzb u) (abs_nonneg _)
          _ = (∑ a, ∑ u, |Δ a u|) * (B (s - 1 - i) * e) := by rw [sum_mul]; simp only [sum_mul]
          _ ≤ δ₃ * (B (s - 1 - i) * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (hB0 _) he)
      calc B i * e' * ∑ a, |(Δ *ᵥ z) a| ≤ B i * e' * (δ₃ * (B (s - 1 - i) * e)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg (hB0 i) he')
        _ = B i * e' * δ₃ * (B (s - 1 - i) * e) := by ring
    calc 1 / 2 * |∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η)|
        ≤ 1 / 2 * ∑ i ∈ range s, |θ| * (B i * e' * δ₃ * (B (s - 1 - i) * e)) :=
          mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)) (by norm_num)
      _ = |θ| / 2 * ∑ i ∈ range s, B i * e' * δ₃ * (B (s - 1 - i) * e) := by
          rw [← mul_sum]; ring
  have := abs_add ((1 / 2) * ((Jᵀ *ᵥ ξ' - ξ) ⬝ᵥ (R ^ s *ᵥ η)) +
      (1 / 2) * ∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η))
    ((R' ^ s *ᵥ ξ') ⬝ᵥ w)
  have := abs_add ((1 / 2) * ((Jᵀ *ᵥ ξ' - ξ) ⬝ᵥ (R ^ s *ᵥ η)))
    ((1 / 2) * ∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η))
  have e3 : (1 / 2) * (ξ ⬝ᵥ (R ^ s *ᵥ η)) + (1 / 2) * ((Jᵀ *ᵥ ξ' - ξ) ⬝ᵥ (R ^ s *ᵥ η)) +
      (1 / 2) * ∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η) +
      (R' ^ s *ᵥ ξ') ⬝ᵥ w - (1 / 2) * (ξ ⬝ᵥ (R ^ s *ᵥ η)) =
      ((1 / 2) * ((Jᵀ *ᵥ ξ' - ξ) ⬝ᵥ (R ^ s *ᵥ η)) +
      (1 / 2) * ∑ i ∈ range s, ξ' ⬝ᵥ ((R' ^ i * (-θ • Δ) * R ^ (s - 1 - i)) *ᵥ η)) +
      (R' ^ s *ᵥ ξ') ⬝ᵥ w := by ring
  rw [e3]
  linarith

end Gen

end ReinasCoste

namespace ReinasCoste

open Finset Matrix

/-! ## 10. El operador de paso entre las líneas de los dos tableros -/

/-- La línea madre de una línea del tablero doble. -/
def md_par (l : Fam × ℤ) : Fam × ℤ := (l.1, md_pi l.1 l.2)

/-- El operador de paso: cada línea del tablero doble lee su línea madre. -/
noncomputable def md_J (n N : ℕ) : Matrix (LinFis N) (LinFis n) ℝ :=
  Matrix.of fun a' u => if u.1 = md_par a'.1 then 1 else 0

theorem md_J_mulVec (n N : ℕ) (v : LinFis n → ℝ) (a' : LinFis N) :
    (md_J n N *ᵥ v) a' = fa_ext v (md_par a'.1) := by
  classical
  simp only [mulVec, dotProduct, md_J, of_apply, ite_mul, one_mul, zero_mul]
  unfold fa_ext
  split_ifs with h
  · rw [sum_eq_single ⟨md_par a'.1, h⟩]
    · simp
    · intro u _ hu
      rw [if_neg]
      intro h'
      exact hu (Subtype.ext h')
    · intro hh
      exact absurd (mem_univ _) hh
  · refine sum_eq_zero fun u _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ u.2)

/-- Una suma sobre las líneas físicas filtrada por la línea madre. -/
theorem md_suma_par (n N : ℕ) (g : Fam × ℤ → ℝ) (u : LinFis n) :
    ∑ a' : LinFis N, (if u.1 = md_par a'.1 then (1 : ℝ) else 0) * g a'.1 =
      ∑ i ∈ (lineasFis N u.1.1).filter (fun i => md_pi u.1.1 i = u.1.2), g (u.1.1, i) := by
  classical
  rw [fc_suma_lineas N (fun l => (if u.1 = md_par l then (1 : ℝ) else 0) * g l)]
  rw [sum_eq_single u.1.1]
  · rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [md_par, Prod.ext_iff, true_and]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  · intro F _ hF
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg, zero_mul]
    intro h
    exact hF (congrArg Prod.fst h).symm
  · intro h
    exact absurd (mem_univ _) h

theorem md_Jt_mulVec (n N : ℕ) (g : Fam × ℤ → ℝ) (u : LinFis n) :
    ((md_J n N)ᵀ *ᵥ fun a' : LinFis N => g a'.1) u =
      ∑ i ∈ (lineasFis N u.1.1).filter (fun i => md_pi u.1.1 i = u.1.2), g (u.1.1, i) := by
  rw [← md_suma_par n N g u]
  simp only [mulVec, dotProduct, transpose_apply, md_J, of_apply]

theorem md_HFis_sim (m : ℕ) (x : Fin m → Fin m → ℝ) (l l' : Fam × ℤ) : HFis m x l l' = HFis m x l' l := by
  unfold HFis proyFis
  rw [fa_cruce_simetrico]
  ring

/-- H se anula en las oblicuas que no son físicas. -/
theorem md_HFis_fuera (m : ℕ) (x : Fin m → Fin m → ℝ) {l : Fam × ℤ} (hl : l ∉ todasFis m)
    (hob : l.1 = .D ∨ l.1 = .A) (l' : Fam × ℤ) : HFis m x l l' = 0 := by
  unfold HFis proyFis cruceFis
  have hs : signoAx l.1 = 0 := by rcases hob with h | h <;> rw [h] <;> rfl
  rw [hs, zero_mul, zero_div, add_zero]
  split_ifs
  · rfl
  · refine sum_eq_zero fun e _ => ?_
    have : delta l (lineaC m l.1 e) = 0 := by
      unfold delta
      rw [if_neg]
      intro h
      exact hl (h ▸ fa_lineaC_mem m l.1 e)
    rw [this]
    ring

theorem md_par_mem {n N : ℕ} (hN : N = 2 * n) (a' : LinFis N) (hax : a'.1.1 = .R ∨ a'.1.1 = .C) :
    md_par a'.1 ∈ todasFis n := by
  have h := a'.2
  rw [fa_mem_todas] at h ⊢
  rcases hax with hF | hF <;> simp only [md_par, hF, md_pi] at h ⊢ <;>
    simp only [lineasFis, mem_Ico] at h ⊢ <;> omega

theorem md_ext_par {n N : ℕ} (hN : N = 2 * n) (a' : LinFis N) (g : Fam × ℤ → ℝ)
    (hg : ∀ l, l ∉ todasFis n → (l.1 = .D ∨ l.1 = .A) → g l = 0) :
    fa_ext (fun v : LinFis n => g v.1) (md_par a'.1) = g (md_par a'.1) := by
  unfold fa_ext
  split_ifs with h
  · rfl
  · symm
    apply hg _ h
    rcases h' : a'.1.1 with _ | _ | _ | _
    · exact absurd (md_par_mem hN a' (Or.inl h')) h
    · exact absurd (md_par_mem hN a' (Or.inr h')) h
    · left; simp [md_par, h']
    · right; simp [md_par, h']

/-! ## 11. La comparación de H R^s H entre los dos tableros -/

/-- Correspondencia débil entre una línea del tablero doble y una del simple. -/
def md_Corr (β : ℕ) (l' l : Fam × ℤ) : Prop :=
  l'.1 = l.1 ∧ -(β : ℤ) ≤ l'.2 - 2 * l.2 ∧ l'.2 - 2 * l.2 ≤ β ∧ (l.1 = .D ∨ l.1 = .A → (l'.2 - l.2) % 2 = 0)

theorem md_Corr_par {N : ℕ} (a' : LinFis N) : md_Corr 2 a'.1 (md_par a'.1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have := md_pi_cerca a'.1.1 a'.1.2
    simp only [md_par]
    omega
  · have := md_pi_cerca a'.1.1 a'.1.2
    simp only [md_par]
    omega
  · intro h
    exact md_pi_par h a'.1.2

/-- La constante de (D1). -/
noncomputable def md_C1 (K Lp ε : ℝ) (β : ℕ) : ℝ := md_C2 K Lp ε β + 2 * K + 2

theorem md_ax_fis {n N : ℕ} (hN : N = 2 * n) {β : ℕ} {l' l : Fam × ℤ} (hl' : l' ∈ todasFis N)
    (hl : l ∈ todasFis n) (hc : md_Corr β l' l) :
    l.1 = .R ∨ l.1 = .C → 0 ≤ l.2 ∧ l.2 < n ∧ 0 ≤ l'.2 ∧ l'.2 < 2 * n := by
  intro hax
  rw [fa_mem_todas] at hl hl'
  rw [hc.1] at hl'
  rcases hax with h | h <;> rw [h] at hl hl' <;> simp only [lineasFis, mem_Ico] at hl hl' <;> subst hN <;>
    push_cast at hl' <;> omega

/-- La suma de (D1) sobre las cuatro familias. -/
theorem md_D1_todas {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) (β : ℕ) (l' l : Fam × ℤ) (hc : md_Corr β l' l)
    (hax : l.1 = .R ∨ l.1 = .C → 0 ≤ l.2 ∧ l.2 < n ∧ 0 ≤ l'.2 ∧ l'.2 < 2 * n) :
    ∑ u : LinFis n, |((md_J n N)ᵀ *ᵥ fun a' : LinFis N => HFis N (fun i j => PN i j / N) l' a'.1) u -
        HFis n (fun i j => Pn i j / n) l u.1| ≤ 4 * md_C1 K Lp ε β / N := by
  obtain ⟨hF, h1, h2, hpar⟩ := hc
  obtain ⟨F, a⟩ := l
  obtain ⟨F', a'⟩ := l'
  simp only at hF h1 h2 hpar hax
  subst hF
  simp only [md_Jt_mulVec]
  rw [fc_suma_lineas n (fun l => |∑ i ∈ (lineasFis N l.1).filter (fun i => md_pi l.1 i = l.2),
    HFis N (fun i j => PN i j / N) (F', a') (l.1, i) - HFis n (fun i j => Pn i j / n) (F', a) l|)]
  have hb : ∀ G, ∑ u ∈ lineasFis n G, |∑ i ∈ (lineasFis N G).filter (fun i => md_pi G i = u),
      HFis N (fun i j => PN i j / N) (F', a') (G, i) - HFis n (fun i j => Pn i j / n) (F', a) (G, u)| ≤
      md_C1 K Lp ε β / N := fun G => md_D1 H F' G β a' a ⟨h1, h2⟩ hpar hax
  calc ∑ G : Fam, ∑ u ∈ lineasFis n G, |∑ i ∈ (lineasFis N G).filter (fun i => md_pi G i = u),
        HFis N (fun i j => PN i j / N) (F', a') (G, i) - HFis n (fun i j => Pn i j / n) (F', a) (G, u)|
      ≤ ∑ _G : Fam, md_C1 K Lp ε β / N := sum_le_sum fun G _ => hb G
    _ = 4 * md_C1 K Lp ε β / N := by
        rw [sum_const, card_univ]
        simp only [nsmul_eq_mul]
        have : Fintype.card Fam = 4 := rfl
        rw [this]
        push_cast
        ring

/-- La suma de (D2) sobre las cuatro familias. -/
theorem md_D2_todas {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) (β : ℕ) (l' l : Fam × ℤ) (hc : md_Corr β l' l)
    (hax : l.1 = .R ∨ l.1 = .C → 0 ≤ l.2 ∧ l.2 < n ∧ 0 ≤ l'.2 ∧ l'.2 < 2 * n) :
    ∑ a'' : LinFis N, |HFis N (fun i j => PN i j / N) l' a''.1 -
        (1 / 2) * HFis n (fun i j => Pn i j / n) l (md_par a''.1)| ≤ 4 * md_C2 K Lp ε β / N := by
  obtain ⟨hF, h1, h2, hpar⟩ := hc
  obtain ⟨F, a⟩ := l
  obtain ⟨F', a'⟩ := l'
  simp only at hF h1 h2 hpar hax
  subst hF
  rw [fc_suma_lineas N (fun l'' => |HFis N (fun i j => PN i j / N) (F', a') l'' -
    (1 / 2) * HFis n (fun i j => Pn i j / n) (F', a) (md_par l'')|)]
  have hb : ∀ G, ∑ i ∈ lineasFis N G, |HFis N (fun i j => PN i j / N) (F', a') (G, i) -
      (1 / 2) * HFis n (fun i j => Pn i j / n) (F', a) (md_par (G, i))| ≤ md_C2 K Lp ε β / N :=
    fun G => md_D2 H F' G β a' a ⟨h1, h2⟩ hpar hax
  calc ∑ G : Fam, ∑ i ∈ lineasFis N G, |HFis N (fun i j => PN i j / N) (F', a') (G, i) -
        (1 / 2) * HFis n (fun i j => Pn i j / n) (F', a) (md_par (G, i))|
      ≤ ∑ _G : Fam, md_C2 K Lp ε β / N := sum_le_sum fun G _ => hb G
    _ = 4 * md_C2 K Lp ε β / N := by
        rw [sum_const, card_univ]
        simp only [nsmul_eq_mul]
        have : Fintype.card Fam = 4 := rfl
        rw [this]
        push_cast
        ring

end ReinasCoste

namespace ReinasCoste

open Finset Matrix

/-! ## 12. n (H R^s H) entre líneas que se corresponden -/

/-- La constante de la comparación de n (H R^s H) entre los dos tableros. -/
noncomputable def md_Gam (K Lp ε : ℝ) (β : ℕ) (c₀ θ A : ℝ) (s : ℕ) : ℝ :=
  2 * A * md_B c₀ θ A s * (md_C1 K Lp ε β + md_C2 K Lp ε β) +
    12 * θ * A ^ 2 * md_C1 K Lp ε 2 * ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s - 1 - i)

theorem md_B_nonneg {c₀ θ A : ℝ} (hc : 0 ≤ c₀) (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5) (hA : 0 ≤ A)
    (t : ℕ) : 0 ≤ md_B c₀ θ A t := by
  have : 0 ≤ 1 - θ * c₀ := by nlinarith
  unfold md_B
  positivity

theorem md_Ycmp {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) {c₀ θ A : ℝ}
    (hBn : BrechaFis c₀ 5 n (fun i j => Pn i j / n)) (hBN : BrechaFis c₀ 5 N (fun i j => PN i j / N))
    (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5)
    (hrown : ∀ a, ∑ b, |matH n (fun i j => Pn i j / n) a b| ≤ A)
    (hentn : ∀ a b, |matH n (fun i j => Pn i j / n) a b| ≤ A / n)
    (hrowN : ∀ a, ∑ b, |matH N (fun i j => PN i j / N) a b| ≤ A)
    (hentN : ∀ a b, |matH N (fun i j => PN i j / N) a b| ≤ A / N)
    (β : ℕ) (a' b' : LinFis N) (a b : LinFis n) (ha : md_Corr β a'.1 a.1) (hb : md_Corr β b'.1 b.1)
    (s : ℕ) :
    |(N : ℝ) * (matH N (fun i j => PN i j / N) * matR N (fun i j => PN i j / N) θ ^ s *
        matH N (fun i j => PN i j / N)) a' b' -
      (n : ℝ) * (matH n (fun i j => Pn i j / n) * matR n (fun i j => Pn i j / n) θ ^ s *
        matH n (fun i j => Pn i j / n)) a b| ≤ md_Gam K Lp ε β c₀ θ A s / n := by
  classical
  have hN0 : 0 < N := by rw [H.hN]; have := H.hn; omega
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have hc0 := hBn.1
  have ha0 : ((.R, 0) : Fam × ℤ) ∈ todasFis n := by
    rw [fa_mem_todas]
    simp [lineasFis, H.hn]
  have hA : 0 ≤ A := by
    have := le_trans (abs_nonneg _) (hentn ⟨_, ha0⟩ ⟨_, ha0⟩)
    have := mul_nonneg this hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  set xN : Fin N → Fin N → ℝ := fun i j => PN i j / N with hxN
  set xn : Fin n → Fin n → ℝ := fun i j => Pn i j / n with hxn
  set H' := matH N xN with hH'
  set Hm := matH n xn with hHm
  have hB0 := md_B_nonneg hc0.le hc1 hθ hθ5 hA
  -- las tres comparaciones
  have h1 : ∑ u, |((md_J n N)ᵀ *ᵥ fun c => H' a' c) u - (fun c => Hm a c) u| ≤
      4 * md_C1 K Lp ε β / N :=
    md_D1_todas H β a'.1 a.1 ha (md_ax_fis H.hN a'.2 a.2 ha)
  have h2 : ∑ c, |(fun c => H' c b') c - (1 / 2) * (md_J n N *ᵥ fun c => Hm c b) c| ≤
      4 * md_C2 K Lp ε β / N := by
    have e : ∀ c : LinFis N, |(fun c => H' c b') c - (1 / 2) * (md_J n N *ᵥ fun c => Hm c b) c| =
        |HFis N xN b'.1 c.1 - (1 / 2) * HFis n xn b.1 (md_par c.1)| := by
      intro c
      rw [md_J_mulVec]
      have hx := md_ext_par H.hN c (fun l => HFis n xn l b.1)
        (fun l hl hob => md_HFis_fuera n xn hl hob b.1)
      simp only at hx
      show |HFis N xN c.1 b'.1 - (1 / 2) * fa_ext (fun v : LinFis n => HFis n xn v.1 b.1) (md_par c.1)| = _
      rw [hx, md_HFis_sim N xN c.1, md_HFis_sim n xn (md_par c.1)]
    rw [sum_congr rfl fun c _ => e c]
    exact md_D2_todas H β b'.1 b.1 hb (md_ax_fis H.hN b'.2 b.2 hb)
  have h3 : ∑ c, ∑ u, |(H' * md_J n N - md_J n N * Hm) c u| ≤ 24 * md_C1 K Lp ε 2 := by
    have e : ∀ (c : LinFis N) (u : LinFis n), (H' * md_J n N - md_J n N * Hm) c u =
        ((md_J n N)ᵀ *ᵥ fun d : LinFis N => HFis N xN c.1 d.1) u - HFis n xn (md_par c.1) u.1 := by
      intro c u
      have e1 : (H' * md_J n N) c u = ((md_J n N)ᵀ *ᵥ fun d : LinFis N => HFis N xN c.1 d.1) u := by
        simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
        exact sum_congr rfl fun d _ => by rw [mul_comm]; rfl
      have e2 : (md_J n N * Hm) c u = HFis n xn (md_par c.1) u.1 := by
        have e3 : (md_J n N * Hm) c u = (md_J n N *ᵥ fun v => Hm v u) c := by
          simp only [Matrix.mul_apply, mulVec, dotProduct]
        rw [e3, md_J_mulVec]
        exact md_ext_par H.hN c (fun l => HFis n xn l u.1) (fun l hl hob => md_HFis_fuera n xn hl hob u.1)
      rw [Matrix.sub_apply, e1, e2]
    have hax : ∀ c : LinFis N, (md_par c.1).1 = .R ∨ (md_par c.1).1 = .C →
        0 ≤ (md_par c.1).2 ∧ (md_par c.1).2 < n ∧ 0 ≤ c.1.2 ∧ c.1.2 < 2 * n := by
      intro c h
      have hm := md_par_mem H.hN c h
      exact md_ax_fis H.hN c.2 hm (md_Corr_par c) h
    have hC1 : 0 ≤ md_C1 K Lp ε 2 := by
      unfold md_C1
      have := md_C2_nonneg H.K0 H.L0 H.e0 2
      have := H.K0
      linarith
    calc ∑ c, ∑ u, |(H' * md_J n N - md_J n N * Hm) c u|
        = ∑ c : LinFis N, ∑ u : LinFis n, |((md_J n N)ᵀ *ᵥ fun d : LinFis N => HFis N xN c.1 d.1) u -
            HFis n xn (md_par c.1) u.1| := sum_congr rfl fun c _ => sum_congr rfl fun u _ => by rw [e c u]
      _ ≤ ∑ _c : LinFis N, 4 * md_C1 K Lp ε 2 / N :=
          sum_le_sum fun c _ => md_D1_todas H 2 c.1 (md_par c.1) (md_Corr_par c) (hax c)
      _ = Fintype.card (LinFis N) * (4 * md_C1 K Lp ε 2 / N) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 6 * N * (4 * md_C1 K Lp ε 2 / N) :=
          mul_le_mul_of_nonneg_right (md_card_LinFis N hN0) (by positivity)
      _ = 24 * md_C1 K Lp ε 2 := by field_simp; ring
  have hcmp := md_cmp_gen H' Hm (md_J n N) θ (fa_matH_simetrica N xN) (md_B c₀ θ A) hB0
    (fun t v V hv a => md_inf hN0 hBN hc1 hθ hθ5 hrowN hentN v V hv t a)
    (fun t v V hv a => md_inf H.hn hBn hc1 hθ hθ5 hrown hentn v V hv t a)
    (fun c => H' a' c) (fun c => H' c b') (fun c => Hm a c) (fun c => Hm c b)
    (div_nonneg hA hN.le) (div_nonneg hA hn.le) (fun c => hentN a' c) (fun c => hentn c b) h1 h2 h3 s
  have hR' : (1 - θ • (1 + H') : Matrix (LinFis N) (LinFis N) ℝ) = matR N xN θ := rfl
  have hR : (1 - θ • (1 + Hm) : Matrix (LinFis n) (LinFis n) ℝ) = matR n xn θ := rfl
  rw [hR', hR] at hcmp
  rw [fa_entrada_HNH, fa_entrada_HNH]
  set X' := (fun c => H' a' c) ⬝ᵥ (matR N xN θ ^ s *ᵥ fun c => H' c b') with hX'
  set X := (fun c => Hm a c) ⬝ᵥ (matR n xn θ ^ s *ᵥ fun c => Hm c b) with hX
  rw [abs_of_pos hθ] at hcmp
  have hsum : ∑ i ∈ range s, md_B c₀ θ A i * (A / N) * (24 * md_C1 K Lp ε 2) *
      (md_B c₀ θ A (s - 1 - i) * (A / n)) = (A / N) * (24 * md_C1 K Lp ε 2) * (A / n) *
      ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s - 1 - i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum] at hcmp
  calc |(N : ℝ) * X' - n * X| = N * |X' - 1 / 2 * X| := by
        rw [← abs_of_pos hN, ← abs_mul, abs_of_pos hN]
        congr 1
        rw [hNr]
        ring
    _ ≤ N * (1 / 2 * (4 * md_C1 K Lp ε β / N * (md_B c₀ θ A s * (A / n))) +
          md_B c₀ θ A s * (A / N) * (4 * md_C2 K Lp ε β / N) +
          θ / 2 * ((A / N) * (24 * md_C1 K Lp ε 2) * (A / n) *
            ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s - 1 - i))) :=
        mul_le_mul_of_nonneg_left hcmp hN.le
    _ = md_Gam K Lp ε β c₀ θ A s / n := by
        unfold md_Gam
        rw [hNr]
        field_simp
        ring

end ReinasCoste

namespace ReinasCoste

open Finset

/-! ## 13. Sumas sobre puntos enteros: el paso diádico abstracto -/

section Abstracto

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- La caja [−R, R]^ι. -/
def md_caja (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(R : ℤ)) R

/-- La madre de un entero: 2⌊t/4⌋ + (t mod 2). -/
def md_phi (t : ℤ) : ℤ := 2 * (t / 4) + t % 2

/-- Las dos hijas de un entero y: 2y − (y mod 2) y 2y − (y mod 2) + 2. -/
def md_lift (y : ι → ℤ) (e : ι → Bool) : ι → ℤ := fun i => 2 * y i - y i % 2 + (if e i then 2 else 0)

/-- Cuál de las dos hijas es t. -/
def md_eps (t : ℤ) : Bool := decide (2 ≤ t % 4)

omit [Fintype ι] [DecidableEq ι] in
theorem md_phi_lift (y : ι → ℤ) (e : ι → Bool) (i : ι) : md_phi (md_lift y e i) = y i := by
  unfold md_phi md_lift
  cases e i <;> simp <;> omega

omit [Fintype ι] [DecidableEq ι] in
theorem md_lift_phi (y : ι → ℤ) : md_lift (fun i => md_phi (y i)) (fun i => md_eps (y i)) = y := by
  funext i
  unfold md_lift md_phi md_eps
  by_cases h : 2 ≤ y i % 4 <;> simp [h] <;> omega

omit [Fintype ι] [DecidableEq ι] in
theorem md_lift_cerca (y : ι → ℤ) (e : ι → Bool) (i : ι) :
    -1 ≤ md_lift y e i - 2 * y i ∧ md_lift y e i - 2 * y i ≤ 2 := by
  unfold md_lift
  cases e i <;> simp <;> omega

omit [Fintype ι] [DecidableEq ι] in
theorem md_lift_par (y : ι → ℤ) (e : ι → Bool) (i : ι) : (md_lift y e i - y i) % 2 = 0 := by
  unfold md_lift
  cases e i <;> simp <;> omega

theorem md_phi_cota (t : ℤ) (R : ℕ) (h : -(2 * (R : ℤ)) ≤ t ∧ t ≤ 2 * R) :
    -((R : ℤ) + 1) ≤ md_phi t ∧ md_phi t ≤ R + 1 := by
  unfold md_phi
  omega

theorem md_card_caja (R : ℕ) : (md_caja ι R).card = (2 * R + 1) ^ Fintype.card ι := by
  unfold md_caja
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

/-- Suma sobre el lado doble agrupada por madres. -/
theorem md_suma_hijas (I' : Finset (ι → ℤ)) (g' : (ι → ℤ) → ℝ) (R : ℕ)
    (hI' : ∀ y' ∈ I', (fun i => md_phi (y' i)) ∈ md_caja ι R) :
    ∑ y' ∈ I', g' y' = ∑ y ∈ md_caja ι R, ∑ e : ι → Bool,
      (if md_lift y e ∈ I' then g' (md_lift y e) else 0) := by
  rw [← sum_product' (f := fun y e => if md_lift y e ∈ I' then g' (md_lift y e) else 0), ← sum_filter]
  symm
  apply sum_nbij' (fun p => md_lift p.1 p.2) (fun y' => ((fun i => md_phi (y' i)), fun i => md_eps (y' i)))
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro y' hy'
    rw [mem_filter, mem_product]
    refine ⟨⟨hI' y' hy', mem_univ _⟩, ?_⟩
    simp only
    rw [md_lift_phi]
    exact hy'
  · intro p _
    ext i
    · exact md_phi_lift p.1 p.2 i
    · unfold md_eps md_lift md_phi
      simp only
      rcases h : p.2 i <;> simp <;> omega
  · intro y' _
    exact md_lift_phi y'
  · intro p _
    rfl

/-- La suma del lado simple repetida 2^{|ι|} veces. -/
theorem md_suma_repite (I : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (R : ℕ) (hI : I ⊆ md_caja ι R) :
    (2 : ℝ) ^ Fintype.card ι * ∑ y ∈ I, g y =
      ∑ y ∈ md_caja ι R, ∑ _e : ι → Bool, (if y ∈ I then g y else 0) := by
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  rw [← mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hI]
  push_cast
  ring

/-- El paso diádico abstracto: si en los puntos buenos las hijas están en I' exactamente cuando la madre está
en I, y los valores difieren en δ, la diferencia de las sumas es pequeña. -/
theorem md_abstracta (I I' : Finset (ι → ℤ)) (g g' : (ι → ℤ) → ℝ) (R : ℕ) (hI : I ⊆ md_caja ι R)
    (hI' : ∀ y' ∈ I', (fun i => md_phi (y' i)) ∈ md_caja ι R)
    (Bueno : (ι → ℤ) → Prop) [DecidablePred Bueno] {A δ : ℝ} (hA0 : 0 ≤ A) (hδ0 : 0 ≤ δ)
    (hA : ∀ y ∈ I, |g y| ≤ A) (hA' : ∀ y ∈ I', |g' y| ≤ A)
    (hbueno : ∀ y, Bueno y → ∀ e, (md_lift y e ∈ I' ↔ y ∈ I) ∧ (y ∈ I → |g' (md_lift y e) - g y| ≤ δ)) :
    |∑ y' ∈ I', g' y' - (2 : ℝ) ^ Fintype.card ι * ∑ y ∈ I, g y| ≤
      (2 : ℝ) ^ Fintype.card ι * ((md_caja ι R).card * δ +
        2 * A * ((md_caja ι R).filter fun y => ¬ Bueno y).card) := by
  rw [md_suma_hijas I' g' R hI', md_suma_repite I g R hI, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have hterm : ∀ y ∈ md_caja ι R, ∀ e : ι → Bool,
      |(if md_lift y e ∈ I' then g' (md_lift y e) else 0) - (if y ∈ I then g y else 0)| ≤
        δ + (if Bueno y then 0 else 2 * A) := by
    intro y _ e
    by_cases hb : Bueno y
    · rw [if_pos hb, add_zero]
      obtain ⟨h1, h2⟩ := hbueno y hb e
      by_cases hy : y ∈ I
      · rw [if_pos (h1.mpr hy), if_pos hy]
        exact h2 hy
      · rw [if_neg (fun h => hy (h1.mp h)), if_neg hy, sub_zero, abs_zero]
        exact hδ0
    · rw [if_neg hb]
      have b1 : |(if md_lift y e ∈ I' then g' (md_lift y e) else 0)| ≤ A := by
        split_ifs with h
        · exact hA' _ h
        · simpa using hA0
      have b2 : |(if y ∈ I then g y else 0)| ≤ A := by
        split_ifs with h
        · exact hA _ h
        · simpa using hA0
      have := abs_sub _ _ |>.trans (add_le_add b1 b2)
      linarith
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y ∈ md_caja ι R, |∑ e : ι → Bool,
        ((if md_lift y e ∈ I' then g' (md_lift y e) else 0) - (if y ∈ I then g y else 0))|
      ≤ ∑ y ∈ md_caja ι R, ∑ _e : ι → Bool, (δ + (if Bueno y then 0 else 2 * A)) :=
        sum_le_sum fun y hy => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => hterm y hy e)
    _ = (2 : ℝ) ^ Fintype.card ι * ((md_caja ι R).card * δ +
          2 * A * ((md_caja ι R).filter fun y => ¬ Bueno y).card) := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero, zero_add,
          sum_const, nsmul_eq_mul]
        push_cast
        ring

/-! ## 14. Franjas de una forma lineal entera -/

/-- Los puntos de la caja con Σ c_i y_i a distancia a lo sumo L de w son pocos si algún c_i ≠ 0. -/
theorem md_franja (c : ι → ℤ) (i₀ : ι) (hi₀ : c i₀ ≠ 0) (w : ℤ) (L R : ℕ) :
    ((md_caja ι R).filter fun y => -(L : ℤ) ≤ ∑ i, c i * y i - w ∧ ∑ i, c i * y i - w ≤ L).card *
      (2 * R + 1) ≤ (2 * L + 1) * (2 * R + 1) ^ Fintype.card ι := by
  classical
  set S := (md_caja ι R).filter fun y => -(L : ℤ) ≤ ∑ i, c i * y i - w ∧ ∑ i, c i * y i - w ≤ L with hS
  have h1 : (S ×ˢ Icc (-(R : ℤ)) R).card ≤ (md_caja ι R ×ˢ Icc (-(L : ℤ)) L).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Function.update p.1 i₀ p.2, ∑ i, c i * p.1 i - w))
    · intro p hp
      rw [mem_product] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      rw [hS, mem_filter] at hp1
      refine ⟨?_, ?_⟩
      · unfold md_caja at hp1 ⊢
        rw [Fintype.mem_piFinset] at hp1 ⊢
        intro l
        dsimp only
        by_cases hl : l = i₀
        · subst hl
          rw [Function.update_self]
          exact hp2
        · rw [Function.update_of_ne hl]
          exact hp1.1 l
      · rw [mem_Icc]
        exact hp1.2
    · intro p _ p' _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, he2⟩ := he
      have ht : p.2 = p'.2 := by
        have := congrFun he1 i₀
        rwa [Function.update_self, Function.update_self] at this
      have hother : ∀ l, l ≠ i₀ → p.1 l = p'.1 l := by
        intro l hl
        have := congrFun he1 l
        rwa [Function.update_of_ne hl, Function.update_of_ne hl] at this
      have hB : ∑ i, c i * p.1 i = ∑ i, c i * p'.1 i := by omega
      rw [Fintype.sum_eq_add_sum_compl i₀, Fintype.sum_eq_add_sum_compl i₀ (fun i => c i * p'.1 i)] at hB
      have hrest : ∑ i ∈ {i₀}ᶜ, c i * p.1 i = ∑ i ∈ {i₀}ᶜ, c i * p'.1 i := by
        refine sum_congr rfl fun i hi => ?_
        rw [hother i (by simpa using hi)]
      rw [hrest] at hB
      have h0 : p.1 i₀ = p'.1 i₀ := mul_left_cancel₀ hi₀ (by omega)
      have hy : p.1 = p'.1 := by
        funext l
        by_cases hl : l = i₀
        · subst hl; exact h0
        · exact hother l hl
      exact Prod.ext hy ht
  rw [card_product, card_product, md_card_caja, Int.card_Icc, Int.card_Icc] at h1
  have e1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  have e2 : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
  rw [e1, e2] at h1
  linarith

end Abstracto

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 15. La red entera de las posiciones de los sitios -/

theorem md_idx_add (F : Fam) (a b a' b' : ℤ) : idx F (a + a') (b + b') = idx F a b + idx F a' b' := by
  cases F <;> simp [idx] <;> ring

theorem md_idx_smul (F : Fam) (r a b : ℤ) : idx F (r * a) (r * b) = r * idx F a b := by
  cases F <;> simp [idx] <;> ring

/-- Las posiciones enteras de los sitios que cumplen las identidades del diagrama. -/
def md_Lat (D : Diagrama) : Submodule ℤ (Fin D.q × Fin 2 → ℤ) where
  carrier := {z | ∀ (F : Fam) (α β : Fin D.q), D.Unido F α β →
    idx F (z (α, 0)) (z (α, 1)) = idx F (z (β, 0)) (z (β, 1))}
  add_mem' := by
    intro x y hx hy F α β h
    simp only [Set.mem_setOf_eq, Pi.add_apply] at hx hy ⊢
    rw [md_idx_add, md_idx_add, hx F α β h, hy F α β h]
  zero_mem' := by
    intro F α β _
    simp
  smul_mem' := by
    intro r x hx F α β h
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [md_idx_smul, md_idx_smul, hx F α β h]

/-- Las posiciones de una configuración de sitios. -/
def md_coord {D : Diagrama} {m : ℕ} (pos : Fin D.q → Fin m × Fin m) : Fin D.q × Fin 2 → ℤ :=
  fun κ => ![((pos κ.1).1 : ℤ), ((pos κ.1).2 : ℤ)] κ.2

/-- La combinación entera de la base. -/
def md_zb {D : Diagrama} {r : ℕ} (b : Fin r → Fin D.q × Fin 2 → ℤ) (y : Fin r → ℤ) :
    Fin D.q × Fin 2 → ℤ := fun κ => ∑ k, y k * b k κ

/-- El rango entero de la red no pasa de 2q − 𝔯. -/
theorem md_dim (D : Diagrama) {r : ℕ} (b : Fin r → Fin D.q × Fin 2 → ℤ) (hb : LinearIndependent ℤ b)
    (hmem : ∀ k, b k ∈ md_Lat D) : r ≤ 2 * D.q - D.rango := by
  classical
  have hR := fc_indep_real b hb
  let T := {t : Fam × Fin D.q × Fin D.q // D.Unido t.1 t.2.1 t.2.2}
  let Af : Matrix T (Fin D.q × Fin 2) ℝ := Matrix.of fun t κ => ecu D t.1.1 t.1.2.1 t.1.2.2 κ
  set f := Af.mulVecLin with hf
  have hker : ∀ k, (fun κ => (b k κ : ℝ)) ∈ LinearMap.ker f := by
    intro k
    rw [LinearMap.mem_ker]
    funext t
    simp only [hf, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Af, Matrix.of_apply, Pi.zero_apply]
    have h := hmem k t.1.1 t.1.2.1 t.1.2.2 t.2
    have e : ∀ i : Fin D.q, ∑ κ : Fin D.q × Fin 2, (if κ.1 = i then cf t.1.1 κ.2 else 0) * (b k κ : ℝ) =
        ((idx t.1.1 (b k (i, 0)) (b k (i, 1)) : ℤ) : ℝ) := by
      intro i
      rw [fc_idx_cf, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [Fin.sum_univ_two]
      · intro x _ hx
        simp [hx]
      · intro h
        exact absurd (mem_univ i) h
    simp only [ecu, sub_mul, sum_sub_distrib, e, h, sub_self]
  have hli : LinearIndependent ℝ (fun k => (⟨fun κ => (b k κ : ℝ), hker k⟩ : LinearMap.ker f)) :=
    LinearIndependent.of_comp (LinearMap.ker f).subtype hR
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 : Module.finrank ℝ (LinearMap.range f) = D.rango := by
    show Matrix.rank Af = D.rango
    rw [Matrix.rank_eq_finrank_span_row]
    unfold Diagrama.rango
    have hset : Set.range Af.row = D.Ecu := by
      ext v
      simp only [Set.mem_range, Diagrama.Ecu, Set.mem_setOf_eq]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t.1.1, t.1.2.1, t.1.2.2, t.2, rfl⟩
      · rintro ⟨F, i, i', hu, rfl⟩
        exact ⟨⟨(F, i, i'), hu⟩, rfl⟩
    rw [hset]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h2
  simp only [Fintype.card_fin] at h2
  omega

/-- El vector (1, …, 1) está en la red: todos los sitios en la casilla (1, 1). -/
theorem md_uno_mem (D : Diagrama) : (fun _ => (1 : ℤ)) ∈ md_Lat D := by
  intro F α β _
  rfl

/-! ## 16. Los índices de la red base como puntos enteros -/

/-- Los puntos enteros del lado m: posiciones de sitios en el tablero y líneas físicas de las variables. -/
noncomputable def md_I (D : Diagrama) (c : ℝ) {r : ℕ} (b : Fin r → Fin D.q × Fin 2 → ℤ) (M m : ℕ) :
    Finset (Fin r ⊕ (fb_base D c).τ → ℤ) :=
  (md_caja (Fin r ⊕ (fb_base D c).τ) (M * m)).filter fun Y =>
    (∀ κ, 0 ≤ md_zb b (fun k => Y (.inl k)) κ ∧ md_zb b (fun k => Y (.inl k)) κ ≤ (m : ℤ) - 1) ∧
      ∀ u, Y (.inr u) ∈ lineasFis m ((fb_base D c).fam u)

theorem md_coord_mem {D : Diagrama} {c : ℝ} {m : ℕ} {zs : Bool → ℤ}
    {p : (Fin D.q → Fin m × Fin m) × ((fb_base D c).τ → ℤ)} (hp : p ∈ (fb_base D c).idx m zs) :
    md_coord p.1 ∈ md_Lat D := by
  rw [fb_Red.mem_idx] at hp
  intro F α β h
  have := hp.2.1 ⟨(F, α, β), h⟩
  simpa [fb_base, fb_Ec.cumple, fb_lin, md_coord] using this

theorem md_lineas_cota (m : ℕ) (F : Fam) (w : ℤ) (h : w ∈ lineasFis m F) :
    -(2 * (m : ℤ)) ≤ w ∧ w ≤ 2 * m := by
  cases F <;> simp only [lineasFis, mem_Ico, mem_Ioo] at h <;> omega

/-- La suma sobre los índices de la red base es la suma sobre los puntos enteros. -/
theorem md_suma_red (D : Diagrama) (c : ℝ) (zs : Bool → ℤ) {r : ℕ} (b : Fin r → Fin D.q × Fin 2 → ℤ)
    (hmem : ∀ y : Fin r → ℤ, md_zb b y ∈ md_Lat D)
    (hspan : ∀ z ∈ md_Lat D, ∃ y : Fin r → ℤ, z = md_zb b y)
    (huniq : ∀ y y' : Fin r → ℤ, md_zb b y = md_zb b y' → y = y')
    (M : ℕ) (hM2 : 2 ≤ M)
    (hM : ∀ (m : ℕ) (y : Fin r → ℤ), (∀ κ, 0 ≤ md_zb b y κ ∧ md_zb b y κ ≤ (m : ℤ) - 1) →
      ∀ k, |y k| ≤ ((M * m : ℕ) : ℤ))
    (m : ℕ) (G : (Fin D.q → Fin m × Fin m) × ((fb_base D c).τ → ℤ) → ℝ)
    (g : (Fin r ⊕ (fb_base D c).τ → ℤ) → ℝ)
    (hG : ∀ p ∈ (fb_base D c).idx m zs, ∀ Y : Fin r ⊕ (fb_base D c).τ → ℤ,
      md_zb b (fun k => Y (.inl k)) = md_coord p.1 → (∀ u, Y (.inr u) = p.2 u) → G p = g Y) :
    ∑ p ∈ (fb_base D c).idx m zs, G p = ∑ Y ∈ md_I D c b M m, g Y := by
  classical
  have hy : ∀ p ∈ (fb_base D c).idx m zs, ∃ y : Fin r → ℤ, md_coord p.1 = md_zb b y :=
    fun p hp => hspan _ (md_coord_mem hp)
  let fwd : ∀ p ∈ (fb_base D c).idx m zs, Fin r ⊕ (fb_base D c).τ → ℤ := fun p hp =>
    Sum.elim (Classical.choose (hy p hp)) p.2
  have hfwd1 : ∀ p hp, md_zb b (fun k => fwd p hp (.inl k)) = md_coord p.1 := by
    intro p hp
    exact (Classical.choose_spec (hy p hp)).symm
  have hcoord : ∀ p : (Fin D.q → Fin m × Fin m) × ((fb_base D c).τ → ℤ), ∀ κ,
      0 ≤ md_coord p.1 κ ∧ md_coord p.1 κ ≤ (m : ℤ) - 1 := by
    intro p κ
    obtain ⟨α, e⟩ := κ
    have h1 := (p.1 α).1.isLt
    have h2 := (p.1 α).2.isLt
    fin_cases e <;> simp [md_coord] <;> omega
  refine sum_bij fwd ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := (fb_Red.mem_idx _).mp hp
    rw [md_I, mem_filter]
    refine ⟨?_, ?_, fun u => hp'.1 u⟩
    · unfold md_caja
      rw [Fintype.mem_piFinset]
      rintro (k | u)
      · rw [mem_Icc, ← abs_le]
        have := hM m (fun k => fwd p hp (.inl k)) (fun κ => by rw [hfwd1 p hp]; exact hcoord p κ) k
        refine this.trans ?_
        push_cast
        exact le_refl _
      · rw [mem_Icc]
        have := md_lineas_cota m _ _ (hp'.1 u)
        have hm : (2 * (m : ℤ)) ≤ ((M * m : ℕ) : ℤ) := by push_cast; nlinarith
        simp only [fwd, Sum.elim_inr]
        constructor <;> linarith [this.1, this.2]
    · intro κ
      rw [hfwd1 p hp]
      exact hcoord p κ
  · intro p hp p' hp' he
    have h1 : md_coord p.1 = md_coord p'.1 := by rw [← hfwd1 p hp, ← hfwd1 p' hp', he]
    have h2 : p.2 = p'.2 := by
      funext u
      have := congrFun he (.inr u)
      simpa [fwd] using this
    have h3 : p.1 = p'.1 := by
      funext α
      have a0 := congrFun h1 (α, 0)
      have a1 := congrFun h1 (α, 1)
      simp only [md_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Nat.cast_inj] at a0 a1
      exact Prod.ext (Fin.ext a0) (Fin.ext a1)
    exact Prod.ext h3 h2
  · intro Y hY
    rw [md_I, mem_filter] at hY
    obtain ⟨-, hz, hw⟩ := hY
    let pos : Fin D.q → Fin m × Fin m := fun α =>
      (⟨(md_zb b (fun k => Y (.inl k)) (α, 0)).toNat, by have := hz (α, 0); omega⟩,
        ⟨(md_zb b (fun k => Y (.inl k)) (α, 1)).toNat, by have := hz (α, 1); omega⟩)
    have hpc : md_coord pos = md_zb b (fun k => Y (.inl k)) := by
      funext κ
      obtain ⟨α, e⟩ := κ
      have key : md_coord pos (α, e) = ((md_zb b (fun k => Y (.inl k)) (α, e)).toNat : ℤ) := by
        fin_cases e <;> rfl
      rw [key]
      have := hz (α, e)
      omega
    have hp : (pos, fun u => Y (.inr u)) ∈ (fb_base D c).idx m zs := by
      rw [fb_Red.mem_idx]
      refine ⟨hw, ?_, ?_⟩
      · intro t
        have := hmem (fun k => Y (.inl k)) t.1.1 t.1.2.1 t.1.2.2 t.2
        rw [← hpc] at this
        simpa [fb_base, fb_Ec.cumple, fb_lin, md_coord] using this
      · intro s β h
        simp [fb_base] at h
    refine ⟨_, hp, ?_⟩
    funext i
    rcases i with k | u
    · have h1 : md_zb b (fun k => fwd _ hp (.inl k)) = md_zb b (fun k => Y (.inl k)) := (hfwd1 _ hp).trans hpc
      have := huniq _ _ h1
      exact congrFun this k
    · rfl
  · intro p hp
    exact hG p hp _ (hfwd1 p hp) (fun u => rfl)

end ReinasCoste

namespace ReinasCoste

open Finset Matrix

/-! ## 17. Cruces y campo truncado entre líneas que se corresponden -/

theorem md_cr_rel2 (F G : Fam) (β : ℕ) (b' c' b c : ℤ)
    (h1 : -(β : ℤ) ≤ b' - 2 * b ∧ b' - 2 * b ≤ β) (h2 : -(β : ℤ) ≤ c' - 2 * c ∧ c' - 2 * c ≤ β) (k : Bool) :
    -(4 * (β : ℤ)) ≤ md_k k (md_cr F G b' c') - 2 * md_k k (md_cr F G b c) ∧
      md_k k (md_cr F G b' c') - 2 * md_k k (md_cr F G b c) ≤ 4 * β := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := md_coef F G
  have b1 : ∀ x y : ℤ, -2 ≤ x → x ≤ 2 → -(β : ℤ) ≤ y → y ≤ β → -(2 * (β : ℤ)) ≤ x * y ∧ x * y ≤ 2 * β := by
    intro x y hx1 hx2 hy1 hy2
    constructor <;> nlinarith
  cases k
  · simp only [md_k, md_cr]
    have e : (md_al F G).1 * b' + (md_ga F G).1 * c' - 2 * ((md_al F G).1 * b + (md_ga F G).1 * c) =
        (md_al F G).1 * (b' - 2 * b) + (md_ga F G).1 * (c' - 2 * c) := by ring
    rw [e]
    have := b1 _ _ c1 c2 h1.1 h1.2
    have := b1 _ _ c5 c6 h2.1 h2.2
    constructor <;> linarith
  · simp only [md_k, md_cr]
    have e : (md_al F G).2 * b' + (md_ga F G).2 * c' - 2 * ((md_al F G).2 * b + (md_ga F G).2 * c) =
        (md_al F G).2 * (b' - 2 * b) + (md_ga F G).2 * (c' - 2 * c) := by ring
    rw [e]
    have := b1 _ _ c3 c4 h1.1 h1.2
    have := b1 _ _ c7 c8 h2.1 h2.2
    constructor <;> linarith

theorem md_par_cr2 {F G : Fam} (hFG : F ≠ G) (b' c' b c : ℤ)
    (hp1 : F = .D ∨ F = .A → (b' - b) % 2 = 0) (hp2 : G = .D ∨ G = .A → (c' - c) % 2 = 0) :
    ((md_cr F G b' c').1 % 2 = 0 ∧ (md_cr F G b' c').2 % 2 = 0) ↔
      ((md_cr F G b c).1 % 2 = 0 ∧ (md_cr F G b c).2 % 2 = 0) := by
  cases F <;> cases G <;> simp [md_cr, md_al, md_ga] at hFG hp1 hp2 ⊢ <;> omega

/-- Lejos de las paredes, el cruce existe a la vez en los dos tableros. -/
theorem md_ok_equiv {F G : Fam} (hFG : F ≠ G) (n β : ℕ) (b' c' b c : ℤ)
    (h1 : -(β : ℤ) ≤ b' - 2 * b ∧ b' - 2 * b ≤ β) (h2 : -(β : ℤ) ≤ c' - 2 * c ∧ c' - 2 * c ≤ β)
    (hp1 : F = .D ∨ F = .A → (b' - b) % 2 = 0) (hp2 : G = .D ∨ G = .A → (c' - c) % 2 = 0)
    (hfar : ∀ k, (md_k k (md_cr F G b c) < -(4 * (β : ℤ) + 1) ∨ 4 * (β : ℤ) + 1 < md_k k (md_cr F G b c)) ∧
      (md_k k (md_cr F G b c) < 2 * n - 1 - (4 * β + 1) ∨
        2 * (n : ℤ) - 1 + (4 * β + 1) < md_k k (md_cr F G b c))) :
    md_ok (2 * n) (md_cr F G b' c') ↔ md_ok n (md_cr F G b c) := by
  rw [md_ok_iff, md_ok_iff, md_par_cr2 hFG b' c' b c hp1 hp2]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  have hr := md_cr_rel2 F G β b' c' b c h1 h2 k
  have hf := hfar k
  push_cast
  constructor <;> intro h <;> constructor <;> omega

/-- La correspondencia de dos líneas da sus casillas de cruce cercanas. -/
theorem md_cruce_cmp {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) (β : ℕ) (l'₁ l'₂ l₁ l₂ : Fam × ℤ)
    (hc1 : md_Corr β l'₁ l₁) (hc2 : md_Corr β l'₂ l₂)
    (hok : l₁.1 ≠ l₂.1 → (md_ok (2 * n) (md_cr l₁.1 l₂.1 l'₁.2 l'₂.2) ↔ md_ok n (md_cr l₁.1 l₂.1 l₁.2 l₂.2))) :
    |(N : ℝ) * cruceFis N (fun i j => PN i j / N) l'₁ l'₂ -
        (n : ℝ) * cruceFis n (fun i j => Pn i j / n) l₁ l₂| ≤
      (3 * ε + Lp * (2 * (2 * (β : ℝ)) + 1)) / N := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have hC : 0 ≤ (3 * ε + Lp * (2 * (2 * (β : ℝ)) + 1)) / N := by
    have := H.e0; have := H.L0; positivity
  obtain ⟨F₁, a₁⟩ := l₁
  obtain ⟨F₂, a₂⟩ := l₂
  obtain ⟨G₁, a'₁⟩ := l'₁
  obtain ⟨G₂, a'₂⟩ := l'₂
  obtain ⟨e1, hb1, hb1', hp1⟩ := hc1
  obtain ⟨e2, hb2, hb2', hp2⟩ := hc2
  simp only at e1 e2 hb1 hb1' hb2 hb2' hp1 hp2 hok ⊢
  subst e1 e2
  by_cases hF : G₁ = G₂
  · subst hF
    unfold cruceFis
    simp only [if_true, mul_zero, sub_zero, abs_zero]
    exact hC
  · rw [md_cruce PN hF, md_cruce Pn hF]
    have hk := hok hF
    have hr0 := md_cr_rel2 G₁ G₂ β a'₁ a'₂ a₁ a₂ ⟨hb1, hb1'⟩ ⟨hb2, hb2'⟩ false
    have hr1 := md_cr_rel2 G₁ G₂ β a'₁ a'₂ a₁ a₂ ⟨hb1, hb1'⟩ ⟨hb2, hb2'⟩ true
    simp only [md_k] at hr0 hr1
    by_cases h2 : md_ok n (md_cr G₁ G₂ a₁ a₂)
    · have h1 : md_ok N (md_cr G₁ G₂ a'₁ a'₂) := by rw [H.hN]; exact hk.mpr h2
      rw [if_pos h1, if_pos h2]
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
      have hNz : (N : ℤ) = 2 * n := by rw [H.hN]; push_cast; ring
      have hm := md_masa_cmp H (2 * (β : ℤ)) (i' := (md_cr G₁ G₂ a'₁ a'₂).1 / 2)
        (j' := (md_cr G₁ G₂ a'₁ a'₂).2 / 2) (i := (md_cr G₁ G₂ a₁ a₂).1 / 2)
        (j := (md_cr G₁ G₂ a₁ a₂).2 / 2)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rw [mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hn.ne']
      refine hm.trans (le_of_eq ?_)
      push_cast
      ring
    · have h1 : ¬ md_ok N (md_cr G₁ G₂ a'₁ a'₂) := by rw [H.hN]; exact fun h => h2 (hk.mp h)
      rw [if_neg h1, if_neg h2, mul_zero, mul_zero, sub_zero, abs_zero]
      exact hC

/-- El campo truncado en una línea física es la entrada de la matriz. -/
theorem md_campo_ent (m : ℕ) (x : Fin m → Fin m → ℝ) (θ : ℝ) (S : ℕ) (a b : LinFis m) :
    (m : ℝ) * campoTrunc m x θ S a.1 b.1 = (m : ℝ) * proyFis m a.1 b.1 + (m : ℝ) * HFis m x a.1 b.1 -
      θ * ∑ s ∈ range S, (m : ℝ) * (matH m x * matR m x θ ^ s * matH m x) a b := by
  unfold campoTrunc nucleoDe
  rw [dif_pos ⟨a.2, b.2⟩]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, matE, matH,
    Matrix.of_apply]
  rw [← mul_sum]
  ring

theorem md_proy_esc (m : ℕ) (hm : 0 < m) (l l' : Fam × ℤ) :
    (m : ℝ) * proyFis m l l' = signoAx l.1 * signoAx l'.1 / 2 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold proyFis
  field_simp
  ring

end ReinasCoste

namespace ReinasCoste

open Finset Matrix

/-! ## 18. El campo truncado y sus capas entre líneas que se corresponden -/

/-- Hipótesis analíticas comunes a los dos tableros: brechas, filas y entradas de H. -/
structure md_Ana (n N : ℕ) (Pn : Fin n → Fin n → ℝ) (PN : Fin N → Fin N → ℝ) (c₀ θ A : ℝ) : Prop where
  bn : BrechaFis c₀ 5 n (fun i j => Pn i j / n)
  bN : BrechaFis c₀ 5 N (fun i j => PN i j / N)
  c1 : c₀ ≤ 1
  t0 : 0 < θ
  t5 : θ ≤ 1 / 5
  rn : ∀ a, ∑ b, |matH n (fun i j => Pn i j / n) a b| ≤ A
  en : ∀ a b, |matH n (fun i j => Pn i j / n) a b| ≤ A / n
  rN : ∀ a, ∑ b, |matH N (fun i j => PN i j / N) a b| ≤ A
  eN : ∀ a b, |matH N (fun i j => PN i j / N) a b| ≤ A / N

theorem md_campo_cmp {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) {c₀ θ A : ℝ} (G : md_Ana n N Pn PN c₀ θ A) (β : ℕ)
    (a' b' : LinFis N) (a b : LinFis n) (ha : md_Corr β a'.1 a.1) (hb : md_Corr β b'.1 b.1)
    (hok : a.1.1 ≠ b.1.1 → (md_ok (2 * n) (md_cr a.1.1 b.1.1 a'.1.2 b'.1.2) ↔
      md_ok n (md_cr a.1.1 b.1.1 a.1.2 b.1.2))) (S : ℕ) :
    |(N : ℝ) * campoTrunc N (fun i j => PN i j / N) θ S a'.1 b'.1 -
        (n : ℝ) * campoTrunc n (fun i j => Pn i j / n) θ S a.1 b.1| ≤
      (3 * ε + Lp * (2 * (2 * (β : ℝ)) + 1)) / N + θ * ∑ s ∈ range S, md_Gam K Lp ε β c₀ θ A s / n := by
  have hN0 : 0 < N := by rw [H.hN]; have := H.hn; omega
  rw [md_campo_ent, md_campo_ent]
  have hpa : (N : ℝ) * proyFis N a'.1 b'.1 = (n : ℝ) * proyFis n a.1 b.1 := by
    rw [md_proy_esc N hN0, md_proy_esc n H.hn, ha.1, hb.1]
  have hH : (N : ℝ) * HFis N (fun i j => PN i j / N) a'.1 b'.1 -
        (n : ℝ) * HFis n (fun i j => Pn i j / n) a.1 b.1 =
      (N : ℝ) * cruceFis N (fun i j => PN i j / N) a'.1 b'.1 -
        (n : ℝ) * cruceFis n (fun i j => Pn i j / n) a.1 b.1 := by
    unfold HFis
    rw [mul_add, mul_add, hpa]
    ring
  have hc := md_cruce_cmp H β a'.1 b'.1 a.1 b.1 ha hb (by
    intro h
    have e1 := ha.1
    have e2 := hb.1
    exact hok h)
  have hY : ∀ s, |(N : ℝ) * (matH N (fun i j => PN i j / N) * matR N (fun i j => PN i j / N) θ ^ s *
      matH N (fun i j => PN i j / N)) a' b' - (n : ℝ) * (matH n (fun i j => Pn i j / n) *
        matR n (fun i j => Pn i j / n) θ ^ s * matH n (fun i j => Pn i j / n)) a b| ≤
      md_Gam K Lp ε β c₀ θ A s / n :=
    fun s => md_Ycmp H G.bn G.bN G.c1 G.t0 G.t5 G.rn G.en G.rN G.eN β a' b' a b ha hb s
  have hsum : |∑ s ∈ range S, (N : ℝ) * (matH N (fun i j => PN i j / N) * matR N (fun i j => PN i j / N) θ ^ s *
      matH N (fun i j => PN i j / N)) a' b' - ∑ s ∈ range S, (n : ℝ) * (matH n (fun i j => Pn i j / n) *
        matR n (fun i j => Pn i j / n) θ ^ s * matH n (fun i j => Pn i j / n)) a b| ≤
      ∑ s ∈ range S, md_Gam K Lp ε β c₀ θ A s / n := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hY s)
  have e : (N : ℝ) * proyFis N a'.1 b'.1 + (N : ℝ) * HFis N (fun i j => PN i j / N) a'.1 b'.1 -
      θ * ∑ s ∈ range S, (N : ℝ) * (matH N (fun i j => PN i j / N) * matR N (fun i j => PN i j / N) θ ^ s *
        matH N (fun i j => PN i j / N)) a' b' -
      ((n : ℝ) * proyFis n a.1 b.1 + (n : ℝ) * HFis n (fun i j => Pn i j / n) a.1 b.1 -
      θ * ∑ s ∈ range S, (n : ℝ) * (matH n (fun i j => Pn i j / n) * matR n (fun i j => Pn i j / n) θ ^ s *
        matH n (fun i j => Pn i j / n)) a b) =
      ((N : ℝ) * cruceFis N (fun i j => PN i j / N) a'.1 b'.1 -
        (n : ℝ) * cruceFis n (fun i j => Pn i j / n) a.1 b.1) -
      θ * (∑ s ∈ range S, (N : ℝ) * (matH N (fun i j => PN i j / N) * matR N (fun i j => PN i j / N) θ ^ s *
        matH N (fun i j => PN i j / N)) a' b' - ∑ s ∈ range S, (n : ℝ) * (matH n (fun i j => Pn i j / n) *
        matR n (fun i j => Pn i j / n) θ ^ s * matH n (fun i j => Pn i j / n)) a b) := by
    rw [← hH, hpa]
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add hc ?_)
  rw [abs_mul, abs_of_pos G.t0]
  exact mul_le_mul_of_nonneg_left hsum G.t0.le

theorem md_capa_ent (m : ℕ) (x : Fin m → Fin m → ℝ) (θ : ℝ) (S : ℕ) (a b : LinFis m) :
    (m : ℝ) * campoTrunc m x θ (S + 1) a.1 b.1 - (m : ℝ) * campoTrunc m x θ S a.1 b.1 =
      -θ * ((m : ℝ) * (matH m x * matR m x θ ^ S * matH m x) a b) := by
  rw [md_campo_ent, md_campo_ent, sum_range_succ]
  ring

theorem md_capa_cmp {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ}
    {K Lp ε : ℝ} (H : md_Dos n N Pn PN p K Lp ε) {c₀ θ A : ℝ} (G : md_Ana n N Pn PN c₀ θ A) (β : ℕ)
    (a' b' : LinFis N) (a b : LinFis n) (ha : md_Corr β a'.1 a.1) (hb : md_Corr β b'.1 b.1) (S : ℕ) :
    |((N : ℝ) * campoTrunc N (fun i j => PN i j / N) θ (S + 1) a'.1 b'.1 -
        (N : ℝ) * campoTrunc N (fun i j => PN i j / N) θ S a'.1 b'.1) -
      ((n : ℝ) * campoTrunc n (fun i j => Pn i j / n) θ (S + 1) a.1 b.1 -
        (n : ℝ) * campoTrunc n (fun i j => Pn i j / n) θ S a.1 b.1)| ≤ θ * (md_Gam K Lp ε β c₀ θ A S / n) := by
  rw [md_capa_ent, md_capa_ent, ← mul_sub, abs_mul, abs_neg, abs_of_pos G.t0]
  exact mul_le_mul_of_nonneg_left (md_Ycmp H G.bn G.bN G.c1 G.t0 G.t5 G.rn G.en G.rN G.eN β a' b' a b ha hb S)
    G.t0.le

/-! ## 19. La envolvente (1 + s)³ ρ^s -/

theorem md_B_env {c₀ θ A : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5) (hA : 0 ≤ A)
    (t : ℕ) : md_B c₀ θ A t ≤ (1 + 4 * θ * A) * (1 + t) * (1 - θ * c₀) ^ t := by
  set ρ := 1 - θ * c₀ with hρ
  have hρ4 : 4 / 5 ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  unfold md_B
  rw [← hρ]
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    simp
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hk := pow_nonneg hρ0 k
    have e : ρ ^ (k + 1) = ρ ^ k * ρ := pow_succ ρ k
    rw [e]
    have h1 : 3 * θ * A * ((k + 1 : ℕ) : ℝ) * ρ ^ k ≤ 4 * θ * A * ((k + 1 : ℕ) : ℝ) * (ρ ^ k * ρ) := by
      have h0 : 0 ≤ θ * A * ((k + 1 : ℕ) : ℝ) * ρ ^ k := by positivity
      nlinarith
    have h3 : 0 ≤ ρ ^ k * ρ := by positivity
    push_cast at h1 ⊢
    have h4 : 0 ≤ ((k : ℝ) + 1) * (ρ ^ k * ρ) + 4 * θ * A * (ρ ^ k * ρ) := by positivity
    have e2 : (1 + 4 * θ * A) * (1 + ((k : ℝ) + 1)) * (ρ ^ k * ρ) - (ρ ^ k * ρ + 4 * θ * A * ((k : ℝ) + 1) *
        (ρ ^ k * ρ)) = ((k : ℝ) + 1) * (ρ ^ k * ρ) + 4 * θ * A * (ρ ^ k * ρ) := by ring
    linarith

theorem md_conv_env {c₀ θ A : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5) (hA : 0 ≤ A)
    (s : ℕ) : ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s - 1 - i) ≤
      2 * (1 + 4 * θ * A) ^ 2 * (1 + s) ^ 3 * (1 - θ * c₀) ^ s := by
  set ρ := 1 - θ * c₀ with hρ
  have hρ4 : 4 / 5 ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  set E := 1 + 4 * θ * A with hE
  have hE0 : 0 ≤ E := by positivity
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
    positivity
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have hterm : ∀ i ∈ range (k + 1), md_B c₀ θ A i * md_B c₀ θ A (k + 1 - 1 - i) ≤
        E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k := by
      intro i hi
      have hi' := mem_range.mp hi
      have h1 := md_B_env hc hc1 hθ hθ5 hA i
      have h2 := md_B_env hc hc1 hθ hθ5 hA (k + 1 - 1 - i)
      rw [← hρ, ← hE] at h1 h2
      have e : k + 1 - 1 - i = k - i := by omega
      rw [e] at h2 ⊢
      have hp : ρ ^ i * ρ ^ (k - i) = ρ ^ k := by rw [← pow_add]; congr 1; omega
      have hb1 : 0 ≤ md_B c₀ θ A i := md_B_nonneg hc.le hc1 hθ hθ5 hA i
      have hb2 : 0 ≤ md_B c₀ θ A (k - i) := md_B_nonneg hc.le hc1 hθ hθ5 hA (k - i)
      have hik : ((k - i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k i
      have hi1 : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
      calc md_B c₀ θ A i * md_B c₀ θ A (k - i)
          ≤ (E * (1 + i) * ρ ^ i) * (E * (1 + (k - i : ℕ)) * ρ ^ (k - i)) :=
            mul_le_mul h1 h2 hb2 (by positivity)
        _ = E ^ 2 * ((1 + i) * (1 + (k - i : ℕ))) * (ρ ^ i * ρ ^ (k - i)) := by ring
        _ ≤ E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k := by
            rw [hp]
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ0 k)
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg E)
            push_cast
            nlinarith
    calc ∑ i ∈ range (k + 1), md_B c₀ θ A i * md_B c₀ θ A (k + 1 - 1 - i)
        ≤ ∑ _i ∈ range (k + 1), E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k := sum_le_sum hterm
      _ = ((k + 1 : ℕ) : ℝ) * (E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 2 * E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 3 * ρ ^ (k + 1) := by
          rw [pow_succ ρ k]
          have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hq : 0 ≤ E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k := by positivity
          have this : ((k + 1 : ℕ) : ℝ) ≤ 1 + ((k + 1 : ℕ) : ℝ) := by linarith
          have hq2 : 0 ≤ (1 + ((k + 1 : ℕ) : ℝ)) * (E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k) := by
            positivity
          calc ((k + 1 : ℕ) : ℝ) * (E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k)
              ≤ (1 + ((k + 1 : ℕ) : ℝ)) * (E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k) :=
                mul_le_mul_of_nonneg_right this hq
            _ = 1 * ((1 + ((k + 1 : ℕ) : ℝ)) * (E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k)) := by ring
            _ ≤ (2 * ρ) * ((1 + ((k + 1 : ℕ) : ℝ)) * (E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 2 * ρ ^ k)) :=
                mul_le_mul_of_nonneg_right (by linarith) hq2
            _ = 2 * E ^ 2 * (1 + ((k + 1 : ℕ) : ℝ)) ^ 3 * (ρ ^ k * ρ) := by ring

/-- La constante de la envolvente de md_Gam. -/
noncomputable def md_CG (K Lp ε : ℝ) (β : ℕ) (θ A : ℝ) : ℝ :=
  2 * A * (md_C1 K Lp ε β + md_C2 K Lp ε β) * (1 + 4 * θ * A) +
    24 * θ * A ^ 2 * md_C1 K Lp ε 2 * (1 + 4 * θ * A) ^ 2

theorem md_Gam_env {K Lp ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (β : ℕ) {c₀ θ A : ℝ} (hc : 0 < c₀)
    (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5) (hA : 0 ≤ A) (s : ℕ) :
    md_Gam K Lp ε β c₀ θ A s ≤ md_CG K Lp ε β θ A * ((1 + s) ^ 3 * (1 - θ * c₀) ^ s) := by
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith
  have h1 := md_B_env hc hc1 hθ hθ5 hA s
  have h2 := md_conv_env hc hc1 hθ hθ5 hA s
  have hC1 : 0 ≤ md_C1 K Lp ε β := by
    unfold md_C1; have := md_C2_nonneg hK hL he β; linarith
  have hC1' : 0 ≤ md_C1 K Lp ε 2 := by
    unfold md_C1; have := md_C2_nonneg hK hL he 2; linarith
  have hC2 := md_C2_nonneg hK hL he β
  have hs1 : (1 + (s : ℝ)) ≤ (1 + s) ^ 3 := by
    have h1' : (1 : ℝ) ≤ 1 + s := by have := Nat.cast_nonneg (α := ℝ) s; linarith
    have h2' : (1 : ℝ) ≤ (1 + s) ^ 2 := one_le_pow₀ h1'
    calc (1 + (s : ℝ)) = (1 + s) * 1 := by ring
      _ ≤ (1 + s) * (1 + s) ^ 2 := mul_le_mul_of_nonneg_left h2' (by linarith)
      _ = (1 + s) ^ 3 := by ring
  unfold md_Gam md_CG
  have hp := pow_nonneg hρ0 s
  have a1 : 2 * A * md_B c₀ θ A s * (md_C1 K Lp ε β + md_C2 K Lp ε β) ≤
      2 * A * (md_C1 K Lp ε β + md_C2 K Lp ε β) * (1 + 4 * θ * A) * ((1 + s) ^ 3 * (1 - θ * c₀) ^ s) := by
    have h3 : md_B c₀ θ A s ≤ (1 + 4 * θ * A) * ((1 + s) ^ 3 * (1 - θ * c₀) ^ s) := by
      refine h1.trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hs1 hp
    have h4 : 0 ≤ 2 * A * (md_C1 K Lp ε β + md_C2 K Lp ε β) := by positivity
    calc 2 * A * md_B c₀ θ A s * (md_C1 K Lp ε β + md_C2 K Lp ε β)
        = (2 * A * (md_C1 K Lp ε β + md_C2 K Lp ε β)) * md_B c₀ θ A s := by ring
      _ ≤ (2 * A * (md_C1 K Lp ε β + md_C2 K Lp ε β)) * ((1 + 4 * θ * A) * ((1 + s) ^ 3 * (1 - θ * c₀) ^ s)) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  have a2 : 12 * θ * A ^ 2 * md_C1 K Lp ε 2 * ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s - 1 - i) ≤
      24 * θ * A ^ 2 * md_C1 K Lp ε 2 * (1 + 4 * θ * A) ^ 2 * ((1 + s) ^ 3 * (1 - θ * c₀) ^ s) := by
    have h4 : 0 ≤ 12 * θ * A ^ 2 * md_C1 K Lp ε 2 := by positivity
    calc 12 * θ * A ^ 2 * md_C1 K Lp ε 2 * ∑ i ∈ range s, md_B c₀ θ A i * md_B c₀ θ A (s - 1 - i)
        ≤ 12 * θ * A ^ 2 * md_C1 K Lp ε 2 * (2 * (1 + 4 * θ * A) ^ 2 * (1 + s) ^ 3 * (1 - θ * c₀) ^ s) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
  linarith

theorem md_env_sum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Summable fun s : ℕ => (1 + (s : ℝ)) ^ 3 * ρ ^ s := by
  have hn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have s0 := summable_pow_mul_geometric_of_norm_lt_one 0 hn
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have s3 := summable_pow_mul_geometric_of_norm_lt_one 3 hn
  have := ((s0.add (s1.mul_left 3)).add (s2.mul_left 3)).add s3
  convert this using 1
  funext s
  simp only [pow_zero, one_mul, pow_one, Pi.add_apply]
  ring

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 20. Líneas de las ranuras en los puntos enteros y paredes -/

section Paredes

variable {D : Diagrama} {r : ℕ}

/-- La línea de familia F de una ranura en un punto entero. -/
noncomputable def md_lin (b : Fin r → Fin D.q × Fin 2 → ℤ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) (F : Fam) :
    fb_Ran D → ℤ :=
  Sum.elim (fun α => idx F (md_zb b (fun k => Y (.inl k)) (α, 0)) (md_zb b (fun k => Y (.inl k)) (α, 1)))
    (fun u => Y (.inr u))

/-- Coeficientes de la coordenada κ de los sitios. -/
noncomputable def md_cz (b : Fin r → Fin D.q × Fin 2 → ℤ) (κ : Fin D.q × Fin 2) : Fin r ⊕ (fb_base D 1).τ → ℤ :=
  Sum.elim (fun k => b k κ) (fun _ => 0)

/-- Coeficientes de la variable u. -/
noncomputable def md_cu (u : (fb_base D 1).τ) : Fin r ⊕ (fb_base D 1).τ → ℤ :=
  Sum.elim (fun _ => 0) (fun u' => if u' = u then 1 else 0)

/-- Coeficientes de la línea de una ranura. -/
noncomputable def md_cl (b : Fin r → Fin D.q × Fin 2 → ℤ) (F : Fam) : fb_Ran D → Fin r ⊕ (fb_base D 1).τ → ℤ :=
  Sum.elim (fun α => Sum.elim (fun k => idx F (b k (α, 0)) (b k (α, 1))) (fun _ => 0)) (fun u => md_cu u)

theorem md_sum_sum (c Y : Fin r ⊕ (fb_base D 1).τ → ℤ) :
    ∑ i, c i * Y i = ∑ k, c (.inl k) * Y (.inl k) + ∑ u, c (.inr u) * Y (.inr u) :=
  Fintype.sum_sum_type _

theorem md_val_cz (b : Fin r → Fin D.q × Fin 2 → ℤ) (κ : Fin D.q × Fin 2) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) :
    ∑ i, md_cz b κ i * Y i = md_zb b (fun k => Y (.inl k)) κ := by
  rw [md_sum_sum]
  simp only [md_cz, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, md_zb]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem md_val_cu (u : (fb_base D 1).τ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) :
    ∑ i, md_cu u i * Y i = Y (.inr u) := by
  rw [md_sum_sum]
  simp [md_cu]

theorem md_idx_sum (F : Fam) (y x x' : Fin r → ℤ) :
    idx F (∑ k, y k * x k) (∑ k, y k * x' k) = ∑ k, idx F (x k) (x' k) * y k := by
  cases F <;> simp only [idx, ← sum_add_distrib, ← sum_sub_distrib] <;>
    exact sum_congr rfl fun k _ => by ring

theorem md_val_cl (b : Fin r → Fin D.q × Fin 2 → ℤ) (F : Fam) (sl : fb_Ran D)
    (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) : ∑ i, md_cl b F sl i * Y i = md_lin b Y F sl := by
  rcases sl with α | u
  · rw [md_sum_sum]
    simp only [md_cl, md_lin, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero, md_zb]
    rw [md_idx_sum]
  · simp only [md_cl, md_lin, Sum.elim_inr]
    exact md_val_cu u Y

/-- Lejos de una pared: v no está en [w − L, w + L]. -/
def md_lejos (v w L : ℤ) : Prop := v < w - L ∨ w + L < v

instance md_lejos_dec (v w L : ℤ) : Decidable (md_lejos v w L) := by unfold md_lejos; infer_instance

/-- Las dos líneas físicas extremas de cada familia. -/
def md_bordes (F : Fam) (n : ℕ) : ℤ × ℤ :=
  match F with
  | .R => (0, (n : ℤ) - 1)
  | .C => (0, (n : ℤ) - 1)
  | .D => (-((n : ℤ) - 1), (n : ℤ) - 1)
  | .A => (0, 2 * (n : ℤ) - 2)

/-- Las paredes: coordenadas de sitios, variables y coordenadas dobles de los cruces. -/
abbrev md_W (D : Diagrama) := (Fin D.q × Fin 2) ⊕ ((fb_base D 1).τ ⊕ ({p // p ∈ fb_FP D} × Bool))

variable (hv : D.Valido)

/-- Los coeficientes de una pared. -/
noncomputable def md_cw (b : Fin r → Fin D.q × Fin 2 → ℤ) : md_W D → Fin r ⊕ (fb_base D 1).τ → ℤ
  | .inl κ => md_cz b κ
  | .inr (.inl u) => md_cu u
  | .inr (.inr (q, kk)) => fun i =>
      md_k kk (md_al (fb_fq D q.1 false) (fb_fq D q.1 true)) *
        md_cl b (fb_fq D q.1 false) (fb_sl D hv q false) i +
      md_k kk (md_ga (fb_fq D q.1 false) (fb_fq D q.1 true)) * md_cl b (fb_fq D q.1 true) (fb_sl D hv q true) i

/-- Las dos posiciones de cada pared en el lado n. -/
noncomputable def md_cen (n : ℕ) : md_W D → ℤ × ℤ
  | .inl _ => (0, (n : ℤ) - 1)
  | .inr (.inl u) => md_bordes ((fb_base D 1).fam u) n
  | .inr (.inr _) => (0, 2 * (n : ℤ) - 1)

/-- Paredes activas: las de cruces sólo si las familias son distintas. -/
def md_act : md_W D → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (q, _)) => fb_fq D q.1 false ≠ fb_fq D q.1 true

/-- Punto bueno: lejos de todas las paredes activas. -/
def md_Bueno (b : Fin r → Fin D.q × Fin 2 → ℤ) (n : ℕ) (L : ℤ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) : Prop :=
  ∀ w : md_W D, md_act w → md_lejos (∑ i, md_cw hv b w i * Y i) (md_cen n w).1 L ∧
    md_lejos (∑ i, md_cw hv b w i * Y i) (md_cen n w).2 L

theorem md_val_cr (b : Fin r → Fin D.q × Fin 2 → ℤ) (q : {p // p ∈ fb_FP D}) (kk : Bool)
    (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) :
    ∑ i, md_cw hv b (.inr (.inr (q, kk))) i * Y i =
      md_k kk (md_cr (fb_fq D q.1 false) (fb_fq D q.1 true)
        (md_lin b Y (fb_fq D q.1 false) (fb_sl D hv q false))
        (md_lin b Y (fb_fq D q.1 true) (fb_sl D hv q true))) := by
  simp only [md_cw, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, md_val_cl]
  cases kk <;> simp [md_k, md_cr]

end Paredes

/-! ## 21. Hay pocos puntos malos -/

section Malos

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]

theorem md_malos (coef : W → ι → ℤ) (cen : W → ℤ × ℤ) (act : W → Prop) [DecidablePred act]
    (hact : ∀ w, act w → ∃ i, coef w i ≠ 0) (L R : ℕ) :
    ((md_caja ι R).filter fun Y : ι → ℤ => ¬ ∀ w, act w → md_lejos (∑ i, coef w i * Y i) (cen w).1 L ∧
      md_lejos (∑ i, coef w i * Y i) (cen w).2 L).card * (2 * R + 1) ≤
      Fintype.card W * (2 * (2 * L + 1) * (2 * R + 1) ^ Fintype.card ι) := by
  classical
  let strip : W → ℤ → Finset (ι → ℤ) := fun w c =>
    (md_caja ι R).filter fun y => -(L : ℤ) ≤ ∑ i, coef w i * y i - c ∧ ∑ i, coef w i * y i - c ≤ L
  have hsub : ((md_caja ι R).filter fun Y : ι → ℤ => ¬ ∀ w, act w → md_lejos (∑ i, coef w i * Y i) (cen w).1 L ∧
      md_lejos (∑ i, coef w i * Y i) (cen w).2 L) ⊆
      (univ.filter act).biUnion fun w => strip w (cen w).1 ∪ strip w (cen w).2 := by
    intro Y hY
    rw [mem_filter] at hY
    obtain ⟨hYc, hY⟩ := hY
    push_neg at hY
    obtain ⟨w, hw, hn⟩ := hY
    rw [mem_biUnion]
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩, ?_⟩
    rw [mem_union]
    by_cases h1 : md_lejos (∑ i, coef w i * Y i) (cen w).1 L
    · right
      have h2 := hn h1
      unfold md_lejos at h2
      push_neg at h2
      exact mem_filter.mpr ⟨hYc, by omega, by omega⟩
    · left
      unfold md_lejos at h1
      push_neg at h1
      exact mem_filter.mpr ⟨hYc, by omega, by omega⟩
  have hstrip : ∀ w, act w → ∀ c,
      (strip w c).card * (2 * R + 1) ≤ (2 * L + 1) * (2 * R + 1) ^ Fintype.card ι := by
    intro w hw c
    obtain ⟨i₀, hi₀⟩ := hact w hw
    exact md_franja (coef w) i₀ hi₀ c L R
  calc _ ≤ ((univ.filter act).biUnion fun w => strip w (cen w).1 ∪ strip w (cen w).2).card * (2 * R + 1) :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ w ∈ univ.filter act, (strip w (cen w).1 ∪ strip w (cen w).2).card) * (2 * R + 1) :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ (∑ w ∈ univ.filter act, ((strip w (cen w).1).card + (strip w (cen w).2).card)) * (2 * R + 1) :=
        Nat.mul_le_mul_right _ (sum_le_sum fun w _ => card_union_le _ _)
    _ = ∑ w ∈ univ.filter act, ((strip w (cen w).1).card * (2 * R + 1) +
          (strip w (cen w).2).card * (2 * R + 1)) := by
        rw [sum_mul]
        exact sum_congr rfl fun w _ => by ring
    _ ≤ ∑ _w ∈ univ.filter act, (2 * (2 * L + 1) * (2 * R + 1) ^ Fintype.card ι) := by
        refine sum_le_sum fun w hw => ?_
        have hw' := (mem_filter.mp hw).2
        have := hstrip w hw' (cen w).1
        have := hstrip w hw' (cen w).2
        linarith
    _ ≤ ∑ _w : W, (2 * (2 * L + 1) * (2 * R + 1) ^ Fintype.card ι) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = Fintype.card W * (2 * (2 * L + 1) * (2 * R + 1) ^ Fintype.card ι) := by
        rw [sum_const, card_univ, smul_eq_mul]

end Malos

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 22. Las paredes activas no son constantes -/

theorem md_ex_ne {ι : Type*} [Fintype ι] (c v : ι → ℤ) (h : ∑ i, c i * v i ≠ 0) : ∃ i, c i ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  simp [hc]

theorem md_al_cero {F G : Fam} (h : F ≠ G) (k : Bool) (hk : md_k k (md_al F G) = 0) :
    md_k k (md_ga F G) = 2 ∧ idx G 1 1 = 1 := by
  cases F <;> cases G <;> cases k <;> simp [md_k, md_al, md_ga, idx] at h hk ⊢

theorem md_ga_cero' {F G : Fam} (h : F ≠ G) (k : Bool) (hk : md_k k (md_ga F G) = 0) :
    md_k k (md_al F G) = 2 ∧ idx F 1 1 = 1 := by
  cases F <;> cases G <;> cases k <;> simp [md_k, md_al, md_ga, idx] at h hk ⊢

theorem md_cr_unos {F G : Fam} (h : F ≠ G) (k : Bool) : md_k k (md_cr F G (idx F 1 1) (idx G 1 1)) = 2 := by
  have := (md_cr_iff h 1 1 (idx F 1 1) (idx G 1 1)).mp ⟨rfl, rfl⟩
  rw [this]
  cases k <;> rfl

section NoConst

variable {D : Diagrama} {r : ℕ} (hv : D.Valido)

/-- El punto con todos los sitios trasladados por y₁ y las variables en cero. -/
def md_v1 (y₁ : Fin r → ℤ) : Fin r ⊕ (fb_base D 1).τ → ℤ := Sum.elim y₁ (fun _ => 0)

/-- El punto unidad de la variable u. -/
noncomputable def md_eu (u : (fb_base D 1).τ) : Fin r ⊕ (fb_base D 1).τ → ℤ :=
  Sum.elim (fun _ => 0) (fun u' => if u' = u then 1 else 0)

theorem md_lin_v1 (b : Fin r → Fin D.q × Fin 2 → ℤ) {y₁ : Fin r → ℤ} (hy : md_zb b y₁ = fun _ => 1) (F : Fam)
    (sl : fb_Ran D) :
    md_lin b (md_v1 y₁) F sl = Sum.elim (fun _ => idx F 1 1) (fun _ => 0) sl := by
  rcases sl with α | u
  · show idx F (md_zb b y₁ (α, 0)) (md_zb b y₁ (α, 1)) = idx F 1 1
    rw [hy]
  · rfl

theorem md_lin_eu (b : Fin r → Fin D.q × Fin 2 → ℤ) (u : (fb_base D 1).τ) (F : Fam) (sl : fb_Ran D) :
    md_lin b (md_eu u) F sl = Sum.elim (fun _ => 0) (fun u' => if u' = u then 1 else 0) sl := by
  rcases sl with α | u'
  · show idx F (md_zb b (fun _ => 0) (α, 0)) (md_zb b (fun _ => 0) (α, 1)) = 0
    simp only [md_zb, zero_mul, sum_const_zero]
    cases F <;> simp [idx]
  · rfl

/-- Cada pared activa tiene algún coeficiente no nulo. -/
theorem md_act_ne (b : Fin r → Fin D.q × Fin 2 → ℤ) {y₁ : Fin r → ℤ} (hy : md_zb b y₁ = fun _ => 1) :
    ∀ w : md_W D, md_act w → ∃ i, md_cw hv b w i ≠ 0 := by
  rintro (κ | u | ⟨q, kk⟩) hw
  · apply md_ex_ne _ (md_v1 y₁)
    simp only [md_cw]
    rw [md_val_cz]
    show md_zb b y₁ κ ≠ 0
    rw [hy]
    norm_num
  · refine ⟨.inr u, ?_⟩
    simp [md_cw, md_cu]
  · simp only [md_act] at hw
    set F := fb_fq D q.1 false with hF
    set G := fb_fq D q.1 true with hG
    have hval : ∀ v, ∑ i, md_cw hv b (.inr (.inr (q, kk))) i * v i =
        md_k kk (md_cr F G (md_lin b v F (fb_sl D hv q false)) (md_lin b v G (fb_sl D hv q true))) :=
      fun v => md_val_cr hv b q kk v
    have hcr : ∀ x y : ℤ, md_k kk (md_cr F G x y) = md_k kk (md_al F G) * x + md_k kk (md_ga F G) * y := by
      intro x y
      cases kk <;> rfl
    rcases h1 : fb_sl D hv q false with α | u <;> rcases h2 : fb_sl D hv q true with β | u'
    · apply md_ex_ne _ (md_v1 y₁)
      rw [hval, md_lin_v1 b hy, md_lin_v1 b hy, h1, h2]
      simp only [Sum.elim_inl]
      rw [md_cr_unos hw]
      norm_num
    · by_cases hg : md_k kk (md_ga F G) = 0
      · apply md_ex_ne _ (md_v1 y₁)
        rw [hval, md_lin_v1 b hy, md_lin_v1 b hy, h1, h2]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hcr]
        obtain ⟨ha, hi⟩ := md_ga_cero' hw kk hg
        rw [ha, hi, hg]
        norm_num
      · apply md_ex_ne _ (md_eu u')
        rw [hval, md_lin_eu b u', md_lin_eu b u', h1, h2]
        simp only [Sum.elim_inl, Sum.elim_inr, if_true]
        rw [hcr]
        simpa using hg
    · by_cases ha : md_k kk (md_al F G) = 0
      · apply md_ex_ne _ (md_v1 y₁)
        rw [hval, md_lin_v1 b hy, md_lin_v1 b hy, h1, h2]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hcr]
        obtain ⟨hg, hi⟩ := md_al_cero hw kk ha
        rw [hg, hi, ha]
        norm_num
      · apply md_ex_ne _ (md_eu u)
        rw [hval, md_lin_eu b u, md_lin_eu b u, h1, h2]
        simp only [Sum.elim_inl, Sum.elim_inr, if_true]
        rw [hcr]
        simpa using ha
    · have hfu := fb_sl_fam hv 1 q false h1
      have hfu' := fb_sl_fam hv 1 q true h2
      have hne : u ≠ u' := by
        intro he
        subst he
        apply hw
        rw [hF, hG, ← hfu, ← hfu']
      by_cases hg : md_k kk (md_ga F G) = 0
      · apply md_ex_ne _ (md_eu u)
        rw [hval, md_lin_eu b u, md_lin_eu b u, h1, h2]
        simp only [Sum.elim_inr, if_true, if_neg (Ne.symm hne)]
        rw [hcr]
        obtain ⟨ha, -⟩ := md_ga_cero' hw kk hg
        rw [ha, hg]
        norm_num
      · apply md_ex_ne _ (md_eu u')
        rw [hval, md_lin_eu b u', md_lin_eu b u', h1, h2]
        simp only [Sum.elim_inr, if_true, if_neg hne]
        rw [hcr]
        simpa using hg

end NoConst

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 23. El sumando de la capa en los puntos enteros -/

/-- n veces el campo truncado. -/
noncomputable def md_f (m : ℕ) (P : Fin m → Fin m → ℝ) (θ : ℝ) (S : ℕ) (l l' : Fam × ℤ) : ℝ :=
  (m : ℝ) * campoTrunc m (fun i j => P i j / m) θ S l l'

section Sumando

variable {D : Diagrama} {r : ℕ} (hv : D.Valido) (b : Fin r → Fin D.q × Fin 2 → ℤ)

/-- La línea de la ranura bb del par q en el punto Y. -/
noncomputable def md_sl (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) (q : {p // p ∈ fb_FP D}) (bb : Bool) : Fam × ℤ :=
  (fb_fq D q.1 bb, md_lin b Y (fb_fq D q.1 bb) (fb_sl D hv q bb))

/-- El producto de los campos truncados en S términos en el punto Y. -/
noncomputable def md_Pi (m : ℕ) (P : Fin m → Fin m → ℝ) (θ : ℝ) (S : ℕ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) : ℝ :=
  ∏ q : {p // p ∈ fb_FP D}, md_f m P θ S (md_sl hv b Y q false) (md_sl hv b Y q true)

/-- El producto de las masas de los sitios en el punto Y. -/
noncomputable def md_Pm (m : ℕ) (P : Fin m → Fin m → ℝ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) : ℝ :=
  ∏ α : Fin D.q, md_P P (md_zb b (fun k => Y (.inl k)) (α, 0)) (md_zb b (fun k => Y (.inl k)) (α, 1))

/-- El sumando de la capa S en el punto Y. -/
noncomputable def md_g (m : ℕ) (P : Fin m → Fin m → ℝ) (θ : ℝ) (S : ℕ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) : ℝ :=
  fb_cD D * md_Pm b m P Y * (md_Pi hv b m P θ (S + 1) Y - md_Pi hv b m P θ S Y)

theorem md_lin_fb {m : ℕ} {p : (Fin D.q → Fin m × Fin m) × ((fb_base D 1).τ → ℤ)}
    {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (h1 : md_zb b (fun k => Y (.inl k)) = md_coord p.1)
    (h2 : ∀ u, Y (.inr u) = p.2 u) (F : Fam) (sl : fb_Ran D) :
    fb_val p F sl = md_lin b Y F sl := by
  rcases sl with α | u
  · simp only [fb_val, md_lin, Sum.elim_inl, fb_lin, h1, md_coord]
    rfl
  · simp only [fb_val, md_lin, Sum.elim_inr]
    exact (h2 u).symm

/-- La capa S de n^j por el valor, como suma sobre los puntos enteros. -/
theorem md_capa_suma (hcx : D.Conexo) (hmem : ∀ y : Fin r → ℤ, md_zb b y ∈ md_Lat D)
    (hspan : ∀ z ∈ md_Lat D, ∃ y : Fin r → ℤ, z = md_zb b y)
    (huniq : ∀ y y' : Fin r → ℤ, md_zb b y = md_zb b y' → y = y')
    (M : ℕ) (hM2 : 2 ≤ M)
    (hM : ∀ (m : ℕ) (y : Fin r → ℤ), (∀ κ, 0 ≤ md_zb b y κ ∧ md_zb b y κ ≤ (m : ℤ) - 1) →
      ∀ k, |y k| ≤ ((M * m : ℕ) : ℤ))
    {m : ℕ} (hm : 0 < m) (P : Fin m → Fin m → ℝ) (θ : ℝ) (S : ℕ) :
    (m : ℝ) ^ D.coste.toNat * (valor (tableroTrunc m P θ (S + 1)) D - valor (tableroTrunc m P θ S) D) =
      (∑ Y ∈ md_I D 1 b M m, md_g hv b m P θ S Y) / (m : ℝ) ^ (fb_base D 1).d := by
  classical
  have e1 := fb_valor_base hv hcx 1 hm P (campoTrunc m (fun i j => P i j / m) θ (S + 1)) (fun _ => 0)
  have e2 := fb_valor_base hv hcx 1 hm P (campoTrunc m (fun i j => P i j / m) θ S) (fun _ => 0)
  have ht : ∀ S', tableroTrunc m P θ S' =
      tableroDe m (lineasFis m) P (campoTrunc m (fun i j => P i j / m) θ S') m :=
    fun S' => rfl
  rw [mul_sub, ht, ht, e1, e2, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply md_suma_red D 1 (fun _ => 0) b hmem hspan huniq M hM2 hM m
  intro p hp Y h1 h2
  have hP : ∏ i, P (p.1 i).1 (p.1 i).2 = md_Pm b m P Y := by
    unfold md_Pm
    refine prod_congr rfl fun α _ => ?_
    have a0 := congrFun h1 (α, 0)
    have a1 := congrFun h1 (α, 1)
    rw [a0, a1]
    exact (md_P_fin P (p.1 α)).symm
  have hF : ∀ S', ∏ q : {p // p ∈ fb_FP D}, (m : ℝ) * campoTrunc m (fun i j => P i j / m) θ S'
      (fb_fq D q.1 false, fb_val p (fb_fq D q.1 false) (fb_sl D hv q false))
      (fb_fq D q.1 true, fb_val p (fb_fq D q.1 true) (fb_sl D hv q true)) = md_Pi hv b m P θ S' Y := by
    intro S'
    unfold md_Pi md_f md_sl
    refine prod_congr rfl fun q _ => ?_
    rw [md_lin_fb b h1 h2, md_lin_fb b h1 h2]
  unfold md_g
  rw [hF, hF, hP]
  ring

end Sumando

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 24. Las hijas de un punto bueno -/

section Hijas

variable {D : Diagrama} {r : ℕ} (hv : D.Valido) (b : Fin r → Fin D.q × Fin 2 → ℤ)

/-- Las condiciones de los índices del lado m. -/
def md_cond (m : ℕ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) : Prop :=
  (∀ κ, 0 ≤ md_zb b (fun k => Y (.inl k)) κ ∧ md_zb b (fun k => Y (.inl k)) κ ≤ (m : ℤ) - 1) ∧
    ∀ u, Y (.inr u) ∈ lineasFis m ((fb_base D 1).fam u)

theorem md_I_iff (M : ℕ) (hM2 : 2 ≤ M)
    (hM : ∀ (m : ℕ) (y : Fin r → ℤ), (∀ κ, 0 ≤ md_zb b y κ ∧ md_zb b y κ ≤ (m : ℤ) - 1) →
      ∀ k, |y k| ≤ ((M * m : ℕ) : ℤ)) (m : ℕ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) :
    Y ∈ md_I D 1 b M m ↔ md_cond b m Y := by
  unfold md_I md_cond
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold md_caja
    rw [Fintype.mem_piFinset]
    rintro (k | u)
    · rw [mem_Icc, ← abs_le]
      exact hM m _ h.1 k
    · rw [mem_Icc]
      have := md_lineas_cota m _ _ (h.2 u)
      have hm : (2 * (m : ℤ)) ≤ ((M * m : ℕ) : ℤ) := by push_cast; nlinarith
      constructor <;> linarith [this.1, this.2]

theorem md_zb_lift (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) (e : Fin r ⊕ (fb_base D 1).τ → Bool) (β₁ : ℕ)
    (hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁) (κ : Fin D.q × Fin 2) :
    -(β₁ : ℤ) ≤ md_zb b (fun k => md_lift Y e (.inl k)) κ - 2 * md_zb b (fun k => Y (.inl k)) κ ∧
      md_zb b (fun k => md_lift Y e (.inl k)) κ - 2 * md_zb b (fun k => Y (.inl k)) κ ≤ β₁ ∧
      (md_zb b (fun k => md_lift Y e (.inl k)) κ - md_zb b (fun k => Y (.inl k)) κ) % 2 = 0 := by
  have e1 : md_zb b (fun k => md_lift Y e (.inl k)) κ - 2 * md_zb b (fun k => Y (.inl k)) κ =
      ∑ k, (md_lift Y e (.inl k) - 2 * Y (.inl k)) * b k κ := by
    unfold md_zb
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have e2 : md_zb b (fun k => md_lift Y e (.inl k)) κ - md_zb b (fun k => Y (.inl k)) κ =
      ∑ k, (md_lift Y e (.inl k) - Y (.inl k)) * b k κ := by
    unfold md_zb
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hb : |∑ k, (md_lift Y e (.inl k) - 2 * Y (.inl k)) * b k κ| ≤ β₁ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ?_).trans (hβ₁ κ))
    rw [abs_mul]
    have := md_lift_cerca Y e (.inl k)
    have h2 : |md_lift Y e (.inl k) - 2 * Y (.inl k)| ≤ 2 := by rw [abs_le]; constructor <;> omega
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  rw [e1, e2]
  refine ⟨(abs_le.mp hb).1, (abs_le.mp hb).2, ?_⟩
  apply Int.emod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro k _
  apply Dvd.dvd.mul_right
  exact Int.dvd_of_emod_eq_zero (md_lift_par Y e (.inl k))

theorem md_bueno_z {n : ℕ} {L : ℤ} {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_Bueno hv b n L Y)
    (κ : Fin D.q × Fin 2) :
    md_lejos (md_zb b (fun k => Y (.inl k)) κ) 0 L ∧
      md_lejos (md_zb b (fun k => Y (.inl k)) κ) ((n : ℤ) - 1) L := by
  have h := hY (.inl κ) trivial
  simp only [md_cw, md_cen, md_val_cz] at h
  exact h

theorem md_bueno_u {n : ℕ} {L : ℤ} {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_Bueno hv b n L Y)
    (u : (fb_base D 1).τ) :
    md_lejos (Y (.inr u)) (md_bordes ((fb_base D 1).fam u) n).1 L ∧
      md_lejos (Y (.inr u)) (md_bordes ((fb_base D 1).fam u) n).2 L := by
  have h := hY (.inr (.inl u)) trivial
  simp only [md_cw, md_cen, md_val_cu] at h
  exact h

theorem md_bueno_cr {n : ℕ} {L : ℤ} {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_Bueno hv b n L Y)
    (q : {p // p ∈ fb_FP D}) (kk : Bool) (hq : fb_fq D q.1 false ≠ fb_fq D q.1 true) :
    md_lejos (md_k kk (md_cr (fb_fq D q.1 false) (fb_fq D q.1 true)
      (md_lin b Y (fb_fq D q.1 false) (fb_sl D hv q false))
      (md_lin b Y (fb_fq D q.1 true) (fb_sl D hv q true)))) 0 L ∧
    md_lejos (md_k kk (md_cr (fb_fq D q.1 false) (fb_fq D q.1 true)
      (md_lin b Y (fb_fq D q.1 false) (fb_sl D hv q false))
      (md_lin b Y (fb_fq D q.1 true) (fb_sl D hv q true))))
      (2 * (n : ℤ) - 1) L := by
  have h := hY (.inr (.inr (q, kk))) hq
  rw [md_val_cr] at h
  exact h

/-- Las condiciones de una hija y de su madre buena coinciden. -/
theorem md_cond_lift {n : ℕ} {L : ℤ} (β₁ : ℕ) (hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁) (hL : (β₁ : ℤ) + 3 ≤ L)
    {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_Bueno hv b n L Y) (e : Fin r ⊕ (fb_base D 1).τ → Bool) :
    md_cond b (2 * n) (md_lift Y e) ↔ md_cond b n Y := by
  unfold md_cond
  apply and_congr
  · apply forall_congr'
    intro κ
    have h1 := md_zb_lift b Y e β₁ hβ₁ κ
    have h2 := md_bueno_z hv b hY κ
    unfold md_lejos at h2
    push_cast
    constructor <;> intro h <;> constructor <;> omega
  · apply forall_congr'
    intro u
    have h1 := md_lift_cerca Y e (.inr u)
    have h2 := md_bueno_u hv b hY u
    unfold md_lejos at h2
    rcases hF : (fb_base D 1).fam u with _ | _ | _ | _ <;> rw [hF] at h2 <;>
      simp only [md_bordes] at h2 <;> simp only [lineasFis, mem_Ico, mem_Ioo] <;> push_cast <;> omega

/-- La línea de una ranura es física si el punto cumple las condiciones. -/
theorem md_sl_mem {m : ℕ} {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_cond b m Y) (q : {p // p ∈ fb_FP D})
    (bb : Bool) : md_sl hv b Y q bb ∈ todasFis m := by
  rw [fa_mem_todas]
  unfold md_sl
  rcases h : fb_sl D hv q bb with α | u
  · simp only [md_lin, Sum.elim_inl]
    have a0 := hY.1 (α, 0)
    have a1 := hY.1 (α, 1)
    cases fb_fq D q.1 bb <;> simp only [idx, lineasFis, mem_Ico, mem_Ioo] <;> omega
  · simp only [md_lin, Sum.elim_inr]
    have := hY.2 u
    rwa [fb_sl_fam hv 1 q bb h] at this

/-- Las ranuras de una hija se corresponden con las de su madre. -/
theorem md_sl_corr (β₁ : ℕ) (hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ)
    (e : Fin r ⊕ (fb_base D 1).τ → Bool) (q : {p // p ∈ fb_FP D}) (bb : Bool) :
    md_Corr (2 * β₁ + 2) (md_sl hv b (md_lift Y e) q bb) (md_sl hv b Y q bb) := by
  unfold md_sl md_Corr
  refine ⟨rfl, ?_⟩
  simp only
  rcases h : fb_sl D hv q bb with α | u
  · simp only [md_lin, Sum.elim_inl]
    have a0 := md_zb_lift b Y e β₁ hβ₁ (α, 0)
    have a1 := md_zb_lift b Y e β₁ hβ₁ (α, 1)
    push_cast
    cases fb_fq D q.1 bb <;> simp only [idx] <;> refine ⟨by omega, by omega, fun _ => by omega⟩
  · simp only [md_lin, Sum.elim_inr]
    have a0 := md_lift_cerca Y e (.inr u)
    have a1 := md_lift_par Y e (.inr u)
    push_cast
    exact ⟨by omega, by omega, fun _ => a1⟩

/-- En un punto bueno, los cruces de las ranuras existen a la vez en la hija y en la madre. -/
theorem md_ok_lift {n : ℕ} {L : ℤ} (β₁ : ℕ) (hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁)
    (hL : 4 * ((2 * β₁ + 2 : ℕ) : ℤ) + 1 ≤ L)
    {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_Bueno hv b n L Y) (e : Fin r ⊕ (fb_base D 1).τ → Bool)
    (q : {p // p ∈ fb_FP D}) (hq : fb_fq D q.1 false ≠ fb_fq D q.1 true) :
    md_ok (2 * n) (md_cr (fb_fq D q.1 false) (fb_fq D q.1 true) (md_sl hv b (md_lift Y e) q false).2
      (md_sl hv b (md_lift Y e) q true).2) ↔
    md_ok n (md_cr (fb_fq D q.1 false) (fb_fq D q.1 true) (md_sl hv b Y q false).2
      (md_sl hv b Y q true).2) := by
  have c1 := md_sl_corr hv b β₁ hβ₁ Y e q false
  have c2 := md_sl_corr hv b β₁ hβ₁ Y e q true
  obtain ⟨-, a1, a2, a3⟩ := c1
  obtain ⟨-, b1, b2, b3⟩ := c2
  apply md_ok_equiv hq n (2 * β₁ + 2) _ _ _ _ ⟨a1, a2⟩ ⟨b1, b2⟩ a3 b3
  intro kk
  have h := md_bueno_cr hv b hY q kk hq
  unfold md_lejos at h
  unfold md_sl
  simp only
  constructor <;> omega

end Hijas

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 25. Diferencia de dos capas de productos -/

theorem md_prod_capa {α : Type*} [DecidableEq α] (s : Finset α) (a b a' b' : α → ℝ) {K₁ η δ₁ δ₂ : ℝ}
    (hK : 1 ≤ K₁) (hη : 0 ≤ η) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (ha : ∀ x ∈ s, |a x| ≤ K₁) (hb : ∀ x ∈ s, |b x| ≤ K₁) (ha' : ∀ x ∈ s, |a' x| ≤ K₁)
    (hb' : ∀ x ∈ s, |b' x| ≤ K₁)
    (hab' : ∀ x ∈ s, |a' x - b' x| ≤ η) (hab : ∀ x ∈ s, |a x - b x| ≤ η)
    (haa : ∀ x ∈ s, |a' x - a x| ≤ δ₁) (hbb : ∀ x ∈ s, |b' x - b x| ≤ δ₁)
    (hd : ∀ x ∈ s, |(a' x - b' x) - (a x - b x)| ≤ δ₂) :
    |(∏ x ∈ s, a' x - ∏ x ∈ s, b' x) - (∏ x ∈ s, a x - ∏ x ∈ s, b x)| ≤
      s.card * K₁ ^ s.card * (δ₂ + s.card * η * δ₁) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have ha1 := fun y hy => ha y (mem_insert_of_mem hy)
    have hb1 := fun y hy => hb y (mem_insert_of_mem hy)
    have ha'1 := fun y hy => ha' y (mem_insert_of_mem hy)
    have hb'1 := fun y hy => hb' y (mem_insert_of_mem hy)
    have IH := ih ha1 hb1 ha'1 hb'1 (fun y hy => hab' y (mem_insert_of_mem hy))
      (fun y hy => hab y (mem_insert_of_mem hy)) (fun y hy => haa y (mem_insert_of_mem hy))
      (fun y hy => hbb y (mem_insert_of_mem hy)) (fun y hy => hd y (mem_insert_of_mem hy))
    set c := (s.card : ℝ) with hc
    have hK0 : 0 ≤ K₁ := le_trans zero_le_one hK
    set X := K₁ ^ s.card with hX
    have hKs : 0 ≤ X := pow_nonneg hK0 _
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have pA' := fc_abs_prod_le s a' K₁ ha'1
    have pAA : |∏ y ∈ s, a' y - ∏ y ∈ s, a y| ≤ X * (c * δ₁) := by
      refine (fc_prod_dif s a' a K₁ hK ha'1 ha1).trans ?_
      apply mul_le_mul_of_nonneg_left _ hKs
      calc ∑ y ∈ s, |a' y - a y| ≤ ∑ _y ∈ s, δ₁ := sum_le_sum fun y hy => haa y (mem_insert_of_mem hy)
        _ = c * δ₁ := by rw [sum_const, nsmul_eq_mul]
    have pAB : |∏ y ∈ s, a' y - ∏ y ∈ s, b' y| ≤ X * (c * η) := by
      refine (fc_prod_dif s a' b' K₁ hK ha'1 hb'1).trans ?_
      apply mul_le_mul_of_nonneg_left _ hKs
      calc ∑ y ∈ s, |a' y - b' y| ≤ ∑ _y ∈ s, η := sum_le_sum fun y hy => hab' y (mem_insert_of_mem hy)
        _ = c * η := by rw [sum_const, nsmul_eq_mul]
    rw [prod_insert hx, prod_insert hx, prod_insert hx, prod_insert hx, card_insert_of_not_mem hx]
    set A := ∏ y ∈ s, a y
    set B := ∏ y ∈ s, b y
    set A' := ∏ y ∈ s, a' y
    set B' := ∏ y ∈ s, b' y
    have e : (a' x * A' - b' x * B') - (a x * A - b x * B) =
        ((a' x - b' x) - (a x - b x)) * A' + (a x - b x) * (A' - A) + (b' x - b x) * (A' - B') +
          b x * ((A' - B') - (A - B)) := by ring
    rw [e]
    have t1 : |((a' x - b' x) - (a x - b x)) * A'| ≤ δ₂ * X := by
      rw [abs_mul]; exact mul_le_mul (hd x (mem_insert_self x s)) pA' (abs_nonneg _) hδ₂
    have t2 : |(a x - b x) * (A' - A)| ≤ η * (X * (c * δ₁)) := by
      rw [abs_mul]; exact mul_le_mul (hab x (mem_insert_self x s)) pAA (abs_nonneg _) hη
    have t3 : |(b' x - b x) * (A' - B')| ≤ δ₁ * (X * (c * η)) := by
      rw [abs_mul]; exact mul_le_mul (hbb x (mem_insert_self x s)) pAB (abs_nonneg _) hδ₁
    have t4 : |b x * ((A' - B') - (A - B))| ≤ K₁ * (c * X * (δ₂ + c * η * δ₁)) := by
      rw [abs_mul]; exact mul_le_mul (hb x (mem_insert_self x s)) IH (abs_nonneg _) hK0
    have hsum := (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add
      ((abs_add _ _).trans (add_le_add t1 t2)) t3)) t4)
    refine hsum.trans (le_of_sub_nonneg ?_)
    have hP : 0 ≤ X * δ₂ := mul_nonneg hKs hδ₂
    have hQ : 0 ≤ X * η * δ₁ := mul_nonneg (mul_nonneg hKs hη) hδ₁
    have key : ((s.card + 1 : ℕ) : ℝ) * K₁ ^ (s.card + 1) * (δ₂ + ((s.card + 1 : ℕ) : ℝ) * η * δ₁) -
        (δ₂ * X + η * (X * (c * δ₁)) + δ₁ * (X * (c * η)) + K₁ * (c * X * (δ₂ + c * η * δ₁))) =
        (K₁ - 1) * (X * δ₂) + 2 * (K₁ - 1) * c * (X * η * δ₁) + K₁ * (X * η * δ₁) := by
      rw [pow_succ, ← hX]
      push_cast
      ring
    rw [key]
    have h1 : 0 ≤ K₁ - 1 := by linarith
    positivity

/-! ## 26. El sumando en una madre buena y en sus hijas -/

/-- Cota del campo truncado multiplicado por el lado. -/
theorem md_f_cota {m : ℕ} (hm : 0 < m) {x : Fin m → Fin m → ℝ} {c₀ θ A : ℝ} (hB : BrechaFis c₀ 5 m x)
    (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5) (hrow : ∀ a, ∑ b, |matH m x a b| ≤ A) (hent : ∀ a b, |matH m x a b| ≤ A / m)
    (S : ℕ) (l l' : Fam × ℤ) :
    |(m : ℝ) * campoTrunc m x θ S l l'| ≤ max (1 / 2 + A + A ^ 2 / c₀) 1 ∧
      |(m : ℝ) * campoTrunc m x θ (S + 1) l l' - (m : ℝ) * campoTrunc m x θ S l l'| ≤
        θ * A ^ 2 * (1 - θ * c₀) ^ S := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2, -, -⟩ := fa_campo_cotas hm hB hθ hθ5 hrow hent
  constructor
  · rw [abs_mul, abs_of_pos hm']
    have := h1 S l l'
    rw [le_div_iff₀ hm'] at this
    linarith [le_max_left (1 / 2 + A + A ^ 2 / c₀) 1]
  · rw [← mul_sub, abs_mul, abs_of_pos hm']
    have := h2 S l l'
    rw [le_div_iff₀ hm'] at this
    linarith

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 27. Comparación del sumando -/

section Sumando

variable {D : Diagrama} {r : ℕ} (hv : D.Valido) (b : Fin r → Fin D.q × Fin 2 → ℤ)

/-- Cota del sumando de la capa. -/
noncomputable def md_Ag (D : Diagrama) (K c₀ θ A : ℝ) (S : ℕ) : ℝ :=
  |fb_cD D| * (max K 1 ^ D.q * ((Fintype.card {p // p ∈ fb_FP D} : ℝ) *
    max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} * (θ * A ^ 2 * (1 - θ * c₀) ^ S)))

/-- La comparación del sumando, multiplicada por n. -/
noncomputable def md_Xg (D : Diagrama) (K Lp ε : ℝ) (β₁ : ℕ) (c₀ θ A T : ℝ) (S : ℕ) : ℝ :=
  |fb_cD D| * (max K 1 ^ D.q * ((Fintype.card {p // p ∈ fb_FP D} : ℝ) *
    max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} *
    ((D.q : ℝ) * (3 * ε + Lp * (2 * β₁ + 1)) * (θ * A ^ 2 * (1 - θ * c₀) ^ S) +
      θ * (md_CG K Lp ε (2 * β₁ + 2) θ A * ((1 + S) ^ 3 * (1 - θ * c₀) ^ S)) +
      (Fintype.card {p // p ∈ fb_FP D} : ℝ) * (θ * A ^ 2 * (1 - θ * c₀) ^ S) *
        (3 * ε + Lp * (2 * (2 * ((2 * β₁ + 2 : ℕ) : ℝ)) + 1) + θ * (md_CG K Lp ε (2 * β₁ + 2) θ A * T)))))

theorem md_g_cota {m : ℕ} (hm : 0 < m) {P : Fin m → Fin m → ℝ} {K c₀ θ A : ℝ} (hK0 : 0 ≤ K)
    (hP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ K) (hB : BrechaFis c₀ 5 m (fun i j => P i j / m)) (hθ : 0 < θ)
    (hθ5 : θ ≤ 1 / 5) (hrow : ∀ a, ∑ c, |matH m (fun i j => P i j / m) a c| ≤ A)
    (hent : ∀ a c, |matH m (fun i j => P i j / m) a c| ≤ A / m) (S : ℕ) (Y : Fin r ⊕ (fb_base D 1).τ → ℤ) :
    |md_g hv b m P θ S Y| ≤ md_Ag D K c₀ θ A S := by
  classical
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hK₁ : 1 ≤ max (1 / 2 + A + A ^ 2 / c₀) 1 := le_max_right _ _
  have hPm : |md_Pm b m P Y| ≤ max K 1 ^ D.q := by
    have := fc_abs_prod_le (univ : Finset (Fin D.q)) (fun α => md_P P (md_zb b (fun k => Y (.inl k)) (α, 0))
      (md_zb b (fun k => Y (.inl k)) (α, 1))) (max K 1) (fun α _ =>
      (abs_of_nonneg (md_P_cota hK0 hP _ _).1).le.trans ((md_P_cota hK0 hP _ _).2.trans (le_max_left _ _)))
    rwa [card_univ, Fintype.card_fin] at this
  have hfc := fun S' l l' => md_f_cota hm hB hθ hθ5 hrow hent S' l l'
  have hPhi : |md_Pi hv b m P θ (S + 1) Y - md_Pi hv b m P θ S Y| ≤
      max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} *
        ((Fintype.card {p // p ∈ fb_FP D} : ℝ) * (θ * A ^ 2 * (1 - θ * c₀) ^ S)) := by
    unfold md_Pi
    refine (fc_prod_dif univ _ _ _ hK₁ (fun q _ => (hfc (S + 1) _ _).1) (fun q _ => (hfc S _ _).1)).trans ?_
    rw [card_univ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    calc ∑ q, |md_f m P θ (S + 1) (md_sl hv b Y q false) (md_sl hv b Y q true) -
          md_f m P θ S (md_sl hv b Y q false) (md_sl hv b Y q true)|
        ≤ ∑ _q : {p // p ∈ fb_FP D}, θ * A ^ 2 * (1 - θ * c₀) ^ S := sum_le_sum fun q _ => (hfc S _ _).2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  unfold md_g md_Ag
  rw [abs_mul, abs_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |md_Pm b m P Y| * |md_Pi hv b m P θ (S + 1) Y - md_Pi hv b m P θ S Y|
      ≤ max K 1 ^ D.q * (max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} *
        ((Fintype.card {p // p ∈ fb_FP D} : ℝ) * (θ * A ^ 2 * (1 - θ * c₀) ^ S))) :=
        mul_le_mul hPm hPhi (abs_nonneg _) (pow_nonneg (by linarith) _)
    _ = _ := by ring

theorem md_g_cmp {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ} {K Lp ε : ℝ}
    (H : md_Dos n N Pn PN p K Lp ε) {c₀ θ A : ℝ} (G : md_Ana n N Pn PN c₀ θ A) (hc0 : 0 < c₀)
    (β₁ : ℕ) (hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁) (L : ℤ) (hL : 4 * ((2 * β₁ + 2 : ℕ) : ℤ) + β₁ + 3 ≤ L)
    (T : ℝ) (hT : ∀ S', ∑ s ∈ range S', (1 + (s : ℝ)) ^ 3 * (1 - θ * c₀) ^ s ≤ T)
    {Y : Fin r ⊕ (fb_base D 1).τ → ℤ} (hY : md_Bueno hv b n L Y) (hc : md_cond b n Y)
    (e : Fin r ⊕ (fb_base D 1).τ → Bool) (S : ℕ) :
    md_cond b N (md_lift Y e) ∧
      |md_g hv b N PN θ S (md_lift Y e) - md_g hv b n Pn θ S Y| ≤ md_Xg D K Lp ε β₁ c₀ θ A T S / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have hN0 : 0 < N := by rw [H.hN]; have := H.hn; omega
  have hc' : md_cond b N (md_lift Y e) := by
    rw [H.hN]
    exact (md_cond_lift hv b β₁ hβ₁ (by push_cast at hL ⊢; omega) hY e).mpr hc
  refine ⟨hc', ?_⟩
  set Y' := md_lift Y e with hY'
  set β₀ := 2 * β₁ + 2 with hβ₀
  set Kp := max K 1 with hKp
  set K₁ := max (1 / 2 + A + A ^ 2 / c₀) 1 with hK₁
  set k := Fintype.card {p // p ∈ fb_FP D} with hk
  set ρ := 1 - θ * c₀ with hρ
  set η := θ * A ^ 2 * ρ ^ S with hη
  set CG := md_CG K Lp ε β₀ θ A with hCG
  set Cm := 3 * ε + Lp * (2 * (β₁ : ℝ) + 1) with hCm
  set C₀ := 3 * ε + Lp * (2 * (2 * (β₀ : ℝ)) + 1) with hC₀
  have hKp1 : 1 ≤ Kp := le_max_right _ _
  have hK₁1 : 1 ≤ K₁ := le_max_right _ _
  have hθ := G.t0
  have hA : 0 ≤ A := by
    have ha0 : ((.R, 0) : Fam × ℤ) ∈ todasFis n := by
      rw [fa_mem_todas]; simp [lineasFis, H.hn]
    have := le_trans (abs_nonneg _) (G.en ⟨_, ha0⟩ ⟨_, ha0⟩)
    have := mul_nonneg this hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  have hρ0 : 0 ≤ ρ := by rw [hρ]; nlinarith [G.c1, G.t5]
  have hη0 : 0 ≤ η := by positivity
  have hCG0 : 0 ≤ CG := by
    rw [hCG]; unfold md_CG md_C1
    have := md_C2_nonneg H.K0 H.L0 H.e0 β₀
    have := md_C2_nonneg H.K0 H.L0 H.e0 2
    have := H.K0
    positivity
  have hT0 : 0 ≤ T := le_trans (by simp) (hT 0)
  have hCm0 : 0 ≤ Cm := by have := H.e0; have := H.L0; positivity
  have hC₀0 : 0 ≤ C₀ := by have := H.e0; have := H.L0; positivity
  -- masas
  have hmasa : |md_Pm b N PN Y' - md_Pm b n Pn Y| ≤ Kp ^ D.q * (D.q * (Cm / N)) := by
    unfold md_Pm
    have hf : ∀ α ∈ (univ : Finset (Fin D.q)), |md_P PN (md_zb b (fun k => Y' (.inl k)) (α, 0))
        (md_zb b (fun k => Y' (.inl k)) (α, 1))| ≤ Kp := fun α _ =>
      (abs_of_nonneg (md_P_cota H.K0 H.bN _ _).1).le.trans ((md_P_cota H.K0 H.bN _ _).2.trans (le_max_left _ _))
    have hg : ∀ α ∈ (univ : Finset (Fin D.q)), |md_P Pn (md_zb b (fun k => Y (.inl k)) (α, 0))
        (md_zb b (fun k => Y (.inl k)) (α, 1))| ≤ Kp := fun α _ =>
      (abs_of_nonneg (md_P_cota H.K0 H.bn _ _).1).le.trans ((md_P_cota H.K0 H.bn _ _).2.trans (le_max_left _ _))
    refine (fc_prod_dif univ _ _ Kp hKp1 hf hg).trans ?_
    rw [card_univ, Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    calc ∑ α, |md_P PN (md_zb b (fun k => Y' (.inl k)) (α, 0)) (md_zb b (fun k => Y' (.inl k)) (α, 1)) -
          md_P Pn (md_zb b (fun k => Y (.inl k)) (α, 0)) (md_zb b (fun k => Y (.inl k)) (α, 1))|
        ≤ ∑ _α : Fin D.q, Cm / N := by
          refine sum_le_sum fun α _ => ?_
          have z0 := md_zb_lift b Y e β₁ hβ₁ (α, 0)
          have z1 := md_zb_lift b Y e β₁ hβ₁ (α, 1)
          have c0 := hc'.1 (α, 0)
          have c1 := hc'.1 (α, 1)
          have d0 := hc.1 (α, 0)
          have d1 := hc.1 (α, 1)
          have hNz : (N : ℤ) = 2 * n := by rw [H.hN]; push_cast; ring
          have hm := md_masa_cmp H (β₁ : ℤ) ⟨c0.1, by omega⟩ ⟨c1.1, by omega⟩ ⟨d0.1, by omega⟩ ⟨d1.1, by omega⟩
            ⟨z0.1, z0.2.1⟩ ⟨z1.1, z1.2.1⟩
          refine hm.trans (le_of_eq ?_)
          rw [hCm]
          push_cast
          ring
      _ = D.q * (Cm / N) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- campos
  have hL' : 4 * ((β₀ : ℕ) : ℤ) + 1 ≤ L := by rw [hβ₀]; push_cast at hL ⊢; omega
  have hsumG : ∀ S', ∑ s ∈ range S', md_Gam K Lp ε β₀ c₀ θ A s / n ≤ CG * T / n := by
    intro S'
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ hn.le
    calc ∑ s ∈ range S', md_Gam K Lp ε β₀ c₀ θ A s ≤ ∑ s ∈ range S', CG * ((1 + (s : ℝ)) ^ 3 * ρ ^ s) :=
          sum_le_sum fun s _ => md_Gam_env H.K0 H.L0 H.e0 β₀ hc0 G.c1 G.t0 G.t5 hA s
      _ = CG * ∑ s ∈ range S', (1 + (s : ℝ)) ^ 3 * ρ ^ s := by rw [mul_sum]
      _ ≤ CG * T := mul_le_mul_of_nonneg_left (hT S') hCG0
  set δ₁ := C₀ / N + θ * (CG * T / n) with hδ₁
  set δ₂ := θ * (CG * ((1 + (S : ℝ)) ^ 3 * ρ ^ S) / n) with hδ₂
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  have hδ₂0 : 0 ≤ δ₂ := by positivity
  let A' : {p // p ∈ fb_FP D} → ℝ := fun q => md_f N PN θ (S + 1) (md_sl hv b Y' q false) (md_sl hv b Y' q true)
  let B' : {p // p ∈ fb_FP D} → ℝ := fun q => md_f N PN θ S (md_sl hv b Y' q false) (md_sl hv b Y' q true)
  let A1 : {p // p ∈ fb_FP D} → ℝ := fun q => md_f n Pn θ (S + 1) (md_sl hv b Y q false) (md_sl hv b Y q true)
  let B1 : {p // p ∈ fb_FP D} → ℝ := fun q => md_f n Pn θ S (md_sl hv b Y q false) (md_sl hv b Y q true)
  have hfN := fun S' l l' => md_f_cota hN0 G.bN G.t0 G.t5 G.rN G.eN S' l l'
  have hfn := fun S' l l' => md_f_cota H.hn G.bn G.t0 G.t5 G.rn G.en S' l l'
  have hok : ∀ q : {p // p ∈ fb_FP D}, (md_sl hv b Y q false).1 ≠ (md_sl hv b Y q true).1 →
      (md_ok (2 * n) (md_cr (md_sl hv b Y q false).1 (md_sl hv b Y q true).1 (md_sl hv b Y' q false).2
        (md_sl hv b Y' q true).2) ↔
      md_ok n (md_cr (md_sl hv b Y q false).1 (md_sl hv b Y q true).1 (md_sl hv b Y q false).2
        (md_sl hv b Y q true).2)) :=
    fun q h => md_ok_lift hv b β₁ hβ₁ hL' hY e q h
  have hcmp : ∀ q (S' : ℕ), |md_f N PN θ S' (md_sl hv b Y' q false) (md_sl hv b Y' q true) -
      md_f n Pn θ S' (md_sl hv b Y q false) (md_sl hv b Y q true)| ≤ δ₁ := by
    intro q S'
    have h := md_campo_cmp H G β₀ ⟨_, md_sl_mem hv b hc' q false⟩ ⟨_, md_sl_mem hv b hc' q true⟩
      ⟨_, md_sl_mem hv b hc q false⟩ ⟨_, md_sl_mem hv b hc q true⟩ (md_sl_corr hv b β₁ hβ₁ Y e q false)
      (md_sl_corr hv b β₁ hβ₁ Y e q true) (hok q) S'
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsumG S') hθ.le))
  have hcap : ∀ q, |(A' q - B' q) - (A1 q - B1 q)| ≤ δ₂ := by
    intro q
    have h := md_capa_cmp H G β₀ ⟨_, md_sl_mem hv b hc' q false⟩ ⟨_, md_sl_mem hv b hc' q true⟩
      ⟨_, md_sl_mem hv b hc q false⟩ ⟨_, md_sl_mem hv b hc q true⟩ (md_sl_corr hv b β₁ hβ₁ Y e q false)
      (md_sl_corr hv b β₁ hβ₁ Y e q true) S
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hθ.le)
    exact div_le_div_of_nonneg_right (md_Gam_env H.K0 H.L0 H.e0 β₀ hc0 G.c1 G.t0 G.t5 hA S) hn.le
  have hcapa := md_prod_capa univ A1 B1 A' B' hK₁1 hη0 hδ₁0 hδ₂0
    (fun q _ => (hfn (S + 1) _ _).1) (fun q _ => (hfn S _ _).1) (fun q _ => (hfN (S + 1) _ _).1)
    (fun q _ => (hfN S _ _).1) (fun q _ => (hfN S _ _).2) (fun q _ => (hfn S _ _).2)
    (fun q _ => hcmp q (S + 1)) (fun q _ => hcmp q S) (fun q _ => hcap q)
  have hPhi' : |∏ q, A' q - ∏ q, B' q| ≤ K₁ ^ k * (k * η) := by
    refine (fc_prod_dif univ A' B' K₁ hK₁1 (fun q _ => (hfN (S + 1) _ _).1) (fun q _ => (hfN S _ _).1)).trans ?_
    rw [card_univ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    calc ∑ q, |A' q - B' q| ≤ ∑ _q : {p // p ∈ fb_FP D}, η := sum_le_sum fun q _ => (hfN S _ _).2
      _ = k * η := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hPm : |md_Pm b n Pn Y| ≤ Kp ^ D.q := by
    have := fc_abs_prod_le (univ : Finset (Fin D.q)) (fun α => md_P Pn (md_zb b (fun k => Y (.inl k)) (α, 0))
      (md_zb b (fun k => Y (.inl k)) (α, 1))) Kp (fun α _ =>
      (abs_of_nonneg (md_P_cota H.K0 H.bn _ _).1).le.trans
        ((md_P_cota H.K0 H.bn _ _).2.trans (le_max_left _ _)))
    rwa [card_univ, Fintype.card_fin] at this
  rw [card_univ] at hcapa
  have eg : md_g hv b N PN θ S Y' - md_g hv b n Pn θ S Y =
      fb_cD D * ((md_Pm b N PN Y' - md_Pm b n Pn Y) * (∏ q, A' q - ∏ q, B' q) +
        md_Pm b n Pn Y * ((∏ q, A' q - ∏ q, B' q) - (∏ q, A1 q - ∏ q, B1 q))) := by
    unfold md_g md_Pi
    ring
  rw [eg, abs_mul]
  have hNn : (1 : ℝ) / N ≤ 1 / n := by
    apply div_le_div_of_nonneg_left zero_le_one hn
    rw [hNr]; linarith
  have hKpq : 0 ≤ Kp ^ D.q := pow_nonneg (by linarith) _
  have hK1k : 0 ≤ K₁ ^ k := pow_nonneg (by linarith) _
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hqr : (0 : ℝ) ≤ D.q := Nat.cast_nonneg _
  have hnN : (n : ℝ) ≤ N := by rw [hNr]; linarith
  have hδ₁' : δ₁ ≤ (C₀ + θ * (CG * T)) / n := by
    have h1 : C₀ / N ≤ C₀ / n := div_le_div_of_nonneg_left hC₀0 hn hnN
    have h2 : (C₀ + θ * (CG * T)) / n = C₀ / n + θ * (CG * T / n) := by ring
    rw [h2]
    linarith
  have hCmN : Cm / N ≤ Cm / n := div_le_div_of_nonneg_left hCm0 hn hnN
  calc |fb_cD D| * |(md_Pm b N PN Y' - md_Pm b n Pn Y) * (∏ q, A' q - ∏ q, B' q) +
        md_Pm b n Pn Y * ((∏ q, A' q - ∏ q, B' q) - (∏ q, A1 q - ∏ q, B1 q))|
      ≤ |fb_cD D| * (Kp ^ D.q * (D.q * (Cm / N)) * (K₁ ^ k * (k * η)) +
          Kp ^ D.q * (k * K₁ ^ k * (δ₂ + k * η * δ₁))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (abs_add _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul hmasa hPhi' (abs_nonneg _) (mul_nonneg hKpq (mul_nonneg hqr (div_nonneg hCm0 hN.le)))
        · rw [abs_mul]
          exact mul_le_mul hPm hcapa (abs_nonneg _) hKpq
    _ ≤ |fb_cD D| * (Kp ^ D.q * (D.q * (Cm / n)) * (K₁ ^ k * (k * η)) +
          Kp ^ D.q * (k * K₁ ^ k * (δ₂ + k * η * ((C₀ + θ * (CG * T)) / n)))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK1k (mul_nonneg hkr hη0))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCmN hqr) hKpq
        · apply mul_le_mul_of_nonneg_left _ hKpq
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hkr hK1k)
          apply add_le_add_left
          exact mul_le_mul_of_nonneg_left hδ₁' (mul_nonneg hkr hη0)
    _ = md_Xg D K Lp ε β₁ c₀ θ A T S / n := by
        have hX : md_Xg D K Lp ε β₁ c₀ θ A T S = |fb_cD D| * (Kp ^ D.q * ((k : ℝ) * K₁ ^ k *
            ((D.q : ℝ) * Cm * η + θ * (CG * ((1 + (S : ℝ)) ^ 3 * ρ ^ S)) +
              (k : ℝ) * η * (C₀ + θ * (CG * T))))) :=
          rfl
        rw [hX, hδ₂]
        ring

end Sumando

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 28. Un paso diádico de la capa S -/

theorem md_caja_mono (ι : Type*) [Fintype ι] [DecidableEq ι] {R R' : ℕ} (h : R ≤ R') :
    md_caja ι R ⊆ md_caja ι R' := by
  intro y hy
  unfold md_caja at hy ⊢
  rw [Fintype.mem_piFinset] at hy ⊢
  intro i
  have := hy i
  rw [mem_Icc] at this ⊢
  constructor <;> omega

theorem md_Ag_nonneg (D : Diagrama) {K c₀ θ A : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ 1 - θ * c₀) (S : ℕ) :
    0 ≤ md_Ag D K c₀ θ A S := by
  unfold md_Ag
  have h1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have h2 : (1 : ℝ) ≤ max (1 / 2 + A + A ^ 2 / c₀) 1 := le_max_right _ _
  have h3 : (0 : ℝ) ≤ Fintype.card {p // p ∈ fb_FP D} := Nat.cast_nonneg _
  have h4 : 0 ≤ max K 1 ^ D.q := pow_nonneg (by linarith) _
  have h5 : 0 ≤ max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} := pow_nonneg (by linarith) _
  have h6 : 0 ≤ θ * A ^ 2 * (1 - θ * c₀) ^ S := by positivity
  exact mul_nonneg (abs_nonneg _) (mul_nonneg h4 (mul_nonneg (mul_nonneg h3 h5) h6))

theorem md_Xg_nonneg (D : Diagrama) {K Lp ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (β₁ : ℕ)
    {c₀ θ A T : ℝ} (hθ : 0 < θ) (hρ : 0 ≤ 1 - θ * c₀) (hA : 0 ≤ A) (hT : 0 ≤ T) (S : ℕ) :
    0 ≤ md_Xg D K Lp ε β₁ c₀ θ A T S := by
  unfold md_Xg
  have h1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have h2 : (1 : ℝ) ≤ max (1 / 2 + A + A ^ 2 / c₀) 1 := le_max_right _ _
  have h3 : (0 : ℝ) ≤ Fintype.card {p // p ∈ fb_FP D} := Nat.cast_nonneg _
  have h4 : 0 ≤ max K 1 ^ D.q := pow_nonneg (by linarith) _
  have h5 : 0 ≤ max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} := pow_nonneg (by linarith) _
  have hCG : 0 ≤ md_CG K Lp ε (2 * β₁ + 2) θ A := by
    unfold md_CG md_C1
    have := md_C2_nonneg hK hL he (2 * β₁ + 2)
    have := md_C2_nonneg hK hL he 2
    positivity
  have h6 : 0 ≤ (D.q : ℝ) * (3 * ε + Lp * (2 * β₁ + 1)) * (θ * A ^ 2 * (1 - θ * c₀) ^ S) +
      θ * (md_CG K Lp ε (2 * β₁ + 2) θ A * ((1 + S) ^ 3 * (1 - θ * c₀) ^ S)) +
      (Fintype.card {p // p ∈ fb_FP D} : ℝ) * (θ * A ^ 2 * (1 - θ * c₀) ^ S) *
        (3 * ε + Lp * (2 * (2 * ((2 * β₁ + 2 : ℕ) : ℝ)) + 1) + θ * (md_CG K Lp ε (2 * β₁ + 2) θ A * T)) := by
    positivity
  exact mul_nonneg (abs_nonneg _) (mul_nonneg h4 (mul_nonneg (mul_nonneg h3 h5) h6))

section Paso

variable {D : Diagrama} {r : ℕ} (b : Fin r → Fin D.q × Fin 2 → ℤ)

theorem md_paso (hv : D.Valido) (hcx : D.Conexo) (hmem : ∀ y : Fin r → ℤ, md_zb b y ∈ md_Lat D)
    (hspan : ∀ z ∈ md_Lat D, ∃ y : Fin r → ℤ, z = md_zb b y)
    (huniq : ∀ y y' : Fin r → ℤ, md_zb b y = md_zb b y' → y = y')
    (M : ℕ) (hM2 : 2 ≤ M)
    (hM : ∀ (m : ℕ) (y : Fin r → ℤ), (∀ κ, 0 ≤ md_zb b y κ ∧ md_zb b y κ ≤ (m : ℤ) - 1) →
      ∀ k, |y k| ≤ ((M * m : ℕ) : ℤ))
    {y₁ : Fin r → ℤ} (hy₁ : md_zb b y₁ = fun _ => 1) (hdim : r ≤ 2 * D.q - D.rango)
    (β₁ : ℕ) (hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁)
    {n N : ℕ} {Pn : Fin n → Fin n → ℝ} {PN : Fin N → Fin N → ℝ} {p : ℝ → ℝ → ℝ} {K Lp ε : ℝ}
    (H : md_Dos n N Pn PN p K Lp ε) {c₀ θ A : ℝ} (G : md_Ana n N Pn PN c₀ θ A) (hc0 : 0 < c₀)
    (T : ℝ) (hT : ∀ S', ∑ s ∈ range S', (1 + (s : ℝ)) ^ 3 * (1 - θ * c₀) ^ s ≤ T) (S : ℕ) :
    (n : ℝ) * |(n : ℝ) ^ D.coste.toNat *
        (valor (tableroTrunc n Pn θ (S + 1)) D - valor (tableroTrunc n Pn θ S) D) -
      (N : ℝ) ^ D.coste.toNat * (valor (tableroTrunc N PN θ (S + 1)) D - valor (tableroTrunc N PN θ S) D)| ≤
      ((2 * M + 3 : ℝ) ^ Fintype.card (Fin r ⊕ (fb_base D 1).τ) *
        (3 + 4 * Fintype.card (md_W D) * (2 * ((4 * (2 * β₁ + 2) + β₁ + 3 : ℕ) : ℝ) + 1))) *
        (md_Xg D K Lp ε β₁ c₀ θ A T S + md_Ag D K c₀ θ A S) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hNr : (N : ℝ) = 2 * n := by rw [H.hN]; push_cast; ring
  have hN : (0 : ℝ) < N := by rw [hNr]; positivity
  have hN0 : 0 < N := by rw [H.hN]; have := H.hn; omega
  have hθ := G.t0
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith [G.c1, G.t5]
  have hA : 0 ≤ A := by
    have ha0 : ((.R, 0) : Fam × ℤ) ∈ todasFis n := by
      rw [fa_mem_todas]; simp [lineasFis, H.hn]
    have := le_trans (abs_nonneg _) (G.en ⟨_, ha0⟩ ⟨_, ha0⟩)
    have := mul_nonneg this hn.le
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  have hT0 : 0 ≤ T := le_trans (by simp) (hT 0)
  set X := md_Xg D K Lp ε β₁ c₀ θ A T S with hX
  set Ag := md_Ag D K c₀ θ A S with hAg
  have hX0 : 0 ≤ X := md_Xg_nonneg D H.K0 H.L0 H.e0 β₁ hθ hρ0 hA hT0 S
  have hAg0 : 0 ≤ Ag := md_Ag_nonneg D hθ hρ0 S
  set Dp := Fintype.card (Fin r ⊕ (fb_base D 1).τ) with hDp
  set d := (fb_base D 1).d with hd
  set L : ℕ := 4 * (2 * β₁ + 2) + β₁ + 3 with hL
  set W := Fintype.card (md_W D) with hW
  have hdDp : Dp ≤ d := by
    rw [hDp, hd, Fintype.card_sum, Fintype.card_fin, fb_base_card_τ]
    show r + (D.f + D.xd) ≤ 2 * D.q - D.rango + D.f + D.xd
    omega
  -- las capas como sumas
  have eN := md_capa_suma hv b hcx hmem hspan huniq M hM2 hM hN0 PN θ S
  have en := md_capa_suma hv b hcx hmem hspan huniq M hM2 hM H.hn Pn θ S
  rw [eN, en]
  set Sn := ∑ Y ∈ md_I D 1 b M n, md_g hv b n Pn θ S Y with hSn
  set SN := ∑ Y ∈ md_I D 1 b M N, md_g hv b N PN θ S Y with hSN
  -- cotas generales
  have hgn : ∀ Y ∈ md_I D 1 b M n, |md_g hv b n Pn θ S Y| ≤ Ag :=
    fun Y _ => md_g_cota hv b H.hn H.K0 H.bn G.bn G.t0 G.t5 G.rn G.en S Y
  have hgN : ∀ Y ∈ md_I D 1 b M N, |md_g hv b N PN θ S Y| ≤ Ag :=
    fun Y _ => md_g_cota hv b hN0 H.K0 H.bN G.bN G.t0 G.t5 G.rN G.eN S Y
  have hcard : ∀ m : ℕ, ((md_I D 1 b M m).card : ℝ) ≤ (2 * M * m + 1 : ℝ) ^ Dp := by
    intro m
    have h1 : (md_I D 1 b M m).card ≤ (md_caja (Fin r ⊕ (fb_base D 1).τ) (M * m)).card :=
      card_le_card (filter_subset _ _)
    rw [md_card_caja] at h1
    have : ((2 * (M * m) + 1) ^ Dp : ℕ) = ((2 * M * m + 1 : ℝ) ^ Dp : ℝ) := by push_cast; ring
    rw [← this]
    exact_mod_cast h1
  have hsumb : ∀ (m : ℕ) (g : (Fin r ⊕ (fb_base D 1).τ → ℤ) → ℝ), (∀ Y ∈ md_I D 1 b M m, |g Y| ≤ Ag) →
      |∑ Y ∈ md_I D 1 b M m, g Y| ≤ (2 * M * m + 1 : ℝ) ^ Dp * Ag := by
    intro m g hg
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hg).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard m) hAg0
  have hM3 : (1 : ℝ) ≤ 2 * M + 3 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith
  have hpow3 : (1 : ℝ) ≤ (2 * M + 3 : ℝ) ^ Dp := one_le_pow₀ hM3
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  rcases Nat.lt_or_ge Dp d with hlt | hge
  · -- más dimensión que puntos: cada término es O(1/m)
    have hsmall : ∀ (m : ℕ), 0 < m → ∀ (Sm : ℝ), |Sm| ≤ (2 * M * m + 1 : ℝ) ^ Dp * Ag →
        (m : ℝ) * |Sm / (m : ℝ) ^ d| ≤ (2 * M + 3 : ℝ) ^ Dp * Ag := by
      intro m hm Sm hS0
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hb : (2 * M * m + 1 : ℝ) ^ Dp ≤ (2 * M + 3 : ℝ) ^ Dp * (m : ℝ) ^ Dp := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith
      have hd1 : (m : ℝ) ^ (Dp + 1) ≤ (m : ℝ) ^ d := pow_le_pow_right₀ hm1 hlt
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ d)]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc (m : ℝ) * |Sm| ≤ (m : ℝ) * ((2 * M + 3 : ℝ) ^ Dp * (m : ℝ) ^ Dp * Ag) :=
            mul_le_mul_of_nonneg_left (hS0.trans (mul_le_mul_of_nonneg_right hb hAg0)) hmr.le
        _ = (2 * M + 3 : ℝ) ^ Dp * Ag * (m : ℝ) ^ (Dp + 1) := by ring
        _ ≤ (2 * M + 3 : ℝ) ^ Dp * Ag * (m : ℝ) ^ d := mul_le_mul_of_nonneg_left hd1 (by positivity)
    have h1 := hsmall n H.hn Sn (hsumb n _ hgn)
    have h2 := hsmall N hN0 SN (hsumb N _ hgN)
    have h3 : (n : ℝ) * |SN / (N : ℝ) ^ d| ≤ (N : ℝ) * |SN / (N : ℝ) ^ d| :=
      mul_le_mul_of_nonneg_right (by rw [hNr]; linarith) (abs_nonneg _)
    calc (n : ℝ) * |Sn / (n : ℝ) ^ d - SN / (N : ℝ) ^ d|
        ≤ (n : ℝ) * |Sn / (n : ℝ) ^ d| + (n : ℝ) * |SN / (N : ℝ) ^ d| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) hn.le
      _ ≤ (2 * M + 3 : ℝ) ^ Dp * Ag + (2 * M + 3 : ℝ) ^ Dp * Ag := by linarith
      _ ≤ _ := by
          have hQ : (0 : ℝ) ≤ 4 * W * (2 * L + 1) :=
            mul_nonneg (mul_nonneg (by norm_num) hW0) (by linarith)
          have hC3 : (0 : ℝ) ≤ (2 * M + 3 : ℝ) ^ Dp := by linarith
          have e : (2 * M + 3 : ℝ) ^ Dp * (3 + 4 * W * (2 * L + 1)) * (X + Ag) -
              ((2 * M + 3 : ℝ) ^ Dp * Ag + (2 * M + 3 : ℝ) ^ Dp * Ag) =
              (2 * M + 3 : ℝ) ^ Dp * (3 + 4 * W * (2 * L + 1)) * X +
                (2 * M + 3 : ℝ) ^ Dp * (1 + 4 * W * (2 * L + 1)) * Ag := by ring
          have h4 : 0 ≤ (2 * M + 3 : ℝ) ^ Dp * (3 + 4 * W * (2 * L + 1)) * X :=
            mul_nonneg (mul_nonneg hC3 (by linarith)) hX0
          have h5 : 0 ≤ (2 * M + 3 : ℝ) ^ Dp * (1 + 4 * W * (2 * L + 1)) * Ag :=
            mul_nonneg (mul_nonneg hC3 (by linarith)) hAg0
          linarith
  · -- d = Dp: el acoplamiento diádico
    classical
    have hdeq : d = Dp := le_antisymm hge hdDp
    set R := M * n + 1 with hR
    have hRr : (R : ℝ) = (M : ℝ) * n + 1 := by rw [hR]; push_cast; ring
    have hRn : (2 * R + 1 : ℝ) ≤ (2 * M + 3) * n := by
      rw [hRr]
      have e : (2 * M + 3 : ℝ) * n - (2 * ((M : ℝ) * n + 1) + 1) = 3 * (n : ℝ) - 3 := by ring
      linarith only [e, hn1]
    have hRpow : (2 * R + 1 : ℝ) ^ Dp ≤ (2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp := by
      rw [← mul_pow]
      have h0 : (0 : ℝ) ≤ 2 * R + 1 := by rw [hRr]; positivity
      exact pow_le_pow_left₀ h0 hRn Dp
    have hnR : (n : ℝ) ≤ 2 * R + 1 := by
      rw [hRr]
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      have hMn : (1 : ℝ) * n ≤ (M : ℝ) * n := mul_le_mul_of_nonneg_right hM1 hn.le
      linarith only [hMn, hn1]
    have hI : md_I D 1 b M n ⊆ md_caja (Fin r ⊕ (fb_base D 1).τ) R :=
      (filter_subset _ _).trans (md_caja_mono _ (by omega))
    have hI' : ∀ y' ∈ md_I D 1 b M N, (fun i => md_phi (y' i)) ∈ md_caja (Fin r ⊕ (fb_base D 1).τ) R := by
      intro y' hy'
      have hc := (filter_subset _ _) hy'
      unfold md_caja at hc ⊢
      rw [Fintype.mem_piFinset] at hc ⊢
      intro i
      have h1 := mem_Icc.mp (hc i)
      have hMN : ((M * N : ℕ) : ℤ) = 2 * ((M * n : ℕ) : ℤ) := by rw [H.hN]; push_cast; ring
      rw [hMN] at h1
      have := md_phi_cota (y' i) (M * n) h1
      rw [mem_Icc]
      push_cast at this ⊢
      constructor <;> omega
    have hL3 : (β₁ : ℤ) + 3 ≤ (L : ℤ) := by rw [hL]; push_cast; omega
    have hL4 : 4 * ((2 * β₁ + 2 : ℕ) : ℤ) + β₁ + 3 ≤ (L : ℤ) := by rw [hL]; push_cast; omega
    have hbueno : ∀ y, md_Bueno hv b n (L : ℤ) y → ∀ e,
        (md_lift y e ∈ md_I D 1 b M N ↔ y ∈ md_I D 1 b M n) ∧
          (y ∈ md_I D 1 b M n → |md_g hv b N PN θ S (md_lift y e) - md_g hv b n Pn θ S y| ≤ X / n) := by
      intro y hy e
      constructor
      · rw [md_I_iff b M hM2 hM N, md_I_iff b M hM2 hM n, H.hN]
        exact md_cond_lift hv b β₁ hβ₁ hL3 hy e
      · intro hyI
        have hcy := (md_I_iff b M hM2 hM n y).mp hyI
        exact (md_g_cmp hv b H G hc0 β₁ hβ₁ (L : ℤ) hL4 T hT hy hcy e S).2
    have habs := md_abstracta (md_I D 1 b M n) (md_I D 1 b M N) (md_g hv b n Pn θ S) (md_g hv b N PN θ S) R
      hI hI' (md_Bueno hv b n (L : ℤ)) hAg0 (div_nonneg hX0 hn.le) hgn hgN hbueno
    -- los puntos malos
    have hmal := md_malos (md_cw hv b) (md_cen n) md_act (md_act_ne hv b hy₁) L R
    have hbad : ((md_caja (Fin r ⊕ (fb_base D 1).τ) R).filter fun y => ¬ md_Bueno hv b n (L : ℤ) y).card ≤
        ((md_caja (Fin r ⊕ (fb_base D 1).τ) R).filter fun Y : Fin r ⊕ (fb_base D 1).τ → ℤ =>
          ¬ ∀ w, md_act w → md_lejos (∑ i, md_cw hv b w i * Y i) (md_cen n w).1 (L : ℤ) ∧
            md_lejos (∑ i, md_cw hv b w i * Y i) (md_cen n w).2 (L : ℤ)).card := by
      apply card_le_card
      intro y hy
      rw [mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2⟩
    set B := ((md_caja (Fin r ⊕ (fb_base D 1).τ) R).filter fun y => ¬ md_Bueno hv b n (L : ℤ) y).card with hB
    have hBr : (B : ℝ) * (2 * R + 1) ≤ W * (2 * (2 * L + 1) * (2 * R + 1 : ℝ) ^ Dp) := by
      have h := le_trans (Nat.mul_le_mul_right (2 * R + 1) hbad) hmal
      exact_mod_cast h
    have hcaja : ((md_caja (Fin r ⊕ (fb_base D 1).τ) R).card : ℝ) = (2 * R + 1 : ℝ) ^ Dp := by
      rw [md_card_caja]; push_cast; ring
    rw [hcaja] at habs
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have hnB : (n : ℝ) * B ≤ W * (2 * (2 * L + 1) * ((2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) := by
      calc (n : ℝ) * B ≤ (2 * R + 1) * B := mul_le_mul_of_nonneg_right hnR hB0
        _ = B * (2 * R + 1) := by ring
        _ ≤ W * (2 * (2 * L + 1) * (2 * R + 1 : ℝ) ^ Dp) := hBr
        _ ≤ W * (2 * (2 * L + 1) * ((2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) := by
            apply mul_le_mul_of_nonneg_left _ hW0
            exact mul_le_mul_of_nonneg_left hRpow (by linarith only [hL0])
    have hnD : (0 : ℝ) < (n : ℝ) ^ Dp := pow_pos hn Dp
    have h2D : (0 : ℝ) < (2 : ℝ) ^ Dp := pow_pos two_pos Dp
    have hND : (N : ℝ) ^ Dp = (2 : ℝ) ^ Dp * (n : ℝ) ^ Dp := by rw [hNr, mul_pow]
    have hdeq' : (fb_base D 1).d = Dp := hdeq
    rw [hdeq']
    have e : Sn / (n : ℝ) ^ Dp - SN / (N : ℝ) ^ Dp =
        -((SN - (2 : ℝ) ^ Dp * Sn) / ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) := by
      rw [hND]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos (mul_pos h2D hnD)]
    rw [mul_div_assoc', div_le_iff₀ (mul_pos h2D hnD)]
    calc (n : ℝ) * |SN - (2 : ℝ) ^ Dp * Sn|
        ≤ (n : ℝ) * ((2 : ℝ) ^ Dp * ((2 * R + 1 : ℝ) ^ Dp * (X / n) + 2 * Ag * B)) :=
          mul_le_mul_of_nonneg_left habs hn.le
      _ = (2 : ℝ) ^ Dp * ((2 * R + 1 : ℝ) ^ Dp * X + 2 * Ag * ((n : ℝ) * B)) := by
          field_simp
          ring
      _ ≤ (2 : ℝ) ^ Dp * ((2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp * X +
            2 * Ag * (W * (2 * (2 * L + 1) * ((2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp)))) := by
          apply mul_le_mul_of_nonneg_left _ h2D.le
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hRpow hX0
          · exact mul_le_mul_of_nonneg_left hnB (by linarith only [hAg0])
      _ ≤ (2 * M + 3 : ℝ) ^ Dp * (3 + 4 * W * (2 * L + 1)) * (X + Ag) *
            ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp) := by
          have hQ : (0 : ℝ) ≤ 4 * W * (2 * L + 1) :=
            mul_nonneg (mul_nonneg (by norm_num) hW0) (by linarith only [hL0])
          have hC3 : (0 : ℝ) ≤ (2 * M + 3 : ℝ) ^ Dp := by linarith only [hpow3]
          have hP : (0 : ℝ) ≤ (2 : ℝ) ^ Dp * (n : ℝ) ^ Dp := (mul_pos h2D hnD).le
          have e2 : (2 * M + 3 : ℝ) ^ Dp * (3 + 4 * W * (2 * L + 1)) * (X + Ag) *
                ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp) -
              (2 : ℝ) ^ Dp * ((2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp * X +
                2 * Ag * (W * (2 * (2 * L + 1) * ((2 * M + 3 : ℝ) ^ Dp * (n : ℝ) ^ Dp)))) =
              ((2 * M + 3 : ℝ) ^ Dp * ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) * (2 + 4 * W * (2 * L + 1)) * X +
                ((2 * M + 3 : ℝ) ^ Dp * ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) * 3 * Ag := by ring
          have h4 : 0 ≤ ((2 * M + 3 : ℝ) ^ Dp * ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) *
              (2 + 4 * W * (2 * L + 1)) * X :=
            mul_nonneg (mul_nonneg (mul_nonneg hC3 hP) (by linarith only [hQ])) hX0
          have h5 : 0 ≤ ((2 * M + 3 : ℝ) ^ Dp * ((2 : ℝ) ^ Dp * (n : ℝ) ^ Dp)) * 3 * Ag :=
            mul_nonneg (mul_nonneg (mul_nonneg hC3 hP) (by norm_num)) hAg0
          linarith only [e2, h4, h5]

end Paso

end ReinasCoste

namespace ReinasCoste

open Finset Diagrama

/-! ## 29. La mayorante diádica -/

theorem md_brecha_mono {c₀ c₀' C₀ : ℝ} {n : ℕ} {x : Fin n → Fin n → ℝ} (h : BrechaFis c₀ C₀ n x)
    (h0 : 0 < c₀') (hle : c₀' ≤ c₀) : BrechaFis c₀' C₀ n x := by
  obtain ⟨_, hcC, hq⟩ := h
  refine ⟨h0, le_trans hle hcC, fun z => ⟨?_, (hq z).2⟩⟩
  have h1 := (hq z).1
  have hs : 0 ≤ ∑ a, z a ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_right hle hs) h1

theorem md_muestra {p : ℝ → ℝ → ℝ} {P : ∀ n, Fin n → Fin n → ℝ} {N₁ : ℕ}
    (hN₁ : ∀ n : ℕ, N₁ ≤ n → ∀ i j : Fin n,
      (n : ℝ) * |P n i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmN : N₁ ≤ m) (i j : Fin m) :
    |P m i j - p ((((i : ℕ) : ℝ) + 1 / 2) / m) ((((j : ℕ) : ℝ) + 1 / 2) / m)| ≤ 1 / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hmr, mul_comm]
  exact hN₁ m hmN i j

theorem md_Xg_sum (D : Diagrama) (K Lp ε : ℝ) (β₁ : ℕ) {c₀ θ : ℝ} (A T : ℝ) (h0 : 0 ≤ 1 - θ * c₀)
    (h1 : 1 - θ * c₀ < 1) : Summable fun S => md_Xg D K Lp ε β₁ c₀ θ A T S := by
  have e : (fun S => md_Xg D K Lp ε β₁ c₀ θ A T S) = fun S : ℕ =>
      (|fb_cD D| * (max K 1 ^ D.q * ((Fintype.card {p // p ∈ fb_FP D} : ℝ) *
        max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} *
        ((D.q : ℝ) * (3 * ε + Lp * (2 * β₁ + 1)) * (θ * A ^ 2) +
          (Fintype.card {p // p ∈ fb_FP D} : ℝ) * (θ * A ^ 2) *
            (3 * ε + Lp * (2 * (2 * ((2 * β₁ + 2 : ℕ) : ℝ)) + 1) +
              θ * (md_CG K Lp ε (2 * β₁ + 2) θ A * T)))))) *
        (1 - θ * c₀) ^ S +
      (|fb_cD D| * (max K 1 ^ D.q * ((Fintype.card {p // p ∈ fb_FP D} : ℝ) *
        max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} *
          (θ * md_CG K Lp ε (2 * β₁ + 2) θ A)))) *
        ((1 + (S : ℝ)) ^ 3 * (1 - θ * c₀) ^ S) := by
    funext S
    unfold md_Xg
    ring
  rw [e]
  exact ((summable_geometric_of_lt_one h0 h1).mul_left _).add ((md_env_sum h0 h1).mul_left _)

theorem md_Ag_sum (D : Diagrama) (K : ℝ) {c₀ θ : ℝ} (A : ℝ) (h0 : 0 ≤ 1 - θ * c₀) (h1 : 1 - θ * c₀ < 1) :
    Summable fun S => md_Ag D K c₀ θ A S := by
  have e : (fun S => md_Ag D K c₀ θ A S) = fun S : ℕ =>
      (|fb_cD D| * (max K 1 ^ D.q * ((Fintype.card {p // p ∈ fb_FP D} : ℝ) *
        max (1 / 2 + A + A ^ 2 / c₀) 1 ^ Fintype.card {p // p ∈ fb_FP D} * (θ * A ^ 2)))) *
          (1 - θ * c₀) ^ S := by
    funext S
    unfold md_Ag
    ring
  rw [e]
  exact (summable_geometric_of_lt_one h0 h1).mul_left _

/-- La mayorante (B.10) en forma diádica: cada capa de la serie cambia en O(1/n) de n a 2n, con constantes
sumables en S. -/
theorem mayoranteDiadica : LeyMayoranteDiadica := by
  intro c K p P hT hP
  obtain ⟨c₀', hc₀', hBr⟩ := brechaFis c K
  have hc0 : 0 < min c₀' 1 := lt_min hc₀' one_pos
  set c₀ := min c₀' 1 with hc₀
  have hc1 : c₀ ≤ 1 := min_le_right _ _
  obtain ⟨⟨Lp, hLip⟩, hsamp⟩ := hP
  obtain ⟨N₁, hN₁⟩ := hsamp 1 one_pos
  refine ⟨1 / 5, by norm_num, fun θ hθ hθ5 D hv hcx => ?_⟩
  -- la red entera de los sitios
  obtain ⟨r, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.q × Fin 2)) (md_Lat D)
  set b : Fin r → Fin D.q × Fin 2 → ℤ := fun i => ((bas i : md_Lat D) : Fin D.q × Fin 2 → ℤ) with hbdef
  have hbmem : ∀ i, b i ∈ md_Lat D := fun i => (bas i).2
  have hbind : LinearIndependent ℤ b :=
    bas.linearIndependent.map' (md_Lat D).subtype (Submodule.ker_subtype _)
  have hBsum : ∀ y : Fin r → ℤ, md_zb b y = ∑ i, y i • b i := by
    intro y
    funext κ
    simp [md_zb, Finset.sum_apply, smul_eq_mul]
  have hmem : ∀ y : Fin r → ℤ, md_zb b y ∈ md_Lat D := by
    intro y
    rw [hBsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbmem i)
  have hspan : ∀ z ∈ md_Lat D, ∃ y : Fin r → ℤ, z = md_zb b y := by
    intro z hz
    refine ⟨fun i => bas.repr ⟨z, hz⟩ i, ?_⟩
    rw [hBsum]
    have := congrArg Subtype.val (bas.sum_repr ⟨z, hz⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  have huniq : ∀ y y' : Fin r → ℤ, md_zb b y = md_zb b y' → y = y' := by
    intro y y' h
    rw [hBsum, hBsum] at h
    have h2 : ∑ i, (y - y') i • b i = 0 := by
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self]
    funext i
    have := Fintype.linearIndependent_iff.mp hbind (y - y') h2 i
    rwa [Pi.sub_apply, sub_eq_zero] at this
  have hdim : r ≤ 2 * D.q - D.rango := md_dim D b hbind hbmem
  obtain ⟨y₁, hy₁⟩ := hspan _ (md_uno_mem D)
  obtain ⟨M₀, -, hM₀⟩ := fc_caja_cota b (fc_indep_real b hbind)
  set M := max M₀ 2 with hMdef
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM : ∀ (m : ℕ) (y : Fin r → ℤ), (∀ κ, 0 ≤ md_zb b y κ ∧ md_zb b y κ ≤ (m : ℤ) - 1) →
      ∀ k, |y k| ≤ ((M * m : ℕ) : ℤ) := by
    intro m y h k
    have h1 := hM₀ m y h k
    refine h1.trans ?_
    have : M₀ * m ≤ M * m := Nat.mul_le_mul_right m (le_max_left _ _)
    exact_mod_cast this
  set β₁ : ℕ := ∑ κ : Fin D.q × Fin 2, ∑ k, 2 * (b k κ).natAbs with hβ₁def
  have hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁ := by
    intro κ
    have h1 : ∑ k, 2 * |b k κ| = ((∑ k, 2 * (b k κ).natAbs : ℕ) : ℤ) := by
      simp [Int.natCast_natAbs, Nat.cast_sum, Nat.cast_mul]
    rw [h1]
    have h2 := single_le_sum (f := fun κ : Fin D.q × Fin 2 => ∑ k, 2 * (b k κ).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ κ)
    exact_mod_cast h2
  -- la envolvente
  set ρ := 1 - θ * c₀ with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; nlinarith
  have hρ1 : ρ < 1 := by rw [hρ]; nlinarith
  have hsum := md_env_sum hρ0 hρ1
  set T := ∑' s : ℕ, (1 + (s : ℝ)) ^ 3 * ρ ^ s with hTdef
  have hTb : ∀ S', ∑ s ∈ range S', (1 + (s : ℝ)) ^ 3 * ρ ^ s ≤ T :=
    fun S' => hsum.sum_le_tsum _ (fun s _ => by positivity)
  set A := max 4 (K + 1 / 2) with hAdef
  set Lp' := max Lp 0 with hLp'
  have hLip' : ∀ x y x' y' : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x' ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 → |p x y - p x' y'| ≤ Lp' * (|x - x'| + |y - y'|) := by
    intro x y x' y' hx hy hx' hy'
    exact (hLip x y x' y' hx hy hx' hy').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set C := (2 * M + 3 : ℝ) ^ Fintype.card (Fin r ⊕ (fb_base D 1).τ) *
    (3 + 4 * Fintype.card (md_W D) * (2 * ((4 * (2 * β₁ + 2) + β₁ + 3 : ℕ) : ℝ) + 1)) with hCdef
  refine ⟨fun S => C * (md_Xg D K Lp' 1 β₁ c₀ θ A T S + md_Ag D K c₀ θ A S), max N₁ 1, ?_, ?_⟩
  · -- sumabilidad
    exact ((md_Xg_sum D K Lp' 1 β₁ A T hρ0 hρ1).add (md_Ag_sum D K A hρ0 hρ1)).mul_left C
  · intro S n hn hn0
    have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have h2n0 : 0 < 2 * n := by omega
    have h2nN : N₁ ≤ 2 * n := by omega
    have hTn := hT n hn0
    have hT2n := hT (2 * n) h2n0
    have hK0 : 0 ≤ K := by
      have := hTn.2.1 ⟨0, hn0⟩ ⟨0, hn0⟩
      linarith [hTn.1]
    have hbn : ∀ i j, 0 ≤ P n i j ∧ P n i j ≤ K := fun i j =>
      ⟨le_trans hTn.1.le (hTn.2.1 i j).1, (hTn.2.1 i j).2⟩
    have hbN : ∀ i j, 0 ≤ P (2 * n) i j ∧ P (2 * n) i j ≤ K := fun i j =>
      ⟨le_trans hT2n.1.le (hT2n.2.1 i j).1, (hT2n.2.1 i j).2⟩
    have H : md_Dos n (2 * n) (P n) (P (2 * n)) p K Lp' 1 :=
      ⟨rfl, hn0, hK0, le_max_right _ _, zero_le_one, hbn, hbN,
        fun i j => md_muestra hN₁ hn0 hnN i j, fun i j => md_muestra hN₁ h2n0 h2nN i j, hLip'⟩
    obtain ⟨hrn, hen⟩ := fa_cotasH hn0 hTn
    obtain ⟨hrN, heN⟩ := fa_cotasH h2n0 hT2n
    have G : md_Ana n (2 * n) (P n) (P (2 * n)) c₀ θ A :=
      ⟨md_brecha_mono (hBr n (P n) hn0 hTn) hc0 (min_le_left _ _),
        md_brecha_mono (hBr (2 * n) (P (2 * n)) h2n0 hT2n) hc0 (min_le_left _ _),
        hc1, hθ, hθ5, hrn, hen, hrN, heN⟩
    exact md_paso b hv hcx hmem hspan huniq M hM2 hM hy₁.symm hdim β₁ hβ₁ H G hc0 T hTb S

end ReinasCoste
