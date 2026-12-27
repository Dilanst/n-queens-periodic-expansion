import ReinasCoste.FilasB
import ReinasCoste.FilasC
import Mathlib.Algebra.BigOperators.Field

/-!
# Prueba: `LeyMallaCasillas` (lem:centered-mesh en dimensión arbitraria)

Cada red de casillas bien formada tiene límite con error o(1/n), sin integrales ni teoría de la medida.

1. Núcleo (§§ B, C, C'): para una función lipschitziana, la suma normalizada de las segundas diferencias
   centradas en una dirección, a la escala 1/m y multiplicada por m, tiende a cero. Energías de pendientes
   en líneas paralelas (Pitágoras entre escalas), supremo de energías medias, sumas de Riemann en la
   dirección transversal y promedio sobre desplazamientos transversales pequeños.
2. Fibras (§§ D–H): la red entera tiene una base (1, b₁, …, b_q) con los b_i en el hiperplano de una
   coordenada; las fibras en la dirección (1, …, 1) son intervalos exactos de la malla. De la escala n a la
   3n se refina primero la fibra y luego cada dirección de la base, con dígitos ternarios centrados. Las
   segundas diferencias van al núcleo; los extremos de las fibras se emparejan por convexidad y las fibras
   cortas son pocas (franjas).
3. Suma triádica (§ I): n |w_n − t| ≤ Σ_j n |w_{3^{j+1} n} − w_{3^j n}|.
4. Rango (§§ J, K): el exponente d es el rango de la red entera: el núcleo racional está generado por la
   base entera y el rango racional de las igualdades no pasa del real.
5. Muestreo (§§ L, M): la tabla difiere del perfil en o(1/n) y hay a lo sumo n^d índices.
-/

namespace ReinasCoste

open Finset Filter Topology

/-! ## A. Sumas en intervalos y cajas -/

/-- Suma telescópica en un intervalo entero. -/
theorem mc_tele (g : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Ico a (a + n), (g (i + 1) - g i) = g (a + n) - g a := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : Ico a (a + ((k + 1 : ℕ) : ℤ)) = insert (a + k) (Ico a (a + k)) := by
      ext x
      simp only [mem_Ico, mem_insert]
      push_cast
      omega
    rw [h, sum_insert (by simp), ih]
    push_cast
    ring_nf

/-- Bloques de longitud r de un intervalo entero simétrico: i = r j + s. -/
theorem mc_sum_bloques (A : ℤ) (r : ℕ) (hr : 0 < r) (f : ℤ → ℝ) :
    ∑ i ∈ Ico (-(A * r)) (A * r), f i = ∑ j ∈ Ico (-A) A, ∑ s ∈ range r, f (r * j + s) := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rw [← sum_product']
  apply sum_nbij' (fun i : ℤ => (i / r, (i % r).toNat)) (fun p : ℤ × ℕ => (r : ℤ) * p.1 + p.2)
  · intro i hi
    rw [mem_Ico] at hi
    rw [mem_product, mem_Ico, mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Int.le_ediv_iff_mul_le hr']
      linarith
    · rw [Int.ediv_lt_iff_lt_mul hr']
      linarith
    · have h1 := Int.emod_nonneg i hr'.ne'
      have h2 := Int.emod_lt_of_pos i hr'
      omega
  · intro p hp
    rw [mem_product, mem_Ico, mem_range] at hp
    rw [mem_Ico]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    constructor
    · nlinarith
    · have : (p.2 : ℤ) < r := by exact_mod_cast h3
      nlinarith
  · intro i _
    have h1 := Int.emod_nonneg i hr'.ne'
    have := Int.ediv_add_emod i r
    simp only
    rw [Int.toNat_of_nonneg h1]
    exact this
  · intro p hp
    rw [mem_product, mem_Ico, mem_range] at hp
    have h3 : (p.2 : ℤ) < r := by exact_mod_cast hp.2
    have h := (Int.ediv_emod_unique (a := (r : ℤ) * p.1 + p.2) (b := r) (q := p.1) (r := p.2) hr').mpr
      ⟨by ring, by positivity, h3⟩
    rw [h.1, h.2, Int.toNat_natCast]
  · intro i _
    simp only
    congr 1
    have h1 := Int.emod_nonneg i hr'.ne'
    rw [Int.toNat_of_nonneg h1]
    exact (Int.ediv_add_emod i r).symm

/-- Bloques de lado ν en una caja simétrica de dimensión cualquiera. -/
theorem mc_sum_bloques_pi {τ : Type*} [Fintype τ] [DecidableEq τ] (A : ℤ) (ν : ℕ) (hν : 0 < ν)
    (f : (τ → ℤ) → ℝ) :
    ∑ κ ∈ Fintype.piFinset (fun _ : τ => Ico (-(A * ν)) (A * ν)), f κ =
      ∑ κ ∈ Fintype.piFinset (fun _ : τ => Ico (-A) A),
        ∑ ρ ∈ Fintype.piFinset (fun _ : τ => Ico (0 : ℤ) ν), f (fun j => ν * κ j + ρ j) := by
  have hν' : (0 : ℤ) < ν := by exact_mod_cast hν
  rw [← sum_product']
  apply sum_nbij' (fun κ : τ → ℤ => ((fun j => κ j / (ν : ℤ)), (fun j => κ j % (ν : ℤ))))
    (fun p : (τ → ℤ) × (τ → ℤ) => fun j => (ν : ℤ) * p.1 j + p.2 j)
  · intro κ hκ
    rw [Fintype.mem_piFinset] at hκ
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have h := mem_Ico.mp (hκ j)
      rw [mem_Ico]
      constructor
      · rw [Int.le_ediv_iff_mul_le hν']
        linarith
      · rw [Int.ediv_lt_iff_lt_mul hν']
        linarith
    · rw [mem_Ico]
      exact ⟨Int.emod_nonneg _ hν'.ne', Int.emod_lt_of_pos _ hν'⟩
  · intro p hp
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := mem_Ico.mp (hp.1 j)
    have h2 := mem_Ico.mp (hp.2 j)
    rw [mem_Ico]
    constructor <;> nlinarith
  · intro κ _
    funext j
    exact Int.ediv_add_emod (κ j) ν
  · intro p hp
    rw [mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    have h : ∀ j, ((ν : ℤ) * p.1 j + p.2 j) / ν = p.1 j ∧ ((ν : ℤ) * p.1 j + p.2 j) % ν = p.2 j :=
      fun j => (Int.ediv_emod_unique hν').mpr ⟨by ring, (mem_Ico.mp (hp.2 j)).1, (mem_Ico.mp (hp.2 j)).2⟩
    exact Prod.ext (funext fun j => (h j).1) (funext fun j => (h j).2)
  · intro κ _
    simp only
    congr 1
    funext j
    exact (Int.ediv_add_emod (κ j) ν).symm

/-- Cauchy–Schwarz: (Σ |x|)² ≤ #s Σ x². -/
theorem mc_cs {α : Type*} (s : Finset α) (x : α → ℝ) :
    (∑ i ∈ s, |x i|) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  exact h

/-- Σ √a ≤ √(#s Σ a) para a ≥ 0. -/
theorem mc_sum_sqrt {α : Type*} (s : Finset α) (a : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, Real.sqrt (a i) ≤ Real.sqrt (s.card * ∑ i ∈ s, a i) := by
  have h := mc_cs s (fun i => Real.sqrt (a i))
  have e : ∑ i ∈ s, |Real.sqrt (a i)| = ∑ i ∈ s, Real.sqrt (a i) :=
    sum_congr rfl fun i _ => abs_of_nonneg (Real.sqrt_nonneg _)
  have e2 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  rw [e, e2] at h
  rw [Real.le_sqrt (sum_nonneg fun i _ => Real.sqrt_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg ha))]
  exact h

/-- Un conjunto de enteros de diámetro a lo sumo 1 tiene a lo sumo 3 elementos. -/
theorem mc_card_diam (S : Finset ℤ) (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y + 1) : S.card ≤ 3 := by
  rcases S.eq_empty_or_nonempty with hS | ⟨x0, hx0⟩
  · simp [hS]
  · have hsub : S ⊆ Icc (x0 - 1) (x0 + 1) := by
      intro y hy
      rw [mem_Icc]
      have := h y hy x0 hx0
      have := h x0 hx0 y hy
      constructor <;> omega
    calc S.card ≤ (Icc (x0 - 1) (x0 + 1)).card := card_le_card hsub
      _ = 3 := by rw [Int.card_Icc]; omega


/-! ## B. Energías de las pendientes en líneas paralelas -/

section Energia

variable {τ : Type*} [Fintype τ] [DecidableEq τ] (H : ℝ → (τ → ℝ) → ℝ) (X' : ℕ)

/-- Pendiente de la escala M en la celda i de la línea w. -/
noncomputable def mc_sig (M : ℕ) (i : ℤ) (w : τ → ℝ) : ℝ :=
  M * (H (((i : ℝ) + 1) / M) w - H ((i : ℝ) / M) w)

/-- Energía de la línea w a la escala M en el intervalo [−X', X']. -/
noncomputable def mc_en (M : ℕ) (w : τ → ℝ) : ℝ :=
  (∑ i ∈ Ico (-((X' : ℤ) * M)) ((X' : ℤ) * M), mc_sig H M i w ^ 2) / M

/-- Energía media de las líneas de la red transversal de paso 1/N. -/
noncomputable def mc_E (M N : ℕ) : ℝ :=
  (∑ κ ∈ Fintype.piFinset (fun _ : τ => Ico (-((X' : ℤ) * N)) ((X' : ℤ) * N)),
    mc_en H X' M (fun j => (κ j : ℝ) / N)) / (N : ℝ) ^ Fintype.card τ

variable {H} {L : ℝ}

omit [DecidableEq τ] in
/-- Lipschitz en las dos variables, con la norma ℓ¹ en la transversal. -/
def mc_Lip (H : ℝ → (τ → ℝ) → ℝ) (L : ℝ) : Prop :=
  ∀ (s s' : ℝ) (w w' : τ → ℝ), |H s w - H s' w'| ≤ L * (|s - s'| + ∑ j, |w j - w' j|)

omit [DecidableEq τ] in
theorem mc_sig_abs (hL : mc_Lip H L)
    (M : ℕ) (hM : 0 < M) (i : ℤ) (w : τ → ℝ) : |mc_sig H M i w| ≤ L := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h := hL (((i : ℝ) + 1) / M) ((i : ℝ) / M) w w
  simp only [sub_self, abs_zero, sum_const_zero, add_zero] at h
  have e : |((i : ℝ) + 1) / M - (i : ℝ) / M| = 1 / M := by
    rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
  rw [e] at h
  unfold mc_sig
  rw [abs_mul, Nat.abs_cast]
  calc (M : ℝ) * |H (((i : ℝ) + 1) / M) w - H ((i : ℝ) / M) w| ≤ M * (L * (1 / M)) :=
        mul_le_mul_of_nonneg_left h hMr.le
    _ = L := by field_simp

omit [DecidableEq τ] in
theorem mc_sig_sq (hL : mc_Lip H L)
    (M : ℕ) (hM : 0 < M) (i : ℤ) (w : τ → ℝ) : mc_sig H M i w ^ 2 ≤ L ^ 2 := by
  have h := mc_sig_abs hL M hM i w
  have h0 := abs_nonneg (mc_sig H M i w)
  nlinarith [sq_abs (mc_sig H M i w)]

omit [DecidableEq τ] in
theorem mc_sig_dif (hL : mc_Lip H L)
    (M : ℕ) (i : ℤ) (w w' : τ → ℝ) :
    |mc_sig H M i w - mc_sig H M i w'| ≤ 2 * M * L * ∑ j, |w j - w' j| := by
  unfold mc_sig
  have h1 := hL (((i : ℝ) + 1) / M) (((i : ℝ) + 1) / M) w w'
  have h2 := hL ((i : ℝ) / M) ((i : ℝ) / M) w w'
  simp only [sub_self, abs_zero, zero_add] at h1 h2
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  have h3 : |H (((i : ℝ) + 1) / M) w - H ((i : ℝ) / M) w - (H (((i : ℝ) + 1) / M) w' - H ((i : ℝ) / M) w')|
      ≤ 2 * L * ∑ j, |w j - w' j| := by
    calc _ = |(H (((i : ℝ) + 1) / M) w - H (((i : ℝ) + 1) / M) w') - (H ((i : ℝ) / M) w - H ((i : ℝ) / M)
        w')| := by
          ring_nf
      _ ≤ |H (((i : ℝ) + 1) / M) w - H (((i : ℝ) + 1) / M) w'| + |H ((i : ℝ) / M) w - H ((i : ℝ) / M) w'| :=
          abs_sub _ _
      _ ≤ _ := by linarith
  calc (M : ℝ) * _ ≤ M * (2 * L * ∑ j, |w j - w' j|) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem mc_card_Ico_sim (A : ℕ) : (Ico (-(A : ℤ)) A).card = 2 * A := by
  rw [Int.card_Ico]; omega

omit [Fintype τ] [DecidableEq τ] in
theorem mc_en_nonneg (M : ℕ) (w : τ → ℝ) : 0 ≤ mc_en H X' M w :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [DecidableEq τ] in
theorem mc_en_le (hL : mc_Lip H L)
    (M : ℕ) (hM : 0 < M) (w : τ → ℝ) : mc_en H X' M w ≤ 2 * X' * L ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold mc_en
  rw [div_le_iff₀ hMr]
  calc ∑ i ∈ Ico (-((X' : ℤ) * M)) ((X' : ℤ) * M), mc_sig H M i w ^ 2
      ≤ ∑ _i ∈ Ico (-((X' : ℤ) * M)) ((X' : ℤ) * M), L ^ 2 := sum_le_sum fun i _ => mc_sig_sq hL M hM i w
    _ = 2 * X' * L ^ 2 * M := by
        rw [sum_const, nsmul_eq_mul]
        have : ((X' : ℤ) * M) = ((X' * M : ℕ) : ℤ) := by push_cast; ring
        rw [this, mc_card_Ico_sim]
        push_cast
        ring

omit [DecidableEq τ] in
theorem mc_en_lip (hL : mc_Lip H L)
    (M : ℕ) (hM : 0 < M) (w w' : τ → ℝ) :
    |mc_en H X' M w - mc_en H X' M w'| ≤ 8 * X' * M * L ^ 2 * ∑ j, |w j - w' j| := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (mc_sig_abs hL M hM 0 w)
  set S := ∑ j, |w j - w' j| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  unfold mc_en
  rw [← sub_div, abs_div, abs_of_pos hMr, div_le_iff₀ hMr, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Ico (-((X' : ℤ) * M)) ((X' : ℤ) * M), |mc_sig H M i w ^ 2 - mc_sig H M i w' ^ 2|
      ≤ ∑ _i ∈ Ico (-((X' : ℤ) * M)) ((X' : ℤ) * M), 4 * M * L ^ 2 * S := by
        refine sum_le_sum fun i _ => ?_
        have h1 := mc_sig_dif hL M i w w'
        have h2 := mc_sig_abs hL M hM i w
        have h3 := mc_sig_abs hL M hM i w'
        rw [sq_sub_sq, abs_mul]
        have h4 : |mc_sig H M i w + mc_sig H M i w'| ≤ 2 * L := by
          calc _ ≤ |mc_sig H M i w| + |mc_sig H M i w'| := abs_add _ _
            _ ≤ 2 * L := by linarith
        calc |mc_sig H M i w + mc_sig H M i w'| * |mc_sig H M i w - mc_sig H M i w'|
            ≤ (2 * L) * (2 * M * L * S) := mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
          _ = 4 * M * L ^ 2 * S := by ring
    _ = 8 * X' * M * L ^ 2 * S * M := by
        rw [sum_const, nsmul_eq_mul]
        have : ((X' : ℤ) * M) = ((X' * M : ℕ) : ℤ) := by push_cast; ring
        rw [this, mc_card_Ico_sim]
        push_cast
        ring


omit [Fintype τ] [DecidableEq τ] in
/-- Las pendientes finas de una celda gruesa suman r veces la pendiente gruesa. -/
theorem mc_sig_bloque (K r : ℕ) (hK : 0 < K) (hr : 0 < r) (j : ℤ) (w : τ → ℝ) :
    ∑ s ∈ range r, mc_sig H (K * r) ((r : ℤ) * j + s) w = r * mc_sig H K j w := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  unfold mc_sig
  rw [← mul_sum]
  have e : ∀ s : ℕ, H (((((r : ℤ) * j + (s : ℤ) : ℤ) : ℝ) + 1) / ((K * r : ℕ) : ℝ)) w -
      H ((((r : ℤ) * j + (s : ℤ) : ℤ) : ℝ) / ((K * r : ℕ) : ℝ)) w =
      H (((r : ℝ) * j + ((s + 1 : ℕ) : ℝ)) / ((K : ℝ) * r)) w - H (((r : ℝ) * j + (s : ℝ)) / ((K : ℝ) *
          r)) w := by
    intro s
    push_cast
    ring_nf
  rw [sum_congr rfl fun s _ => e s,
    sum_range_sub (fun s : ℕ => H (((r : ℝ) * j + (s : ℝ)) / ((K : ℝ) * r)) w) r]
  have e1 : ((r : ℝ) * j + (r : ℝ)) / ((K : ℝ) * r) = ((j : ℝ) + 1) / K := by
    field_simp; ring
  have e2 : ((r : ℝ) * j + ((0 : ℕ) : ℝ)) / ((K : ℝ) * r) = (j : ℝ) / K := by
    field_simp; ring
  rw [e1, e2]
  push_cast
  ring

omit [Fintype τ] [DecidableEq τ] in
/-- Pitágoras: la energía fina menos la gruesa es la suma de los cuadrados de las desviaciones. -/
theorem mc_pitagoras (K r : ℕ) (hK : 0 < K) (hr : 0 < r) (w : τ → ℝ) :
    mc_en H X' (K * r) w - mc_en H X' K w =
      (∑ i ∈ Ico (-((X' : ℤ) * (K * r : ℕ))) ((X' : ℤ) * (K * r : ℕ)),
        (mc_sig H (K * r) i w - mc_sig H K (i / r) w) ^ 2) / (K * r : ℕ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hA : (X' : ℤ) * (K * r : ℕ) = ((X' : ℤ) * K) * r := by push_cast; ring
  unfold mc_en
  rw [hA, mc_sum_bloques _ r hr, mc_sum_bloques _ r hr]
  have hdiv : ∀ j : ℤ, ∀ s ∈ range r, ((r : ℤ) * j + s) / r = j := by
    intro j s hs
    have hs' : (s : ℤ) < r := by exact_mod_cast mem_range.mp hs
    exact ((Int.ediv_emod_unique hr').mpr ⟨by ring, by positivity, hs'⟩).1
  have hin : ∀ j : ℤ, ∑ s ∈ range r, (mc_sig H (K * r) ((r : ℤ) * j + s) w - mc_sig H K (((r : ℤ) * j + s)
      / r) w) ^ 2
      = ∑ s ∈ range r, mc_sig H (K * r) ((r : ℤ) * j + s) w ^ 2 - r * mc_sig H K j w ^ 2 := by
    intro j
    rw [sum_congr rfl fun s hs => by rw [hdiv j s hs]]
    have hb := mc_sig_bloque (H := H) K r hK hr j w
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [← sum_mul, ← mul_sum, hb]
    ring
  rw [sum_congr rfl fun j _ => hin j, sum_sub_distrib, ← mul_sum]
  push_cast
  field_simp
  ring

omit [Fintype τ] [DecidableEq τ] in
/-- La energía crece al refinar. -/
theorem mc_en_mono (K r : ℕ) (hK : 0 < K) (hr : 0 < r) (w : τ → ℝ) :
    mc_en H X' K w ≤ mc_en H X' (K * r) w := by
  have h := mc_pitagoras (H := H) X' K r hK hr w
  have h0 : 0 ≤ (∑ i ∈ Ico (-((X' : ℤ) * (K * r : ℕ))) ((X' : ℤ) * (K * r : ℕ)),
      (mc_sig H (K * r) i w - mc_sig H K (i / r) w) ^ 2) / (K * r : ℕ) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  linarith

theorem mc_card_caja_sim (A : ℕ) :
    (Fintype.piFinset (fun _ : τ => Ico (-(A : ℤ)) A)).card = (2 * A) ^ Fintype.card τ := by
  rw [Fintype.card_piFinset, prod_const, card_univ, mc_card_Ico_sim]

theorem mc_E_nonneg (M N : ℕ) : 0 ≤ mc_E H X' M N :=
  div_nonneg (sum_nonneg fun _ _ => mc_en_nonneg X' M _) (by positivity)

theorem mc_E_le (hL : mc_Lip H L)
    (M N : ℕ) (hM : 0 < M) (hN : 0 < N) :
    mc_E H X' M N ≤ (2 * X') ^ Fintype.card τ * (2 * X' * L ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold mc_E
  rw [div_le_iff₀ (by positivity)]
  have e : ((X' : ℤ) * N) = ((X' * N : ℕ) : ℤ) := by push_cast; ring
  calc ∑ κ ∈ Fintype.piFinset (fun _ : τ => Ico (-((X' : ℤ) * N)) ((X' : ℤ) * N)),
        mc_en H X' M (fun j => (κ j : ℝ) / N)
      ≤ ∑ _κ ∈ Fintype.piFinset (fun _ : τ => Ico (-((X' : ℤ) * N)) ((X' : ℤ) * N)), 2 * X' * L ^ 2 :=
        sum_le_sum fun κ _ => mc_en_le X' hL M hM _
    _ = (2 * X') ^ Fintype.card τ * (2 * X' * L ^ 2) * (N : ℝ) ^ Fintype.card τ := by
        rw [sum_const, nsmul_eq_mul, e, mc_card_caja_sim]
        push_cast
        rw [mul_pow]
        ring

/-- La energía media crece al refinar las pendientes. -/
theorem mc_E_mono (K r N : ℕ) (hK : 0 < K) (hr : 0 < r) : mc_E H X' K N ≤ mc_E H X' (K * r) N := by
  unfold mc_E
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun κ _ => mc_en_mono X' K r hK hr _

/-- Riemann en la dirección transversal: refinar la red de líneas cambia poco la energía media. -/
theorem mc_riemann (hL : mc_Lip H L)
    (M : ℕ) (hM : 0 < M) (N ν : ℕ) (hN : 0 < N) (hν : 0 < ν) :
    |mc_E H X' M (N * ν) - mc_E H X' M N| ≤
      (2 * X') ^ Fintype.card τ * (8 * X' * M * L ^ 2 * Fintype.card τ) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  have hNνr : (0 : ℝ) < ((N * ν : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hN hν
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (mc_sig_abs hL M hM 0 (fun _ => 0))
  set C : ℝ := 8 * X' * M * L ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hbox : ((X' : ℤ) * (N * ν : ℕ)) = ((X' : ℤ) * N) * ν := by push_cast; ring
  have hcardρ : (Fintype.piFinset (fun _ : τ => Ico (0 : ℤ) ν)).card = ν ^ Fintype.card τ := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Ico]
    simp
  set B := Fintype.piFinset (fun _ : τ => Ico (-((X' : ℤ) * N)) ((X' : ℤ) * N)) with hB
  set Rh := Fintype.piFinset (fun _ : τ => Ico (0 : ℤ) ν) with hRh
  have hfine : mc_E H X' M (N * ν) = (∑ κ ∈ B, ∑ ρ ∈ Rh,
      mc_en H X' M (fun j => (((ν : ℤ) * κ j + ρ j : ℤ) : ℝ) / (N * ν : ℕ))) /
        ((N * ν : ℕ) : ℝ) ^ Fintype.card τ := by
    unfold mc_E
    rw [hbox, mc_sum_bloques_pi _ ν hν]
  have hcoarse : mc_E H X' M N = (∑ κ ∈ B, ∑ _ρ ∈ Rh, mc_en H X' M (fun j => (κ j : ℝ) / N)) /
      ((N * ν : ℕ) : ℝ) ^ Fintype.card τ := by
    unfold mc_E
    simp only [sum_const, hcardρ, nsmul_eq_mul]
    rw [← mul_sum]
    push_cast
    rw [mul_pow]
    field_simp
    ring
  have hterm : ∀ κ : τ → ℤ, ∀ ρ ∈ Rh,
      |mc_en H X' M (fun j => (((ν : ℤ) * κ j + ρ j : ℤ) : ℝ) / (N * ν : ℕ)) -
        mc_en H X' M (fun j => (κ j : ℝ) / N)| ≤ C * Fintype.card τ / N := by
    intro κ ρ hρ
    refine (mc_en_lip X' hL M hM _ _).trans ?_
    rw [hC, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ j, |(((ν : ℤ) * κ j + ρ j : ℤ) : ℝ) / (N * ν : ℕ) - (κ j : ℝ) / N|
        ≤ ∑ _j : τ, 1 / (N : ℝ) := by
          refine sum_le_sum fun j _ => ?_
          have hρj := mem_Ico.mp ((Fintype.mem_piFinset.mp hρ) j)
          have h1 : (0 : ℝ) ≤ ρ j := by exact_mod_cast hρj.1
          have h2 : (ρ j : ℝ) < ν := by exact_mod_cast hρj.2
          have e : (((ν : ℤ) * κ j + ρ j : ℤ) : ℝ) / (N * ν : ℕ) - (κ j : ℝ) / N = (ρ j : ℝ) / (N * ν) := by
            push_cast
            field_simp
            ring
          rw [e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hNr]
          nlinarith
      _ = Fintype.card τ / N := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  have hdif : mc_E H X' M (N * ν) - mc_E H X' M N = (∑ κ ∈ B, ∑ ρ ∈ Rh,
      (mc_en H X' M (fun j => (((ν : ℤ) * κ j + ρ j : ℤ) : ℝ) / (N * ν : ℕ)) -
        mc_en H X' M (fun j => (κ j : ℝ) / N))) / ((N * ν : ℕ) : ℝ) ^ Fintype.card τ := by
    rw [hfine, hcoarse, ← sub_div]
    congr 1
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun κ _ => by rw [← sum_sub_distrib]
  have hpos : (0 : ℝ) < ((N * ν : ℕ) : ℝ) ^ Fintype.card τ := pow_pos hNνr _
  rw [hdif, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have e2 : ((X' : ℤ) * N) = ((X' * N : ℕ) : ℤ) := by push_cast; ring
  have hcardB : (B.card : ℝ) = (2 * X' * N : ℝ) ^ Fintype.card τ := by
    rw [hB, e2, mc_card_caja_sim]
    push_cast
    ring
  calc |∑ κ ∈ B, ∑ ρ ∈ Rh, (mc_en H X' M (fun j => (((ν : ℤ) * κ j + ρ j : ℤ) : ℝ) / (N * ν : ℕ)) -
          mc_en H X' M (fun j => (κ j : ℝ) / N))|
      ≤ ∑ _κ ∈ B, ∑ _ρ ∈ Rh, C * Fintype.card τ / N :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun κ _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ hρ => hterm κ ρ hρ))
    _ = (2 * X') ^ Fintype.card τ * (C * Fintype.card τ) / N * ((N * ν : ℕ) : ℝ) ^ Fintype.card τ := by
        rw [sum_const, sum_const, hcardρ, nsmul_eq_mul, nsmul_eq_mul, hcardB]
        push_cast
        rw [mul_pow, mul_pow, mul_pow]
        field_simp
        ring


/-! ## C. Segundas diferencias en una línea -/

/-- La celda fina central del punto de índice η0 (escala fina K · 2m). -/
def mc_I0 (c0 : ℤ) (K : ℕ) (η0 : ℤ) : ℤ := (2 * η0 + c0) * K

/-- Las celdas finas de la plantilla de η0. -/
def mc_St (c0 : ℤ) (K : ℕ) (η0 : ℤ) : Finset ℤ := Ico (mc_I0 c0 K η0 - 2 * K) (mc_I0 c0 K η0 + 2 * K)

omit [DecidableEq τ] in
/-- Cota puntual de la segunda diferencia en una línea. -/
theorem mc_linea_punto (hL : mc_Lip H L)
    (c0 : ℤ) (K m : ℕ) (hK : 0 < K) (hm : 0 < m) (w : τ → ℝ) (η0 : ℤ) :
    |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) w + H (((η0 : ℝ) + c0 / 2) / m - 1 / m) w -
        2 * H (((η0 : ℝ) + c0 / 2) / m) w|
    ≤ (if ∀ i ∈ mc_St c0 K η0, i / ((2 * m : ℕ) : ℤ) = mc_I0 c0 K η0 / ((2 * m : ℕ) : ℤ) then 0
        else 2 * L / m) +
      (∑ i ∈ mc_St c0 K η0, |mc_sig H (K * (2 * m)) i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w|) /
        ((K * (2 * m) : ℕ) : ℝ) := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (mc_sig_abs hL 1 one_pos 0 w)
  set M : ℕ := K * (2 * m) with hMdef
  have hMpos : 0 < M := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set I0 := mc_I0 c0 K η0 with hI0
  set g : ℤ → ℝ := fun i => H ((i : ℝ) / M) w with hg
  have hMK : (M : ℝ) = K * (2 * m) := by rw [hMdef]; push_cast; ring
  have hp0 : ((η0 : ℝ) + c0 / 2) / m = ((I0 : ℤ) : ℝ) / M := by
    rw [hI0, mc_I0, hMK]; push_cast; field_simp; ring
  have hp1 : ((η0 : ℝ) + c0 / 2) / m + 1 / m = ((I0 + 2 * K : ℤ) : ℝ) / M := by
    rw [hI0, mc_I0, hMK]; push_cast; field_simp; ring
  have hp2 : ((η0 : ℝ) + c0 / 2) / m - 1 / m = ((I0 - 2 * K : ℤ) : ℝ) / M := by
    rw [hI0, mc_I0, hMK]; push_cast; field_simp; ring
  rw [hp1, hp2, hp0]
  have hsig : ∀ i : ℤ, mc_sig H M i w = M * (g (i + 1) - g i) := by
    intro i
    simp only [mc_sig, hg, Int.cast_add, Int.cast_one]
  have htel : ∀ a : ℤ, ∀ n : ℕ, g (a + n) - g a = (∑ i ∈ Ico a (a + n), mc_sig H M i w) / M := by
    intro a n
    rw [← mc_tele g a n, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hsig]
    field_simp
  have hR : g (I0 + 2 * K) - g I0 = (∑ i ∈ Ico I0 (I0 + 2 * K), mc_sig H M i w) / M := by
    have := htel I0 (2 * K)
    push_cast at this
    exact this
  have hLft : g I0 - g (I0 - 2 * K) = (∑ i ∈ Ico (I0 - 2 * K) I0, mc_sig H M i w) / M := by
    have := htel (I0 - 2 * K) (2 * K)
    push_cast at this
    rwa [sub_add_cancel] at this
  have hΔ : g (I0 + 2 * K) + g (I0 - 2 * K) - 2 * g I0 =
      ((∑ i ∈ Ico I0 (I0 + 2 * K), mc_sig H M i w) - ∑ i ∈ Ico (I0 - 2 * K) I0, mc_sig H M i w) / M := by
    rw [sub_div, ← hR, ← hLft]
    ring
  have hdev0 : 0 ≤ (∑ i ∈ mc_St c0 K η0, |mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w|) / M :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hMr.le
  split_ifs with hnc
  · rw [zero_add]
    show |g (I0 + 2 * K) + g (I0 - 2 * K) - 2 * g I0| ≤ _
    rw [hΔ, abs_div, abs_of_pos hMr]
    apply div_le_div_of_nonneg_right _ hMr.le
    set c := mc_sig H K (I0 / ((2 * m : ℕ) : ℤ)) w with hc
    have hcard1 : (Ico I0 (I0 + 2 * K)).card = 2 * K := by rw [Int.card_Ico]; omega
    have hcard2 : (Ico (I0 - 2 * K) I0).card = 2 * K := by rw [Int.card_Ico]; omega
    have hsplit : mc_St c0 K η0 = Ico (I0 - 2 * K) I0 ∪ Ico I0 (I0 + 2 * K) := by
      rw [mc_St, ← hI0, Ico_union_Ico_eq_Ico (by omega) (by omega)]
    have hdisj : Disjoint (Ico (I0 - 2 * K) I0) (Ico I0 (I0 + 2 * K)) := Ico_disjoint_Ico_consecutive _ _ _
    have hin : ∀ i ∈ mc_St c0 K η0, mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w = c := by
      intro i hi
      rw [hnc i hi]
    have e1 : ∑ i ∈ Ico I0 (I0 + 2 * K), mc_sig H M i w =
        ∑ i ∈ Ico I0 (I0 + 2 * K), (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w) + 2 * K * c := by
      rw [sum_sub_distrib]
      rw [sum_congr rfl fun i hi => hin i (by rw [hsplit]; exact mem_union_right _ hi)]
      rw [sum_const, hcard1, nsmul_eq_mul]
      push_cast
      ring
    have e2 : ∑ i ∈ Ico (I0 - 2 * K) I0, mc_sig H M i w =
        ∑ i ∈ Ico (I0 - 2 * K) I0, (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w) + 2 * K * c := by
      rw [sum_sub_distrib]
      rw [sum_congr rfl fun i hi => hin i (by rw [hsplit]; exact mem_union_left _ hi)]
      rw [sum_const, hcard2, nsmul_eq_mul]
      push_cast
      ring
    rw [e1, e2, hsplit, sum_union hdisj]
    calc |∑ i ∈ Ico I0 (I0 + 2 * K), (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w) + 2 * K * c -
          (∑ i ∈ Ico (I0 - 2 * K) I0, (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w) + 2 * K * c)|
        = |∑ i ∈ Ico I0 (I0 + 2 * K), (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w) -
          ∑ i ∈ Ico (I0 - 2 * K) I0, (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w)| := by
          ring_nf
      _ ≤ |∑ i ∈ Ico I0 (I0 + 2 * K), (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w)| +
          |∑ i ∈ Ico (I0 - 2 * K) I0, (mc_sig H M i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w)| := abs_sub _ _
      _ ≤ _ := by
          rw [add_comm]
          exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
  · have hb : ∀ a b : ℤ, |g a - g b| ≤ L * |((a : ℝ) - b) / M| := by
      intro a b
      have := hL ((a : ℝ) / M) ((b : ℝ) / M) w w
      simp only [sub_self, abs_zero, sum_const_zero, add_zero] at this
      rw [sub_div]
      exact this
    have h1 := hb (I0 + 2 * K) I0
    have h2 := hb I0 (I0 - 2 * K)
    have e : |(((I0 + 2 * K : ℤ) : ℝ) - (I0 : ℝ)) / M| = 1 / m := by
      push_cast
      rw [add_sub_cancel_left, hMK, abs_of_pos (by positivity)]
      field_simp
      ring
    have e' : |((I0 : ℝ) - ((I0 - 2 * K : ℤ) : ℝ)) / M| = 1 / m := by
      push_cast
      rw [sub_sub_cancel, hMK, abs_of_pos (by positivity)]
      field_simp
      ring
    rw [e] at h1
    rw [e'] at h2
    show |g (I0 + 2 * K) + g (I0 - 2 * K) - 2 * g I0| ≤ _
    calc |g (I0 + 2 * K) + g (I0 - 2 * K) - 2 * g I0| = |(g (I0 + 2 * K) - g I0) - (g I0 - g (I0 - 2 *
        K))| := by
          ring_nf
      _ ≤ |g (I0 + 2 * K) - g I0| + |g I0 - g (I0 - 2 * K)| := abs_sub _ _
      _ ≤ L * (1 / m) + L * (1 / m) := add_le_add h1 h2
      _ = 2 * L / m := by ring
      _ ≤ _ := le_add_of_nonneg_right hdev0


omit [Fintype τ] [DecidableEq τ] in
/-- Las plantillas que cruzan un nodo de la escala gruesa son pocas. -/
theorem mc_cuenta_cruces (X X' : ℕ) (hX : X + 2 ≤ X') (c0 : ℤ) (hc0 : |c0| ≤ 2) (K m : ℕ) (hK : 0 < K)
    (hm : 0 < m) :
    ((Icc (-((X : ℤ) * m)) ((X : ℤ) * m)).filter (fun η0 =>
      ¬ ∀ i ∈ mc_St c0 K η0, i / ((2 * m : ℕ) : ℤ) = mc_I0 c0 K η0 / ((2 * m : ℕ) : ℤ))).card ≤
      3 * (2 * X' * K + 1) := by
  classical
  have h2m : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hc := abs_le.mp hc0
  set S := (Icc (-((X : ℤ) * m)) ((X : ℤ) * m)).filter (fun η0 =>
      ¬ ∀ i ∈ mc_St c0 K η0, i / ((2 * m : ℕ) : ℤ) = mc_I0 c0 K η0 / ((2 * m : ℕ) : ℤ)) with hS
  set a : ℤ → ℤ := fun η0 => (mc_I0 c0 K η0 + 2 * K - 1) / ((2 * m : ℕ) : ℤ) with ha
  have hup : ∀ η0, ((2 * m : ℕ) : ℤ) * a η0 ≤ mc_I0 c0 K η0 + 2 * K - 1 := fun η0 => Int.mul_ediv_self_le
      h2m.ne'
  have hlow : ∀ η0 ∈ S, mc_I0 c0 K η0 - 2 * K < ((2 * m : ℕ) : ℤ) * a η0 := by
    intro η0 hη
    rw [hS, mem_filter] at hη
    by_contra hc'
    push_neg at hc'
    apply hη.2
    have hall : ∀ i ∈ mc_St c0 K η0, i / ((2 * m : ℕ) : ℤ) = a η0 := by
      intro i hi
      rw [mc_St, mem_Ico] at hi
      apply le_antisymm
      · exact Int.ediv_le_ediv h2m (by omega)
      · rw [Int.le_ediv_iff_mul_le h2m]
        linarith
    have hI : mc_I0 c0 K η0 ∈ mc_St c0 K η0 := by
      rw [mc_St, mem_Ico]
      constructor <;> omega
    intro i hi
    rw [hall i hi, hall _ hI]
  have himg : S.image a ⊆ Icc (-((X' : ℤ) * K)) ((X' : ℤ) * K) := by
    intro b hb
    rw [mem_image] at hb
    obtain ⟨η0, hη, rfl⟩ := hb
    have hη' := mem_Icc.mp (mem_filter.mp hη).1
    have hX' : ((X : ℤ) + 2) ≤ X' := by exact_mod_cast hX
    have e1 : (2 * η0 + c0) * K ≥ (-2 * ((X : ℤ) * m) - 2) * K := by
      apply mul_le_mul_of_nonneg_right _ hK'.le; linarith
    have e2 : (2 * η0 + c0) * K ≤ (2 * ((X : ℤ) * m) + 2) * K := by
      apply mul_le_mul_of_nonneg_right _ hK'.le; linarith
    have e3 : ((X : ℤ) + 2) * K * m ≤ X' * K * m := by
      apply mul_le_mul_of_nonneg_right _ hm'.le
      exact mul_le_mul_of_nonneg_right hX' hK'.le
    rw [mem_Icc]
    constructor
    · rw [ha]
      simp only
      rw [Int.le_ediv_iff_mul_le h2m, mc_I0]
      push_cast
      nlinarith
    · rw [ha]
      simp only
      have : (mc_I0 c0 K η0 + 2 * K - 1) / ((2 * m : ℕ) : ℤ) < (X' : ℤ) * K + 1 := by
        rw [Int.ediv_lt_iff_lt_mul h2m, mc_I0]
        push_cast
        nlinarith
      omega
  have hfib : ∀ b ∈ S.image a, (S.filter (fun η0 => a η0 = b)).card ≤ 3 := by
    intro b _
    apply mc_card_diam
    intro x hx y hy
    rw [mem_filter] at hx hy
    by_contra hxy
    push_neg at hxy
    have h1 := hlow x hx.1
    have h2 := hup y
    rw [hx.2] at h1
    rw [hy.2] at h2
    have : (2 * y + c0 + 2) * (K : ℤ) ≤ (2 * x + c0 - 2) * K := by
      apply mul_le_mul_of_nonneg_right _ hK'.le; linarith
    simp only [mc_I0] at h1 h2
    nlinarith
  calc S.card ≤ 3 * (S.image a).card := card_le_mul_card_image S 3 hfib
    _ ≤ 3 * (Icc (-((X' : ℤ) * K)) ((X' : ℤ) * K)).card := Nat.mul_le_mul_left _ (card_le_card himg)
    _ = 3 * (2 * X' * K + 1) := by
        have e : ((X' : ℤ) * K) = ((X' * K : ℕ) : ℤ) := by push_cast; ring
        rw [e, Int.card_Icc]
        have : (((X' * K : ℕ) : ℤ) + 1 - -((X' * K : ℕ) : ℤ)).toNat = 2 * (X' * K) + 1 := by omega
        rw [this]
        ring

omit [Fintype τ] [DecidableEq τ] in
/-- Cada celda fina está en a lo sumo tres plantillas. -/
theorem mc_solape (X X' : ℕ) (hX : X + 2 ≤ X') (c0 : ℤ) (hc0 : |c0| ≤ 2) (K m : ℕ) (hK : 0 < K) (hm : 0 < m)
    (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ η0 ∈ Icc (-((X : ℤ) * m)) ((X : ℤ) * m), ∑ i ∈ mc_St c0 K η0, f i ≤
      3 * ∑ i ∈ Ico (-((X' : ℤ) * (K * (2 * m) : ℕ))) ((X' : ℤ) * (K * (2 * m) : ℕ)), f i := by
  classical
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hc := abs_le.mp hc0
  have hX' : ((X : ℤ) + 2) ≤ X' := by exact_mod_cast hX
  set B := Icc (-((X : ℤ) * m)) ((X : ℤ) * m) with hB
  set R := Ico (-((X' : ℤ) * (K * (2 * m) : ℕ))) ((X' : ℤ) * (K * (2 * m) : ℕ)) with hR
  have hsub : ∀ η0 ∈ B, mc_St c0 K η0 ⊆ R := by
    intro η0 hη i hi
    rw [hB, mem_Icc] at hη
    rw [mc_St, mc_I0, mem_Ico] at hi
    rw [hR, mem_Ico]
    have e1 : (2 * η0 + c0) * K ≥ (-2 * ((X : ℤ) * m) - 2) * K := by
      apply mul_le_mul_of_nonneg_right _ hK'.le; linarith
    have e2 : (2 * η0 + c0) * K ≤ (2 * ((X : ℤ) * m) + 2) * K := by
      apply mul_le_mul_of_nonneg_right _ hK'.le; linarith
    have e3 : ((X : ℤ) + 2) * K * m ≤ X' * K * m := by
      apply mul_le_mul_of_nonneg_right _ hm'.le
      exact mul_le_mul_of_nonneg_right hX' hK'.le
    push_cast
    constructor <;> nlinarith
  have h1 : ∀ η0 ∈ B, ∑ i ∈ mc_St c0 K η0, f i = ∑ i ∈ R, if i ∈ mc_St c0 K η0 then f i else 0 := by
    intro η0 hη
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub η0 hη)]
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have : (B.filter (fun η0 => i ∈ mc_St c0 K η0)).card ≤ 3 := by
    apply mc_card_diam
    intro x hx y hy
    rw [mem_filter, mc_St, mc_I0, mem_Ico] at hx hy
    by_contra hxy
    push_neg at hxy
    have : (2 * y + c0 + 2) * (K : ℤ) ≤ (2 * x + c0 - 2) * K := by
      apply mul_le_mul_of_nonneg_right _ hK'.le; linarith
    linarith [hx.2.1, hy.2.2]
  calc f i * ((B.filter (fun η0 => i ∈ mc_St c0 K η0)).card : ℝ) ≤ f i * 3 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast this) (hf i)
    _ = 3 * f i := mul_comm _ _

omit [DecidableEq τ] in
/-- Cota en una línea: segundas diferencias centradas frente a la desviación de las pendientes finas. -/
theorem mc_linea (hL : mc_Lip H L)
    (X X' : ℕ) (hX : X + 2 ≤ X') (c0 : ℤ) (hc0 : |c0| ≤ 2) (K m : ℕ) (hK : 0 < K) (hm : 0 < m)
    (w : τ → ℝ) :
    ∑ η0 ∈ Icc (-((X : ℤ) * m)) ((X : ℤ) * m),
      |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) w + H (((η0 : ℝ) + c0 / 2) / m - 1 / m) w -
        2 * H (((η0 : ℝ) + c0 / 2) / m) w|
    ≤ 6 * L * (2 * X' * K + 1) / m +
      3 * (∑ i ∈ Ico (-((X' : ℤ) * (K * (2 * m) : ℕ))) ((X' : ℤ) * (K * (2 * m) : ℕ)),
        |mc_sig H (K * (2 * m)) i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w|) / ((K * (2 * m) : ℕ) : ℝ) := by
  classical
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (mc_sig_abs hL 1 one_pos 0 w)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hMr : (0 : ℝ) < ((K * (2 * m) : ℕ) : ℝ) := by
    have : 0 < K * (2 * m) := by positivity
    exact_mod_cast this
  set B := Icc (-((X : ℤ) * m)) ((X : ℤ) * m) with hB
  set P : ℤ → Prop := fun η0 =>
    ∀ i ∈ mc_St c0 K η0, i / ((2 * m : ℕ) : ℤ) = mc_I0 c0 K η0 / ((2 * m : ℕ) : ℤ) with hP
  set dev : ℤ → ℝ := fun i => |mc_sig H (K * (2 * m)) i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w| with hdev
  calc _ ≤ ∑ η0 ∈ B, ((if P η0 then 0 else 2 * L / m) + (∑ i ∈ mc_St c0 K η0, dev i) / ((K * (2 * m) : ℕ)
      : ℝ)) :=
        sum_le_sum fun η0 _ => mc_linea_punto hL c0 K m hK hm w η0
    _ = (B.filter (fun η0 => ¬ P η0)).card * (2 * L / m) +
          (∑ η0 ∈ B, ∑ i ∈ mc_St c0 K η0, dev i) / ((K * (2 * m) : ℕ) : ℝ) := by
        rw [sum_add_distrib, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, Finset.sum_div]
    _ ≤ (3 * (2 * X' * K + 1) : ℕ) * (2 * L / m) +
          (3 * ∑ i ∈ Ico (-((X' : ℤ) * (K * (2 * m) : ℕ))) ((X' : ℤ) * (K * (2 * m) : ℕ)), dev i) /
            ((K * (2 * m) : ℕ) : ℝ) := by
        gcongr
        · exact mc_cuenta_cruces X X' hX c0 hc0 K m hK hm
        · exact mc_solape X X' hX c0 hc0 K m hK hm dev (fun i => abs_nonneg _)
    _ = _ := by
        push_cast
        ring


omit [DecidableEq τ] in
/-- La misma cota con la energía: Cauchy–Schwarz y Pitágoras. -/
theorem mc_linea_sqrt (hL : mc_Lip H L)
    (X : ℕ) (c0 : ℤ) (hc0 : |c0| ≤ 2) (K m : ℕ) (hK : 0 < K) (hm : 0 < m) (w : τ → ℝ) :
    ∑ η0 ∈ Icc (-((X : ℤ) * m)) ((X : ℤ) * m),
      |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) w + H (((η0 : ℝ) + c0 / 2) / m - 1 / m) w -
        2 * H (((η0 : ℝ) + c0 / 2) / m) w|
    ≤ 6 * L * (2 * (X + 2 : ℕ) * K + 1) / m +
      Real.sqrt (9 * (2 * (X + 2 : ℕ)) * (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w)) := by
  have h2m : 0 < 2 * m := by omega
  have hMpos : 0 < K * (2 * m) := by positivity
  have hMr : (0 : ℝ) < ((K * (2 * m) : ℕ) : ℝ) := by exact_mod_cast hMpos
  refine (mc_linea hL X (X + 2) le_rfl c0 hc0 K m hK hm w).trans (add_le_add_left ?_ _)
  set R := Ico (-(((X + 2 : ℕ) : ℤ) * (K * (2 * m) : ℕ))) (((X + 2 : ℕ) : ℤ) * (K * (2 * m) : ℕ)) with hR
  set x : ℤ → ℝ := fun i => mc_sig H (K * (2 * m)) i w - mc_sig H K (i / ((2 * m : ℕ) : ℤ)) w with hx
  have hpit := mc_pitagoras (H := H) (X + 2) K (2 * m) hK h2m w
  have hcardR : (R.card : ℝ) = 2 * (X + 2 : ℕ) * ((K * (2 * m) : ℕ) : ℝ) := by
    have e : ((X + 2 : ℕ) : ℤ) * ((K * (2 * m) : ℕ) : ℤ) = (((X + 2) * (K * (2 * m)) : ℕ) : ℤ) := by
        push_cast; ring
    rw [hR, e, mc_card_Ico_sim]
    push_cast
    ring
  have hcs := mc_cs R x
  have hsq : ∑ i ∈ R, x i ^ 2 = ((K * (2 * m) : ℕ) : ℝ) *
      (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w) := by
    rw [hpit, mul_div_cancel₀ _ hMr.ne']
  rw [hsq, hcardR] at hcs
  have hS0 : 0 ≤ ∑ i ∈ R, |x i| := sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∑ i ∈ R, |x i| ≤ ((K * (2 * m) : ℕ) : ℝ) *
      Real.sqrt (2 * (X + 2 : ℕ) * (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w)) := by
    rw [← Real.sqrt_sq hMr.le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    calc (∑ i ∈ R, |x i|) ^ 2 ≤ 2 * (X + 2 : ℕ) * ((K * (2 * m) : ℕ) : ℝ) *
          (((K * (2 * m) : ℕ) : ℝ) * (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w)) := hcs
      _ = _ := by ring
  calc 3 * (∑ i ∈ R, |x i|) / ((K * (2 * m) : ℕ) : ℝ)
      ≤ 3 * (((K * (2 * m) : ℕ) : ℝ) * Real.sqrt (2 * (X + 2 : ℕ) *
          (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w))) / ((K * (2 * m) : ℕ) : ℝ) := by gcongr
    _ = 3 * Real.sqrt (2 * (X + 2 : ℕ) * (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w)) := by
        rw [mul_comm (((K * (2 * m) : ℕ) : ℝ)), ← mul_assoc, mul_div_assoc, div_self hMr.ne', mul_one]
    _ = Real.sqrt (9 * (2 * (X + 2 : ℕ)) * (mc_en H (X + 2) (K * (2 * m)) w - mc_en H (X + 2) K w)) := by
        rw [mul_assoc 9, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        have : Real.sqrt 9 = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]

omit [DecidableEq τ] in
/-- Mover la línea transversalmente cambia poco la segunda diferencia. -/
theorem mc_trans (hL : mc_Lip H L)
    (s h : ℝ) (w w' : τ → ℝ) :
    |H (s + h) w + H (s - h) w - 2 * H s w| ≤
      |H (s + h) w' + H (s - h) w' - 2 * H s w'| + 4 * L * ∑ j, |w j - w' j| := by
  have h1 := hL (s + h) (s + h) w w'
  have h2 := hL (s - h) (s - h) w w'
  have h3 := hL s s w w'
  simp only [sub_self, abs_zero, zero_add] at h1 h2 h3
  have e : H (s + h) w + H (s - h) w - 2 * H s w = (H (s + h) w' + H (s - h) w' - 2 * H s w') +
      ((H (s + h) w - H (s + h) w') + (H (s - h) w - H (s - h) w') - 2 * (H s w - H s w')) := by ring
  rw [e]
  refine (abs_add _ _).trans (add_le_add_left ?_ _)
  calc |(H (s + h) w - H (s + h) w') + (H (s - h) w - H (s - h) w') - 2 * (H s w - H s w')|
      ≤ |H (s + h) w - H (s + h) w'| + |H (s - h) w - H (s - h) w'| + |2 * (H s w - H s w')| := by
        refine (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ _ := by
        rw [abs_mul, abs_two]
        linarith


omit [DecidableEq τ] in
/-- Promedio sobre desplazamientos transversales pequeños. -/
theorem mc_promedio (hL : mc_Lip H L)
    [DecidableEq τ] (X : ℕ) (c0 : ℤ) (m T J : ℕ) (hm : 0 < m) (hT : 0 < T) (hJ : 0 < J) (w : τ → ℝ) :
    ∑ η0 ∈ Icc (-((X : ℤ) * m)) ((X : ℤ) * m),
      |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) w + H (((η0 : ℝ) + c0 / 2) / m - 1 / m) w -
        2 * H (((η0 : ℝ) + c0 / 2) / m) w| ≤
    (∑ o ∈ Fintype.piFinset (fun _ : τ => range J), ∑ η0 ∈ Icc (-((X : ℤ) * m)) ((X : ℤ) * m),
      |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) (fun j => w j + (o j : ℝ) / (T * J * m)) +
        H (((η0 : ℝ) + c0 / 2) / m - 1 / m) (fun j => w j + (o j : ℝ) / (T * J * m)) -
        2 * H (((η0 : ℝ) + c0 / 2) / m) (fun j => w j + (o j : ℝ) / (T * J * m))|) /
      (J : ℝ) ^ Fintype.card τ +
    (Icc (-((X : ℤ) * m)) ((X : ℤ) * m)).card * (4 * L * Fintype.card τ / (T * m)) := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (mc_sig_abs hL 1 one_pos 0 w)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set O := Fintype.piFinset (fun _ : τ => range J) with hO
  have hcardO : (O.card : ℝ) = (J : ℝ) ^ Fintype.card τ := by
    rw [hO, Fintype.card_piFinset, prod_const, card_univ, card_range]
    push_cast
    ring
  have hJp : (0 : ℝ) < (J : ℝ) ^ Fintype.card τ := by positivity
  set B0 := Icc (-((X : ℤ) * m)) ((X : ℤ) * m) with hB0
  set D : (τ → ℝ) → ℤ → ℝ := fun w η0 => |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) w +
    H (((η0 : ℝ) + c0 / 2) / m - 1 / m) w - 2 * H (((η0 : ℝ) + c0 / 2) / m) w| with hD
  have hpt : ∀ o ∈ O, ∀ η0, D w η0 ≤ D (fun j => w j + (o j : ℝ) / (T * J * m)) η0 +
      4 * L * Fintype.card τ / (T * m) := by
    intro o ho η0
    have h0 := mc_trans hL (((η0 : ℝ) + c0 / 2) / m) (1 / m) w (fun j => w j + (o j : ℝ) / (T * J * m))
    have hs : ∑ j, |w j - (w j + (o j : ℝ) / (T * J * m))| ≤ Fintype.card τ / ((T : ℝ) * m) := by
      calc ∑ j, |w j - (w j + (o j : ℝ) / (T * J * m))| ≤ ∑ _j : τ, 1 / ((T : ℝ) * m) := by
            refine sum_le_sum fun j _ => ?_
            have hoj := mem_range.mp ((Fintype.mem_piFinset.mp ho) j)
            have hoj' : (o j : ℝ) + 1 ≤ J := by exact_mod_cast hoj
            rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_right hoj' (by positivity : (0 : ℝ) ≤ T * m)
            nlinarith
        _ = Fintype.card τ / ((T : ℝ) * m) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
    calc D w η0 ≤ D (fun j => w j + (o j : ℝ) / (T * J * m)) η0 +
          4 * L * ∑ j, |w j - (w j + (o j : ℝ) / (T * J * m))| := h0
      _ ≤ D (fun j => w j + (o j : ℝ) / (T * J * m)) η0 + 4 * L * (Fintype.card τ / ((T : ℝ) * m)) := by
          gcongr
      _ = _ := by ring
  have h1 : ∑ η0 ∈ B0, D w η0 = (∑ _o ∈ O, ∑ η0 ∈ B0, D w η0) / (J : ℝ) ^ Fintype.card τ := by
    rw [sum_const, nsmul_eq_mul, hcardO]
    field_simp
  show ∑ η0 ∈ B0, D w η0 ≤ (∑ o ∈ O, ∑ η0 ∈ B0, D (fun j => w j + (o j : ℝ) / (T * J * m)) η0) /
      (J : ℝ) ^ Fintype.card τ + B0.card * (4 * L * Fintype.card τ / (T * m))
  rw [h1]
  have h2 : ∑ _o ∈ O, ∑ η0 ∈ B0, D w η0 ≤ ∑ o ∈ O, (∑ η0 ∈ B0, D (fun j => w j + (o j : ℝ) / (T * J * m)) η0 +
      B0.card * (4 * L * Fintype.card τ / (T * m))) := by
    refine sum_le_sum fun o ho => ?_
    calc ∑ η0 ∈ B0, D w η0 ≤ ∑ η0 ∈ B0, (D (fun j => w j + (o j : ℝ) / (T * J * m)) η0 +
          4 * L * Fintype.card τ / (T * m)) := sum_le_sum fun η0 _ => hpt o ho η0
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  calc (∑ _o ∈ O, ∑ η0 ∈ B0, D w η0) / (J : ℝ) ^ Fintype.card τ
      ≤ (∑ o ∈ O, (∑ η0 ∈ B0, D (fun j => w j + (o j : ℝ) / (T * J * m)) η0 +
          B0.card * (4 * L * Fintype.card τ / (T * m)))) / (J : ℝ) ^ Fintype.card τ :=
        div_le_div_of_nonneg_right h2 hJp.le
    _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcardO, add_div]
        congr 1
        field_simp
        ring

/-- Las líneas desplazadas son líneas distintas de la red transversal fina. -/
theorem mc_inyecta (X X' : ℕ) (hX : X + 2 ≤ X') (cp : τ → ℤ) (hcp : ∀ j, |cp j| ≤ 2) (m T J : ℕ) (hm : 0 < m)
    (hT : 0 < T) (hJ : 0 < J) (h : (τ → ℝ) → ℝ) (hh : ∀ w, 0 ≤ h w) :
    ∑ η ∈ Fintype.piFinset (fun _ : τ => Icc (-((X : ℤ) * m)) ((X : ℤ) * m)),
      ∑ o ∈ Fintype.piFinset (fun _ : τ => range J),
        h (fun j => ((η j : ℝ) + cp j / 2) / m + (o j : ℝ) / (T * J * m)) ≤
    ∑ κ ∈ Fintype.piFinset (fun _ : τ => Ico (-((X' : ℤ) * (2 * T * J * m : ℕ))) ((X' : ℤ) * (2 * T * J *
        m : ℕ))),
      h (fun j => (κ j : ℝ) / (2 * T * J * m : ℕ)) := by
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hJ' : (0 : ℤ) < J := by exact_mod_cast hJ
  have hX' : ((X : ℤ) + 2) ≤ X' := by exact_mod_cast hX
  set g : (τ → ℤ) × (τ → ℕ) → (τ → ℤ) := fun q j =>
    2 * T * J * q.1 j + T * J * cp j + 2 * (q.2 j : ℤ) with hg
  set B := Fintype.piFinset (fun _ : τ => Icc (-((X : ℤ) * m)) ((X : ℤ) * m)) with hB
  set O := Fintype.piFinset (fun _ : τ => range J) with hO
  have hval : ∀ q ∈ B ×ˢ O, (fun j => ((g q j : ℤ) : ℝ) / (2 * T * J * m : ℕ)) =
      (fun j => ((q.1 j : ℝ) + cp j / 2) / m + (q.2 j : ℝ) / (T * J * m)) := by
    intro q _
    funext j
    simp only [hg]
    push_cast
    field_simp
    ring
  have hinj : ∀ q ∈ B ×ˢ O, ∀ q' ∈ B ×ˢ O, g q = g q' → q = q' := by
    intro q hq q' hq' he
    rw [mem_product] at hq hq'
    have hj : ∀ j, q.1 j = q'.1 j ∧ q.2 j = q'.2 j := by
      intro j
      have e := congrFun he j
      simp only [hg] at e
      have o1 := mem_range.mp ((Fintype.mem_piFinset.mp hq.2) j)
      have o2 := mem_range.mp ((Fintype.mem_piFinset.mp hq'.2) j)
      have o1' : (q.2 j : ℤ) < J := by exact_mod_cast o1
      have o2' : (q'.2 j : ℤ) < J := by exact_mod_cast o2
      have e2 : (2 * T * J : ℤ) * (q.1 j - q'.1 j) = 2 * ((q'.2 j : ℤ) - q.2 j) := by linarith
      have hTJ : (J : ℤ) ≤ T * J := le_mul_of_one_le_left hJ'.le (by omega)
      have hq1 : q.1 j = q'.1 j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (2 * T * J : ℤ) * (q.1 j - q'.1 j) ≤ (2 * T * J) * (-1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        · have : (2 * T * J : ℤ) * 1 ≤ (2 * T * J) * (q.1 j - q'.1 j) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      refine ⟨hq1, ?_⟩
      rw [hq1, sub_self, mul_zero] at e2
      omega
    exact Prod.ext (funext fun j => (hj j).1) (funext fun j => (hj j).2)
  have himg : (B ×ˢ O).image g ⊆
      Fintype.piFinset (fun _ : τ => Ico (-((X' : ℤ) * (2 * T * J * m : ℕ))) ((X' : ℤ) * (2 * T * J * m :
          ℕ))) := by
    intro κ hκ
    rw [mem_image] at hκ
    obtain ⟨q, hq, rfl⟩ := hκ
    rw [mem_product] at hq
    rw [Fintype.mem_piFinset]
    intro j
    have b1 := mem_Icc.mp ((Fintype.mem_piFinset.mp hq.1) j)
    have o1 := mem_range.mp ((Fintype.mem_piFinset.mp hq.2) j)
    have o1' : (q.2 j : ℤ) < J := by exact_mod_cast o1
    have o0 : (0 : ℤ) ≤ q.2 j := by positivity
    have hc := abs_le.mp (hcp j)
    have hTJ : (J : ℤ) ≤ T * J := le_mul_of_one_le_left hJ'.le (by omega)
    have hTJm : (T : ℤ) * J ≤ T * J * m := le_mul_of_one_le_right (by positivity) (by omega)
    have e1 : (2 * T * J : ℤ) * q.1 j ≤ 2 * T * J * ((X : ℤ) * m) := by
      apply mul_le_mul_of_nonneg_left b1.2 (by positivity)
    have e2 : (2 * T * J : ℤ) * (-((X : ℤ) * m)) ≤ 2 * T * J * q.1 j := by
      apply mul_le_mul_of_nonneg_left b1.1 (by positivity)
    have e3 : (T * J : ℤ) * cp j ≤ T * J * 2 := mul_le_mul_of_nonneg_left hc.2 (by positivity)
    have e4 : (T * J : ℤ) * (-2) ≤ T * J * cp j := mul_le_mul_of_nonneg_left hc.1 (by positivity)
    have e5 : (2 * T * J * m : ℤ) * ((X : ℤ) + 2) ≤ 2 * T * J * m * X' :=
      mul_le_mul_of_nonneg_left hX' (by positivity)
    rw [mem_Ico]
    simp only [hg]
    push_cast
    constructor <;> linarith
  calc ∑ η ∈ B, ∑ o ∈ O, h (fun j => ((η j : ℝ) + cp j / 2) / m + (o j : ℝ) / (T * J * m))
      = ∑ q ∈ B ×ˢ O, h (fun j => ((g q j : ℤ) : ℝ) / (2 * T * J * m : ℕ)) := by
        rw [← sum_product']
        exact sum_congr rfl fun q hq => by rw [hval q hq]
    _ = ∑ κ ∈ (B ×ˢ O).image g, h (fun j => (κ j : ℝ) / (2 * T * J * m : ℕ)) :=
        (sum_image (f := fun κ : τ → ℤ => h (fun j => (κ j : ℝ) / (2 * T * J * m : ℕ))) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg fun κ _ _ => hh _


set_option maxHeartbeats 1000000 in
/-- El núcleo en una dirección: las segundas diferencias centradas, sumadas en la caja y normalizadas,
tienden a cero (diferenciabilidad en media de una función lipschitziana, sin integrales). -/
theorem mc_nucleo_linea (hL : mc_Lip H L)
    (X : ℕ) (c0 : ℤ) (hc0 : |c0| ≤ 2) (cp : τ → ℤ) (hcp : ∀ j, |cp j| ≤ 2) :
    Tendsto (fun m : ℕ => (∑ η ∈ Fintype.piFinset (fun _ : τ => Icc (-((X : ℤ) * m)) ((X : ℤ) * m)),
        ∑ η0 ∈ Icc (-((X : ℤ) * m)) ((X : ℤ) * m),
          |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) (fun j => ((η j : ℝ) + cp j / 2) / m) +
            H (((η0 : ℝ) + c0 / 2) / m - 1 / m) (fun j => ((η j : ℝ) + cp j / 2) / m) -
            2 * H (((η0 : ℝ) + c0 / 2) / m) (fun j => ((η j : ℝ) + cp j / 2) / m)|) /
        (m : ℝ) ^ Fintype.card τ) atTop (𝓝 0) := by
  classical
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (mc_sig_abs hL 1 one_pos 0 (fun _ => 0))
  set X' : ℕ := X + 2 with hX'def
  set p : ℕ := Fintype.card τ with hp
  set CA : ℝ := ((2 * X + 1 : ℕ) : ℝ) ^ p with hCA
  have hCA0 : 0 ≤ CA := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  -- el paso transversal
  obtain ⟨T, hT⟩ := exists_nat_gt (CA * (2 * X + 1) * (4 * L * p) / (ε / 4))
  have hT0 : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hTb : CA * (2 * X + 1) * (4 * L * p) / T ≤ ε / 4 := by
    rw [div_lt_iff₀ hε4] at hT
    rw [div_le_iff₀ hT0]
    linarith
  -- la tolerancia de energía
  set Q : ℝ := 9 * (2 * (X' : ℝ)) * CA * (2 * T) ^ p with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set εE : ℝ := (ε / 4) ^ 2 / (Q + 1) with hεE
  have hεE0 : 0 < εE := by positivity
  have hQε : Q * εE ≤ (ε / 4) ^ 2 := by
    rw [hεE, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ε / 4)]
  set CR : ℝ := (2 * (X' : ℝ)) ^ p * (8 * X' * L ^ 2 * p) with hCR
  have hCR0 : 0 ≤ CR := by positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * CR / εE)
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hRpos : 0 < R := by exact_mod_cast hR0
  have hRb : CR / R ≤ εE / 2 := by
    rw [div_lt_iff₀ hεE0] at hR
    rw [div_le_iff₀ hR0]
    linarith
  -- el supremo de las energías medias con líneas mucho más finas que las pendientes
  set S : Set ℝ := {x | ∃ M' N' : ℕ, 0 < M' ∧ R * M' ≤ N' ∧ x = mc_E H X' M' N'} with hS
  have hbdd : BddAbove S := by
    refine ⟨(2 * X') ^ p * (2 * X' * L ^ 2), ?_⟩
    rintro x ⟨M', N', hM', hN', rfl⟩
    have : 0 < N' := lt_of_lt_of_le (Nat.mul_pos hRpos hM') hN'
    exact mc_E_le X' hL M' N' hM' this
  have hne : S.Nonempty := ⟨mc_E H X' 1 R, 1, R, one_pos, by simp, rfl⟩
  obtain ⟨x0, ⟨K, N0, hK, hN0, rfl⟩, hx0⟩ :=
    exists_lt_of_lt_csSup hne (show sSup S - εE / 2 < sSup S by linarith)
  have hN0pos : 0 < N0 := lt_of_lt_of_le (Nat.mul_pos hRpos hK) hN0
  set J : ℕ := N0 * R * K with hJ
  have hJpos : 0 < J := by positivity
  -- el término de los nodos
  obtain ⟨m0, hm0⟩ := exists_nat_gt (CA * (6 * L * (2 * (X' : ℝ) * K + 1)) / (ε / 4))
  refine ⟨max m0 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 0 < m := hm1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm0' : (m0 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left _ _) hm
  set N : ℕ := 2 * T * J * m with hNdef
  set M : ℕ := K * (2 * m) with hMdef
  have hNpos : 0 < N := by positivity
  have hMpos : 0 < M := by positivity
  set ΔE : ℝ := mc_E H X' M N - mc_E H X' K N with hΔE
  have hΔE0 : 0 ≤ ΔE := by
    have := mc_E_mono (H := H) X' K (2 * m) N hK (by omega)
    rw [hΔE, hMdef]
    linarith
  have hΔEb : ΔE ≤ εE := by
    have h1 : mc_E H X' M N ≤ sSup S := by
      apply le_csSup hbdd
      refine ⟨M, N, hMpos, ?_, rfl⟩
      rw [hMdef, hNdef, hJ]
      have : R * (K * (2 * m)) ≤ 2 * T * (N0 * R * K) * m := by
        have h1' : 1 ≤ T * N0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc R * (K * (2 * m)) = 1 * (R * K * 2 * m) := by ring
          _ ≤ (T * N0) * (R * K * 2 * m) := Nat.mul_le_mul_right _ h1'
          _ = 2 * T * (N0 * R * K) * m := by ring
      exact this
    have hNe : N = N0 * (2 * T * R * K * m) := by rw [hNdef, hJ]; ring
    have h2 := mc_riemann (H := H) X' hL K hK N0 (2 * T * R * K * m) hN0pos (by positivity)
    rw [← hNe] at h2
    have h3 : (2 * (X' : ℝ)) ^ p * (8 * X' * K * L ^ 2 * p) / N0 ≤ CR / R := by
      rw [div_le_div_iff₀ (by exact_mod_cast hN0pos) hR0, hCR]
      have hN0r : (R : ℝ) * K ≤ N0 := by exact_mod_cast hN0
      have h0 : 0 ≤ (2 * (X' : ℝ)) ^ p * (8 * X' * L ^ 2 * p) := by positivity
      calc (2 * (X' : ℝ)) ^ p * (8 * X' * K * L ^ 2 * p) * R =
            (2 * (X' : ℝ)) ^ p * (8 * X' * L ^ 2 * p) * (R * K) := by ring
        _ ≤ (2 * (X' : ℝ)) ^ p * (8 * X' * L ^ 2 * p) * N0 := mul_le_mul_of_nonneg_left hN0r h0
    have h4 := (abs_le.mp h2).1
    rw [hΔE]
    linarith only [h1, h3, h4, hx0, hRb]
  -- la cadena de cotas
  set B := Fintype.piFinset (fun _ : τ => Icc (-((X : ℤ) * m)) ((X : ℤ) * m)) with hB
  set B0 := Icc (-((X : ℤ) * m)) ((X : ℤ) * m) with hB0
  set O := Fintype.piFinset (fun _ : τ => range J) with hO
  set F : (τ → ℝ) → ℝ := fun w => ∑ η0 ∈ B0,
      |H (((η0 : ℝ) + c0 / 2) / m + 1 / m) w + H (((η0 : ℝ) + c0 / 2) / m - 1 / m) w -
        2 * H (((η0 : ℝ) + c0 / 2) / m) w| with hF
  set wo : (τ → ℤ) → (τ → ℕ) → τ → ℝ := fun η o j => ((η j : ℝ) + cp j / 2) / m + (o j : ℝ) / (T * J * m)
    with hwo
  set De : (τ → ℝ) → ℝ := fun w => mc_en H X' M w - mc_en H X' K w with hDe
  have hDe0 : ∀ w, 0 ≤ De w := by
    intro w
    have := mc_en_mono (H := H) X' K (2 * m) hK (by omega) w
    simp only [hDe, hMdef]
    linarith
  have hcardB0n : B0.card = 2 * X * m + 1 := by
    rw [hB0, Int.card_Icc]
    have : ((X : ℤ) * m + 1 - -((X : ℤ) * m)) = ((2 * X * m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcardB : (B.card : ℝ) = ((2 * X * m + 1 : ℕ) : ℝ) ^ p := by
    rw [hB, Fintype.card_piFinset, prod_const, card_univ, hcardB0n]
    push_cast
    ring
  have hcardB0 : (B0.card : ℝ) = 2 * X * m + 1 := by
    rw [hcardB0n]
    push_cast
    ring
  have hcardO : (O.card : ℝ) = (J : ℝ) ^ p := by
    rw [hO, Fintype.card_piFinset, prod_const, card_univ, card_range]
    push_cast
    ring
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hBm : ((2 * X * m + 1 : ℕ) : ℝ) ^ p ≤ CA * (m : ℝ) ^ p := by
    rw [hCA, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hB0m : (2 * (X : ℝ) * m + 1) ≤ (2 * X + 1) * m := by linarith
  -- 1. promedio transversal
  have hstep1 : ∀ η ∈ B, F (fun j => ((η j : ℝ) + cp j / 2) / m) ≤
      (∑ o ∈ O, F (wo η o)) / (J : ℝ) ^ p + B0.card * (4 * L * p / (T * m)) := by
    intro η _
    exact mc_promedio hL X c0 m T J hmpos hTpos hJpos _
  -- 2. cada línea
  have hstep2 : ∀ η o, F (wo η o) ≤ 6 * L * (2 * (X' : ℝ) * K + 1) / m + Real.sqrt (9 * (2 * (X' : ℝ)) *
      De (wo η o)) := by
    intro η o
    have := mc_linea_sqrt hL X c0 hc0 K m hK hmpos (wo η o)
    simp only [hDe, hMdef, hX'def]
    push_cast at this ⊢
    exact this
  -- 3. la energía de las líneas desplazadas
  have hstep3 : ∑ η ∈ B, ∑ o ∈ O, De (wo η o) ≤ (N : ℝ) ^ p * ΔE := by
    have hX2 : X + 2 ≤ X' := le_rfl
    have := mc_inyecta X X' hX2 cp hcp m T J hmpos hTpos hJpos De hDe0
    refine this.trans (le_of_eq ?_)
    rw [hΔE]
    unfold mc_E
    rw [← hNdef, mul_sub, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
      ← sum_sub_distrib]
  -- 4. raíz
  have hstep4 : ∑ η ∈ B, ∑ o ∈ O, Real.sqrt (9 * (2 * (X' : ℝ)) * De (wo η o)) ≤
      Real.sqrt ((B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE))) := by
    rw [← sum_product']
    refine (mc_sum_sqrt (B ×ˢ O) (fun q => 9 * (2 * (X' : ℝ)) * De (wo q.1 q.2))
      (fun q _ => mul_nonneg (by positivity) (hDe0 _))).trans ?_
    apply Real.sqrt_le_sqrt
    rw [card_product, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_sum, sum_product' B O (fun η o => De (wo η o))]
    exact mul_le_mul_of_nonneg_left hstep3 (by positivity)
  -- 5. reunión
  have hval0 : 0 ≤ (∑ η ∈ B, F (fun j => ((η j : ℝ) + cp j / 2) / m)) / (m : ℝ) ^ p :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  show dist ((∑ η ∈ B, F (fun j => ((η j : ℝ) + cp j / 2) / m)) / (m : ℝ) ^ p) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval0]
  have hmp : (0 : ℝ) < (m : ℝ) ^ p := by positivity
  have hJp : (0 : ℝ) < (J : ℝ) ^ p := by positivity
  have hsum : ∑ η ∈ B, F (fun j => ((η j : ℝ) + cp j / 2) / m) ≤
      B.card * (6 * L * (2 * (X' : ℝ) * K + 1) / m) +
        Real.sqrt ((B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE))) / (J : ℝ) ^ p +
        B.card * (B0.card * (4 * L * p / (T * m))) := by
    calc ∑ η ∈ B, F (fun j => ((η j : ℝ) + cp j / 2) / m)
        ≤ ∑ η ∈ B, ((∑ o ∈ O, F (wo η o)) / (J : ℝ) ^ p + B0.card * (4 * L * p / (T * m))) :=
          sum_le_sum hstep1
      _ ≤ ∑ η ∈ B, ((∑ o ∈ O, (6 * L * (2 * (X' : ℝ) * K + 1) / m +
            Real.sqrt (9 * (2 * (X' : ℝ)) * De (wo η o)))) / (J : ℝ) ^ p + B0.card * (4 * L * p / (T *
                m))) := by
          gcongr with η _ o _
          exact hstep2 η o
      _ = B.card * (6 * L * (2 * (X' : ℝ) * K + 1) / m) +
            (∑ η ∈ B, ∑ o ∈ O, Real.sqrt (9 * (2 * (X' : ℝ)) * De (wo η o))) / (J : ℝ) ^ p +
            B.card * (B0.card * (4 * L * p / (T * m))) := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, Finset.sum_div, hcardO]
          rw [mul_div_cancel_left₀ _ hJp.ne']
      _ ≤ _ := by gcongr
  -- las tres piezas
  have t1 : B.card * (6 * L * (2 * (X' : ℝ) * K + 1) / m) / (m : ℝ) ^ p < ε / 4 := by
    rw [hcardB, div_lt_iff₀ hmp]
    have hm0'' : CA * (6 * L * (2 * (X' : ℝ) * K + 1)) / (ε / 4) < m := lt_of_lt_of_le hm0 hm0'
    rw [div_lt_iff₀ hε4] at hm0''
    have hA0 : 0 ≤ 6 * L * (2 * (X' : ℝ) * K + 1) := by positivity
    calc ((2 * X * m + 1 : ℕ) : ℝ) ^ p * (6 * L * (2 * (X' : ℝ) * K + 1) / m)
        ≤ CA * (m : ℝ) ^ p * (6 * L * (2 * (X' : ℝ) * K + 1) / m) :=
          mul_le_mul_of_nonneg_right hBm (by positivity)
      _ = CA * (6 * L * (2 * (X' : ℝ) * K + 1)) / m * (m : ℝ) ^ p := by ring
      _ < ε / 4 * (m : ℝ) ^ p := by
          apply mul_lt_mul_of_pos_right _ hmp
          rw [div_lt_iff₀ hmr]
          linarith
  have t2 : Real.sqrt ((B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE))) / (J : ℝ) ^ p /
      (m : ℝ) ^ p ≤ ε / 4 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have hNp : (N : ℝ) ^ p = (2 * T) ^ p * ((J : ℝ) ^ p * (m : ℝ) ^ p) := by
      rw [hNdef]; push_cast; rw [← mul_pow, ← mul_pow]; ring
    have key : (B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE)) ≤
        ((ε / 4) * ((J : ℝ) ^ p * (m : ℝ) ^ p)) ^ 2 := by
      rw [hcardB, hcardO, hNp]
      have hbm := hBm
      calc ((2 * X * m + 1 : ℕ) : ℝ) ^ p * (J : ℝ) ^ p *
            (9 * (2 * (X' : ℝ)) * ((2 * T) ^ p * ((J : ℝ) ^ p * (m : ℝ) ^ p) * ΔE))
          ≤ CA * (m : ℝ) ^ p * (J : ℝ) ^ p *
            (9 * (2 * (X' : ℝ)) * ((2 * T) ^ p * ((J : ℝ) ^ p * (m : ℝ) ^ p) * ΔE)) := by
            gcongr
        _ = (Q * ΔE) * ((J : ℝ) ^ p * (m : ℝ) ^ p) ^ 2 := by rw [hQ]; ring
        _ ≤ (Q * εE) * ((J : ℝ) ^ p * (m : ℝ) ^ p) ^ 2 := by gcongr
        _ ≤ (ε / 4) ^ 2 * ((J : ℝ) ^ p * (m : ℝ) ^ p) ^ 2 := by gcongr
        _ = _ := by ring
    calc Real.sqrt ((B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE)))
        ≤ Real.sqrt (((ε / 4) * ((J : ℝ) ^ p * (m : ℝ) ^ p)) ^ 2) := Real.sqrt_le_sqrt key
      _ = ε / 4 * ((J : ℝ) ^ p * (m : ℝ) ^ p) := Real.sqrt_sq (by positivity)
  have t3 : B.card * (B0.card * (4 * L * p / (T * m))) / (m : ℝ) ^ p ≤ ε / 4 := by
    rw [hcardB, hcardB0, div_le_iff₀ hmp]
    calc ((2 * X * m + 1 : ℕ) : ℝ) ^ p * ((2 * X * m + 1) * (4 * L * p / (T * m)))
        ≤ CA * (m : ℝ) ^ p * (((2 * X + 1) * m) * (4 * L * p / (T * m))) := by
          gcongr
      _ = CA * (2 * X + 1) * (4 * L * p) / T * (m : ℝ) ^ p := by field_simp; ring
      _ ≤ ε / 4 * (m : ℝ) ^ p := mul_le_mul_of_nonneg_right hTb hmp.le
  calc (∑ η ∈ B, F (fun j => ((η j : ℝ) + cp j / 2) / m)) / (m : ℝ) ^ p
      ≤ (B.card * (6 * L * (2 * (X' : ℝ) * K + 1) / m) +
          Real.sqrt ((B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE))) / (J : ℝ) ^ p +
          B.card * (B0.card * (4 * L * p / (T * m)))) / (m : ℝ) ^ p :=
        div_le_div_of_nonneg_right hsum hmp.le
    _ = B.card * (6 * L * (2 * (X' : ℝ) * K + 1) / m) / (m : ℝ) ^ p +
          Real.sqrt ((B.card * O.card : ℝ) * (9 * (2 * (X' : ℝ)) * ((N : ℝ) ^ p * ΔE))) / (J : ℝ) ^ p /
            (m : ℝ) ^ p +
          B.card * (B0.card * (4 * L * p / (T * m))) / (m : ℝ) ^ p := by rw [add_div, add_div]
    _ < ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

end Energia

/-! ## C'. El núcleo en las coordenadas de una base -/

/-- Separar una coordenada en una suma sobre una caja. -/
theorem mc_sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (t : Finset ℤ) (f : (ι → ℤ) → ℝ) :
    ∑ η ∈ Fintype.piFinset (fun _ : ι => t), f η =
      ∑ ηp ∈ Fintype.piFinset (fun _ : {j // j ≠ k} => t), ∑ η0 ∈ t,
        f (fun j => if h : j = k then η0 else ηp ⟨j, h⟩) := by
  rw [← sum_product']
  apply sum_nbij' (fun η : ι → ℤ => ((fun j : {j // j ≠ k} => η j.1), η k))
    (fun q : ({j // j ≠ k} → ℤ) × ℤ => fun j => if h : j = k then q.2 else q.1 ⟨j, h⟩)
  · intro η hη
    rw [Fintype.mem_piFinset] at hη
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨fun j => hη j.1, hη k⟩
  · intro q hq
    rw [mem_product, Fintype.mem_piFinset] at hq
    rw [Fintype.mem_piFinset]
    intro j
    by_cases h : j = k
    · simp only [h, dite_true]
      exact hq.2
    · simp only [h, dite_false]
      exact hq.1 ⟨j, h⟩
  · intro η _
    funext j
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  · intro q _
    refine Prod.ext ?_ ?_
    · funext j
      simp [j.2]
    · simp
  · intro η _
    congr 1
    funext j
    by_cases h : j = k
    · subst h
      simp
    · simp [h]

/-- Los puntos de la red en coordenadas de la base, con el desplazamiento 1/2 en la dirección de unos. -/
theorem mc_pt_coord {ι : Type*} [Fintype ι] {D : ℕ} (B : Fin D → ι → ℤ) (i0 : Fin D)
    (h0 : ∀ κ, B i0 κ = 1) (m : ℕ) (η : Fin D → ℤ) :
    (fun κ => ∑ i, (((η i : ℝ) + ((if i = i0 then 1 else 0 : ℤ) : ℝ) / 2) / m) * B i κ) = fc_pt B m η := by
  funext κ
  unfold fc_pt fc_B
  have e : ∑ i, (((if i = i0 then 1 else 0 : ℤ) : ℝ) / 2) * (B i κ : ℝ) = 1 / 2 := by
    have : ∀ i, (((if i = i0 then 1 else 0 : ℤ) : ℝ) / 2) * (B i κ : ℝ) =
        if i = i0 then (B i0 κ : ℝ) / 2 else 0 := by
      intro i
      by_cases h : i = i0
      · subst h; simp; ring
      · simp [h]
    rw [Fintype.sum_congr _ _ this, Finset.sum_ite_eq' univ i0, if_pos (mem_univ _), h0]
    simp
  have e2 : ∑ i, (((η i : ℝ) + ((if i = i0 then 1 else 0 : ℤ) : ℝ) / 2) / m) * B i κ =
      (∑ i, (η i : ℝ) * B i κ + ∑ i, (((if i = i0 then 1 else 0 : ℤ) : ℝ) / 2) * (B i κ : ℝ)) / m := by
    rw [← sum_add_distrib, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [e2, e]
  push_cast
  ring


/-- El núcleo en las coordenadas de una base que contiene el vector de unos: en cada dirección de la base,
las segundas diferencias centradas de una función lipschitziana, sumadas en la caja y normalizadas, tienden
a cero. -/
theorem mc_nucleo {ι : Type*} [Fintype ι] {D : ℕ} (B : Fin D → ι → ℤ) (i0 : Fin D) (h0 : ∀ κ, B i0 κ = 1)
    (G : (ι → ℝ) → ℝ) (LG : ℝ) (hLG0 : 0 ≤ LG) (hLG : ∀ x x', |G x - G x'| ≤ LG * ∑ κ, |x κ - x' κ|)
    (X : ℕ) (k : Fin D) :
    Tendsto (fun m : ℕ => (∑ η ∈ fc_caja D ((X * m : ℕ) : ℤ),
      |G (fc_pt B m (η + Pi.single k 1)) + G (fc_pt B m (η - Pi.single k 1)) - 2 * G (fc_pt B m η)|) /
        (m : ℝ) ^ (D - 1)) atTop (𝓝 0) := by
  classical
  set cc : Fin D → ℤ := fun i => if i = i0 then 1 else 0 with hcc
  set β : ℝ := ∑ i, ∑ κ, |(B i κ : ℝ)| with hβ
  have hβ0 : 0 ≤ β := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  set Jn : ℝ → ({j : Fin D // j ≠ k} → ℝ) → Fin D → ℝ := fun s w i => if h : i = k then s else w ⟨i, h⟩
    with hJn
  set H : ℝ → ({j : Fin D // j ≠ k} → ℝ) → ℝ := fun s w => G (fun κ => ∑ i, Jn s w i * B i κ) with hH
  have hsplit : ∀ (s s' : ℝ) (w w' : {j : Fin D // j ≠ k} → ℝ),
      ∑ i, |Jn s w i - Jn s' w' i| = |s - s'| + ∑ j, |w j - w' j| := by
    intro s s' w w'
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k]
    congr 1
    · simp [hJn]
    · refine Fintype.sum_congr _ _ fun j => ?_
      simp [hJn, j.2]
  have hLip : mc_Lip H (LG * β) := by
    intro s s' w w'
    refine (hLG _ _).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hLG0
    calc ∑ κ, |∑ i, Jn s w i * B i κ - ∑ i, Jn s' w' i * B i κ|
        ≤ ∑ κ, ∑ i, |Jn s w i - Jn s' w' i| * |(B i κ : ℝ)| := by
          refine sum_le_sum fun κ _ => ?_
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine sum_congr rfl fun i _ => ?_
          rw [← sub_mul, abs_mul]
      _ = ∑ i, |Jn s w i - Jn s' w' i| * ∑ κ, |(B i κ : ℝ)| := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => by rw [mul_sum]
      _ ≤ ∑ i, |Jn s w i - Jn s' w' i| * β := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact single_le_sum (f := fun i => ∑ κ, |(B i κ : ℝ)|)
            (fun i _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
      _ = β * (|s - s'| + ∑ j, |w j - w' j|) := by
          rw [← sum_mul, hsplit, mul_comm]
  have hc0 : |cc k| ≤ 2 := by
    simp only [hcc]
    split_ifs <;> norm_num
  have hcp : ∀ j : {j : Fin D // j ≠ k}, |cc j.1| ≤ 2 := by
    intro j
    simp only [hcc]
    split_ifs <;> norm_num
  have hcore := mc_nucleo_linea hLip X (cc k) hc0 (fun j => cc j.1) hcp
  have hcard : Fintype.card {j : Fin D // j ≠ k} = D - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  rw [hcard] at hcore
  refine hcore.congr fun m => ?_
  congr 1
  have hbox : fc_caja D ((X * m : ℕ) : ℤ) = Fintype.piFinset (fun _ : Fin D => Icc (-((X : ℤ) * m)) ((X :
      ℤ) * m)) := by
    unfold fc_caja
    push_cast
    rfl
  rw [hbox, mc_sum_split k]
  refine sum_congr rfl fun ηp _ => sum_congr rfl fun η0 _ => ?_
  set η : Fin D → ℤ := fun j => if h : j = k then η0 else ηp ⟨j, h⟩ with hη
  have hpt : ∀ e : ℤ, (fun κ => ∑ i, Jn (((η0 : ℝ) + cc k / 2) / m + e / m) (fun j => ((ηp j : ℝ) + cc j.1
      / 2) / m) i
      * B i κ) = fc_pt B m (η + e • Pi.single k 1) := by
    intro e
    rw [← mc_pt_coord B i0 h0 m]
    funext κ
    refine sum_congr rfl fun i _ => ?_
    congr 1
    by_cases h : i = k
    · subst h
      simp only [hJn, hη, hcc, dite_true, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]
      push_cast
      ring
    · simp only [hJn, hη, hcc, h, dite_false, Pi.add_apply, Pi.smul_apply, Pi.single_apply, if_false,
        smul_eq_mul, mul_zero, add_zero]
  have h1 := hpt 1
  have h2 := hpt (-1)
  have h3 := hpt 0
  simp only [one_smul, neg_smul, zero_smul, add_zero, Int.cast_one, Int.cast_neg, Int.cast_zero,
    zero_div, ← sub_eq_add_neg] at h1 h2 h3
  simp only [hH]
  rw [h1, h3, show ((η0 : ℝ) + cc k / 2) / m - 1 / m = ((η0 : ℝ) + cc k / 2) / m + (-1 : ℝ) / m by ring, h2]

/-! ## D. Sumas con signo en intervalos enteros -/

/-- Suma en [a, c) partida en b. -/
theorem mc_Ico_partir (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ t ∈ Ico a c, f t = ∑ t ∈ Ico a b, f t + ∑ t ∈ Ico b c, f t := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, sum_union (Ico_disjoint_Ico_consecutive a b c)]

/-- Suma acumulada con signo desde 0. -/
noncomputable def mc_P (f : ℤ → ℝ) (x : ℤ) : ℝ := ∑ t ∈ Ico 0 x, f t - ∑ t ∈ Ico x 0, f t

/-- Suma con signo de a a a'. -/
noncomputable def mc_ss (f : ℤ → ℝ) (a a' : ℤ) : ℝ := mc_P f a' - mc_P f a

theorem mc_sum_Ico_ss (f : ℤ → ℝ) {a a' : ℤ} (h : a ≤ a') : ∑ t ∈ Ico a a', f t = mc_ss f a a' := by
  unfold mc_ss mc_P
  rcases le_total 0 a with h0 | h0
  · rw [Ico_eq_empty_of_le h0, Ico_eq_empty_of_le (h0.trans h), mc_Ico_partir f h0 h]
    simp
  · rcases le_total 0 a' with h1 | h1
    · rw [Ico_eq_empty_of_le h1, Ico_eq_empty_of_le h0, mc_Ico_partir f h0 h1]
      simp only [sum_empty, sub_zero, zero_sub, sub_neg_eq_add]
      ring
    · rw [mc_Ico_partir f h h1]
      rw [Ico_eq_empty_of_le h0, Ico_eq_empty_of_le h1]
      simp

theorem mc_ss_add (f : ℤ → ℝ) (a b c : ℤ) : mc_ss f a b + mc_ss f b c = mc_ss f a c := by
  unfold mc_ss; ring

theorem mc_ss_self (f : ℤ → ℝ) (a : ℤ) : mc_ss f a a = 0 := by unfold mc_ss; ring

theorem mc_ss_swap (f : ℤ → ℝ) (a b : ℤ) : mc_ss f a b = -mc_ss f b a := by unfold mc_ss; ring

theorem mc_P_sub (f g : ℤ → ℝ) (x : ℤ) : mc_P (fun t => f t - g t) x = mc_P f x - mc_P g x := by
  unfold mc_P
  rw [sum_sub_distrib, sum_sub_distrib]
  ring

theorem mc_ss_sub (f g : ℤ → ℝ) (a b : ℤ) : mc_ss (fun t => f t - g t) a b = mc_ss f a b - mc_ss g a b := by
  unfold mc_ss
  rw [mc_P_sub, mc_P_sub]
  ring

/-- Traslación de los índices. -/
theorem mc_sum_Ico_tras (f : ℤ → ℝ) (a b c : ℤ) :
    ∑ t ∈ Ico a b, f (t + c) = ∑ t ∈ Ico (a + c) (b + c), f t := by
  apply sum_nbij' (fun t => t + c) (fun t => t - c)
  · intro t ht; rw [mem_Ico] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  · intro t ht; rw [mem_Ico] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  · intro t _; ring
  · intro t _; ring
  · intro t _; rfl

theorem mc_ss_tras (f : ℤ → ℝ) (a b c : ℤ) : mc_ss (fun t => f (t + c)) a b = mc_ss f (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [← mc_sum_Ico_ss _ h, ← mc_sum_Ico_ss _ (by linarith), mc_sum_Ico_tras]
  · rw [mc_ss_swap, ← mc_sum_Ico_ss _ h, mc_ss_swap f, ← mc_sum_Ico_ss _ (by linarith), mc_sum_Ico_tras]

theorem mc_ss_cota (f : ℤ → ℝ) (C : ℝ) (hf : ∀ t, |f t| ≤ C) (a b : ℤ) :
    |mc_ss f a b| ≤ |((b - a : ℤ) : ℝ)| * C := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf 0)
  have key : ∀ a b : ℤ, a ≤ b → |∑ t ∈ Ico a b, f t| ≤ |((b - a : ℤ) : ℝ)| * C := by
    intro a b h
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Ico a b, |f t| ≤ ∑ _t ∈ Ico a b, C := sum_le_sum fun t _ => hf t
      _ = |((b - a : ℤ) : ℝ)| * C := by
          rw [sum_const, Int.card_Ico, nsmul_eq_mul]
          congr 1
          have : (0 : ℤ) ≤ b - a := by linarith
          rw [abs_of_nonneg (by exact_mod_cast this)]
          exact_mod_cast Int.toNat_of_nonneg this
  rcases le_total a b with h | h
  · rw [← mc_sum_Ico_ss _ h]
    exact key a b h
  · rw [mc_ss_swap, abs_neg, ← mc_sum_Ico_ss _ h]
    refine (key b a h).trans (le_of_eq ?_)
    congr 1
    rw [← abs_neg]
    push_cast
    ring_nf

/-- Emparejamiento de dos extremos que se mueven en sentidos opuestos: si f₊(t) y f₋(t + a) están cerca,
las dos sumas con signo se compensan salvo el defecto δ = ℓ₊ + ℓ₋ − 2ℓ₀. -/
theorem mc_par (fp fm : ℤ → ℝ) (A C : ℝ) (hA : ∀ t, |fm t| ≤ A) (l0 lp lm : ℤ)
    (hC : ∀ t, |fp t - fm (t + (l0 - lp))| ≤ C) :
    |mc_ss fp lp l0 + mc_ss fm lm l0| ≤ |((l0 - lp : ℤ) : ℝ)| * C + |((lp + lm - 2 * l0 : ℤ) : ℝ)| * A := by
  set a := l0 - lp with ha
  set δ := lp + lm - 2 * l0 with hδ
  have hlp : lp = l0 - a := by rw [ha]; ring
  have hlm : lm = l0 + a + δ := by rw [ha, hδ]; ring
  have e1 : mc_ss fm lm l0 = mc_ss fm (l0 + a + δ) (l0 + a) + mc_ss fm (l0 + a) l0 := by
    rw [hlm, mc_ss_add]
  have e2 : mc_ss fp lp l0 + mc_ss fm (l0 + a) l0 =
      mc_ss (fun t => fp t - fm (t + a)) (l0 - a) l0 := by
    rw [mc_ss_sub, mc_ss_tras fm, hlp, mc_ss_swap fm (l0 + a) l0]
    ring_nf
  have b1 := mc_ss_cota (fun t => fp t - fm (t + a)) C hC (l0 - a) l0
  have b2 := mc_ss_cota fm A hA (l0 + a + δ) (l0 + a)
  calc |mc_ss fp lp l0 + mc_ss fm lm l0|
      = |mc_ss (fun t => fp t - fm (t + a)) (l0 - a) l0 + mc_ss fm (l0 + a + δ) (l0 + a)| := by
        rw [e1, ← e2]; ring_nf
    _ ≤ |mc_ss (fun t => fp t - fm (t + a)) (l0 - a) l0| + |mc_ss fm (l0 + a + δ) (l0 + a)| := abs_add _ _
    _ ≤ |((l0 - (l0 - a) : ℤ) : ℝ)| * C + |((l0 + a - (l0 + a + δ) : ℤ) : ℝ)| * A := add_le_add b1 b2
    _ = _ := by
        congr 2
        · congr 1; push_cast; ring
        · rw [← abs_neg]; congr 1; push_cast; ring


/-! ## E. Fibras en la dirección (1, …, 1) -/

section Fibras

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Menos el mínimo de las coordenadas: el primer índice de la fibra. -/
noncomputable def mc_Lo (Z : ι → ℤ) : ℤ := univ.sup' univ_nonempty (fun κ => -Z κ)

/-- El máximo de las coordenadas. -/
noncomputable def mc_Up (Z : ι → ℤ) : ℤ := univ.sup' univ_nonempty (fun κ => Z κ)

theorem mc_Lo_ge (Z : ι → ℤ) (κ : ι) : -Z κ ≤ mc_Lo Z := le_sup' (fun κ => -Z κ) (mem_univ κ)

theorem mc_Up_ge (Z : ι → ℤ) (κ : ι) : Z κ ≤ mc_Up Z := le_sup' (fun κ => Z κ) (mem_univ κ)

theorem mc_Lo_eq (Z : ι → ℤ) : ∃ κ, mc_Lo Z = -Z κ := by
  obtain ⟨κ, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) (fun κ => -Z κ)
  exact ⟨κ, h⟩

theorem mc_Up_eq (Z : ι → ℤ) : ∃ κ, mc_Up Z = Z κ := by
  obtain ⟨κ, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) (fun κ => Z κ)
  exact ⟨κ, h⟩

theorem mc_Lo_le (Z : ι → ℤ) (c : ℤ) (h : ∀ κ, -Z κ ≤ c) : mc_Lo Z ≤ c := sup'_le _ _ fun κ _ => h κ

theorem mc_Up_le (Z : ι → ℤ) (c : ℤ) (h : ∀ κ, Z κ ≤ c) : mc_Up Z ≤ c := sup'_le _ _ fun κ _ => h κ

/-- La fibra de Z a la escala m son los t con Z + t (1, …, 1) en el cubo [0, m − 1]. -/
theorem mc_fibra_mem (Z : ι → ℤ) (m t : ℤ) :
    t ∈ Ico (mc_Lo Z) (m - mc_Up Z) ↔ ∀ κ, 0 ≤ Z κ + t ∧ Z κ + t ≤ m - 1 := by
  rw [mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩ κ
    have := mc_Lo_ge Z κ
    have := mc_Up_ge Z κ
    constructor <;> linarith
  · intro h
    constructor
    · obtain ⟨κ, hκ⟩ := mc_Lo_eq Z
      have := (h κ).1
      linarith
    · obtain ⟨κ, hκ⟩ := mc_Up_eq Z
      have := (h κ).2
      linarith

theorem mc_Lo_conv (Z b : ι → ℤ) : 2 * mc_Lo Z ≤ mc_Lo (Z + b) + mc_Lo (Z - b) := by
  obtain ⟨κ, hκ⟩ := mc_Lo_eq Z
  have h1 := mc_Lo_ge (Z + b) κ
  have h2 := mc_Lo_ge (Z - b) κ
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [hκ]
  linarith

theorem mc_Up_conv (Z b : ι → ℤ) : 2 * mc_Up Z ≤ mc_Up (Z + b) + mc_Up (Z - b) := by
  obtain ⟨κ, hκ⟩ := mc_Up_eq Z
  have h1 := mc_Up_ge (Z + b) κ
  have h2 := mc_Up_ge (Z - b) κ
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [hκ]
  linarith

theorem mc_Lo_lip (Z b : ι → ℤ) (β : ℤ) (hb : ∀ κ, |b κ| ≤ β) : |mc_Lo (Z + b) - mc_Lo Z| ≤ β := by
  rw [abs_le]
  constructor
  · obtain ⟨κ, hκ⟩ := mc_Lo_eq Z
    have h1 := mc_Lo_ge (Z + b) κ
    have h2 := abs_le.mp (hb κ)
    simp only [Pi.add_apply] at h1
    linarith
  · obtain ⟨κ, hκ⟩ := mc_Lo_eq (Z + b)
    have h1 := mc_Lo_ge Z κ
    have h2 := abs_le.mp (hb κ)
    simp only [Pi.add_apply] at hκ
    linarith

theorem mc_Up_lip (Z b : ι → ℤ) (β : ℤ) (hb : ∀ κ, |b κ| ≤ β) : |mc_Up (Z + b) - mc_Up Z| ≤ β := by
  rw [abs_le]
  constructor
  · obtain ⟨κ, hκ⟩ := mc_Up_eq Z
    have h1 := mc_Up_ge (Z + b) κ
    have h2 := abs_le.mp (hb κ)
    simp only [Pi.add_apply] at h1
    linarith
  · obtain ⟨κ, hκ⟩ := mc_Up_eq (Z + b)
    have h1 := mc_Up_ge Z κ
    have h2 := abs_le.mp (hb κ)
    simp only [Pi.add_apply] at hκ
    linarith

theorem mc_Lo_tres (Z : ι → ℤ) : mc_Lo (fun κ => 3 * Z κ) = 3 * mc_Lo Z := by
  apply le_antisymm
  · apply mc_Lo_le
    intro κ
    have := mc_Lo_ge Z κ
    linarith
  · obtain ⟨κ, hκ⟩ := mc_Lo_eq Z
    have := mc_Lo_ge (fun κ => 3 * Z κ) κ
    rw [hκ]
    linarith

theorem mc_Up_tres (Z : ι → ℤ) : mc_Up (fun κ => 3 * Z κ) = 3 * mc_Up Z := by
  apply le_antisymm
  · apply mc_Up_le
    intro κ
    have := mc_Up_ge Z κ
    linarith
  · obtain ⟨κ, hκ⟩ := mc_Up_eq Z
    have := mc_Up_ge (fun κ => 3 * Z κ) κ
    rw [hκ]
    linarith

/-- El punto de índice t en la fibra de Z, a la escala m. -/
noncomputable def mc_pt (m : ℕ) (Z : ι → ℤ) (t : ℤ) : ι → ℝ := fun κ => (((Z κ + t : ℤ) : ℝ) + 1 / 2) / m

/-- Suma de G en la fibra de Z. -/
noncomputable def mc_Phi (G : (ι → ℝ) → ℝ) (m : ℕ) (Z : ι → ℤ) : ℝ :=
  ∑ t ∈ Ico (mc_Lo Z) (m - mc_Up Z), G (mc_pt m Z t)

/-- Las segundas diferencias en la dirección b, sumadas en la fibra de Z. -/
noncomputable def mc_main (G : (ι → ℝ) → ℝ) (m : ℕ) (Z b : ι → ℤ) : ℝ :=
  ∑ t ∈ Ico (mc_Lo Z) (m - mc_Up Z), (G (mc_pt m (Z + b) t) + G (mc_pt m (Z - b) t) - 2 * G (mc_pt m Z t))

/-- El defecto de los extremos de las fibras. -/
noncomputable def mc_Dt (G : (ι → ℝ) → ℝ) (m : ℕ) (Z b : ι → ℤ) : ℝ :=
  mc_Phi G m (Z + b) + mc_Phi G m (Z - b) - 2 * mc_Phi G m Z - mc_main G m Z b


omit [Fintype ι] in
theorem mc_beta_nonneg (b : ι → ℤ) (β : ℤ) (hb : ∀ κ, |b κ| ≤ β) : 0 ≤ β := by
  obtain ⟨κ⟩ := (inferInstance : Nonempty ι)
  exact le_trans (abs_nonneg _) (hb κ)

omit [Nonempty ι] in
theorem mc_cerca (G : (ι → ℝ) → ℝ) (LG : ℝ) (hLG0 : 0 ≤ LG)
    (hLG : ∀ x x', |G x - G x'| ≤ LG * ∑ κ, |x κ - x' κ|) (m : ℕ) (hm : 0 < m) (Z b : ι → ℤ) (β : ℤ)
    (a : ℤ) (ha : |a| ≤ β) (t : ℤ) :
    |G (mc_pt m (Z + b) t) - G (mc_pt m (Z - b) (t + a))| ≤ LG * (∑ κ, (2 * |(b κ : ℝ)| + β)) / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine (hLG _ _).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hLG0
  rw [Finset.sum_div]
  refine sum_le_sum fun κ _ => ?_
  have e : mc_pt m (Z + b) t κ - mc_pt m (Z - b) (t + a) κ = ((2 * b κ - a : ℤ) : ℝ) / m := by
    simp only [mc_pt, Pi.add_apply, Pi.sub_apply]
    push_cast
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hmr]
  apply div_le_div_of_nonneg_right _ hmr.le
  have h1 : |((2 * b κ - a : ℤ) : ℝ)| ≤ 2 * |(b κ : ℝ)| + |(a : ℝ)| := by
    push_cast
    calc |2 * (b κ : ℝ) - a| ≤ |2 * (b κ : ℝ)| + |(a : ℝ)| := abs_sub _ _
      _ = 2 * |(b κ : ℝ)| + |(a : ℝ)| := by rw [abs_mul, abs_two]
  have h2 : |(a : ℝ)| ≤ β := by exact_mod_cast ha
  linarith

/-- Fibras largas: el defecto de los extremos se compensa entre Z + b y Z − b, salvo la convexidad. -/
theorem mc_Dt_bueno (G : (ι → ℝ) → ℝ) (A LG : ℝ) (hA : ∀ x, |G x| ≤ A) (hLG0 : 0 ≤ LG)
    (hLG : ∀ x x', |G x - G x'| ≤ LG * ∑ κ, |x κ - x' κ|) (m : ℕ) (hm : 0 < m) (Z b : ι → ℤ) (β : ℤ)
    (hb : ∀ κ, |b κ| ≤ β) (hgood : mc_Lo Z + mc_Up Z + 2 * β ≤ m) :
    |mc_Dt G m Z b| ≤ 2 * (β * (LG * (∑ κ, (2 * |(b κ : ℝ)| + β)) / m)) +
      (((mc_Lo (Z + b) + mc_Lo (Z - b) - 2 * mc_Lo Z : ℤ) : ℝ) +
        ((mc_Up (Z + b) + mc_Up (Z - b) - 2 * mc_Up Z : ℤ) : ℝ)) * A := by
  have hβ0 := mc_beta_nonneg b β hb
  have hbn : ∀ κ, |(-b) κ| ≤ β := fun κ => by rw [Pi.neg_apply, abs_neg]; exact hb κ
  have hZm : Z - b = Z + (-b) := sub_eq_add_neg Z b
  set C := LG * (∑ κ, (2 * |(b κ : ℝ)| + β)) / m with hC
  set L0 := mc_Lo Z
  set Lp := mc_Lo (Z + b)
  set Lm := mc_Lo (Z - b)
  set U0 := mc_Up Z
  set Up := mc_Up (Z + b)
  set Um := mc_Up (Z - b)
  have hLp := abs_le.mp (mc_Lo_lip Z b β hb)
  have hLm := abs_le.mp (mc_Lo_lip Z (-b) β hbn)
  have hUp := abs_le.mp (mc_Up_lip Z b β hb)
  have hUm := abs_le.mp (mc_Up_lip Z (-b) β hbn)
  rw [← hZm] at hLm hUm
  have hδL : 0 ≤ Lp + Lm - 2 * L0 := by have := mc_Lo_conv Z b; linarith
  have hδU : 0 ≤ Up + Um - 2 * U0 := by have := mc_Up_conv Z b; linarith
  set fp : ℤ → ℝ := fun t => G (mc_pt m (Z + b) t) with hfp
  set fm : ℤ → ℝ := fun t => G (mc_pt m (Z - b) t) with hfm
  set f0 : ℤ → ℝ := fun t => G (mc_pt m Z t) with hf0
  have h0 : L0 ≤ (m : ℤ) - U0 := by linarith
  have hp : Lp ≤ (m : ℤ) - Up := by linarith
  have hm' : Lm ≤ (m : ℤ) - Um := by linarith
  have eD : mc_Dt G m Z b = (mc_ss fp Lp L0 + mc_ss fm Lm L0) + (mc_ss fp ((m : ℤ) - U0) ((m : ℤ) - Up) +
      mc_ss fm ((m : ℤ) - U0) ((m : ℤ) - Um)) := by
    unfold mc_Dt mc_Phi mc_main
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [mc_sum_Ico_ss fp hp, mc_sum_Ico_ss fm hm', mc_sum_Ico_ss f0 h0, mc_sum_Ico_ss fp h0,
      mc_sum_Ico_ss fm h0]
    rw [← mc_ss_add fp Lp L0 ((m : ℤ) - Up), ← mc_ss_add fp L0 ((m : ℤ) - U0) ((m : ℤ) - Up),
      ← mc_ss_add fm Lm L0 ((m : ℤ) - Um), ← mc_ss_add fm L0 ((m : ℤ) - U0) ((m : ℤ) - Um)]
    ring
  have hfmA : ∀ t, |fm t| ≤ A := fun t => hA _
  have hlow := mc_par fp fm A C hfmA L0 Lp Lm (fun t => mc_cerca G LG hLG0 hLG m hm Z b β _
    (abs_le.mpr ⟨by linarith, by linarith⟩) t)
  have hup := mc_par fp fm A C hfmA ((m : ℤ) - U0) ((m : ℤ) - Up) ((m : ℤ) - Um)
    (fun t => mc_cerca G LG hLG0 hLG m hm Z b β _ (abs_le.mpr ⟨by linarith, by linarith⟩) t)
  have e2 : mc_ss fp ((m : ℤ) - U0) ((m : ℤ) - Up) + mc_ss fm ((m : ℤ) - U0) ((m : ℤ) - Um) =
      -(mc_ss fp ((m : ℤ) - Up) ((m : ℤ) - U0) + mc_ss fm ((m : ℤ) - Um) ((m : ℤ) - U0)) := by
    rw [mc_ss_swap fp, mc_ss_swap fm]
    ring
  have hC0 : 0 ≤ C := by positivity
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have b1 : |((L0 - Lp : ℤ) : ℝ)| ≤ β := by
    rw [← Int.cast_abs]; exact_mod_cast (abs_le.mpr ⟨by linarith, by linarith⟩)
  have b2 : |(((m : ℤ) - U0 - ((m : ℤ) - Up) : ℤ) : ℝ)| ≤ β := by
    rw [← Int.cast_abs]; exact_mod_cast (abs_le.mpr ⟨by linarith, by linarith⟩)
  have b3 : |((Lp + Lm - 2 * L0 : ℤ) : ℝ)| = ((Lp + Lm - 2 * L0 : ℤ) : ℝ) := by
    rw [← Int.cast_abs, abs_of_nonneg hδL]
  have b4 : |(((m : ℤ) - Up + ((m : ℤ) - Um) - 2 * ((m : ℤ) - U0) : ℤ) : ℝ)| = ((Up + Um - 2 * U0 : ℤ) :
      ℝ) := by
    rw [← Int.cast_abs]
    have : ((m : ℤ) - Up + ((m : ℤ) - Um) - 2 * ((m : ℤ) - U0)) = -(Up + Um - 2 * U0) := by ring
    rw [this, abs_neg, abs_of_nonneg hδU]
  rw [eD, e2]
  calc |mc_ss fp Lp L0 + mc_ss fm Lm L0 + -(mc_ss fp ((m : ℤ) - Up) ((m : ℤ) - U0) +
        mc_ss fm ((m : ℤ) - Um) ((m : ℤ) - U0))|
      ≤ |mc_ss fp Lp L0 + mc_ss fm Lm L0| + |mc_ss fp ((m : ℤ) - Up) ((m : ℤ) - U0) +
        mc_ss fm ((m : ℤ) - Um) ((m : ℤ) - U0)| := by
        refine (abs_add _ _).trans (le_of_eq ?_)
        rw [abs_neg]
    _ ≤ (β * C + ((Lp + Lm - 2 * L0 : ℤ) : ℝ) * A) + (β * C + ((Up + Um - 2 * U0 : ℤ) : ℝ) * A) := by
        gcongr
        · refine hlow.trans ?_
          rw [b3]
          gcongr
        · refine hup.trans ?_
          rw [b4]
          gcongr
    _ = _ := by ring

/-- Fibras muy cortas o vacías: cota grosera. -/
theorem mc_Dt_malo (G : (ι → ℝ) → ℝ) (A : ℝ) (hA : ∀ x, |G x| ≤ A) (m : ℕ) (Z b : ι → ℤ) (β : ℤ)
    (hb : ∀ κ, |b κ| ≤ β) (h : (m : ℤ) < mc_Lo Z + mc_Up Z + 2 * β) :
    |mc_Dt G m Z b| ≤ 32 * β * A := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have hβ0 := mc_beta_nonneg b β hb
  have hbn : ∀ κ, |(-b) κ| ≤ β := fun κ => by rw [Pi.neg_apply, abs_neg]; exact hb κ
  have hZm : Z - b = Z + (-b) := sub_eq_add_neg Z b
  have hLp := abs_le.mp (mc_Lo_lip Z b β hb)
  have hLm := abs_le.mp (mc_Lo_lip Z (-b) β hbn)
  have hUp := abs_le.mp (mc_Up_lip Z b β hb)
  have hUm := abs_le.mp (mc_Up_lip Z (-b) β hbn)
  rw [← hZm] at hLm hUm
  have hcard : ∀ W : ι → ℤ, mc_Lo Z + mc_Up Z - 2 * β ≤ mc_Lo W + mc_Up W →
      ((Ico (mc_Lo W) ((m : ℤ) - mc_Up W)).card : ℝ) ≤ 4 * β := by
    intro W hW
    rw [Int.card_Ico]
    have : ((m : ℤ) - mc_Up W - mc_Lo W).toNat ≤ (4 * β).toNat := by omega
    have h4 : ((4 * β).toNat : ℝ) = 4 * β := by
      have : (0 : ℤ) ≤ 4 * β := by linarith
      exact_mod_cast Int.toNat_of_nonneg this
    calc (((m : ℤ) - mc_Up W - mc_Lo W).toNat : ℝ) ≤ ((4 * β).toNat : ℝ) := by exact_mod_cast this
      _ = 4 * β := h4
  have hPhi : ∀ W : ι → ℤ, mc_Lo Z + mc_Up Z - 2 * β ≤ mc_Lo W + mc_Up W → |mc_Phi G m W| ≤ 4 * β * A := by
    intro W hW
    unfold mc_Phi
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Ico (mc_Lo W) ((m : ℤ) - mc_Up W), |G (mc_pt m W t)|
        ≤ ∑ _t ∈ Ico (mc_Lo W) ((m : ℤ) - mc_Up W), A := sum_le_sum fun t _ => hA _
      _ = (Ico (mc_Lo W) ((m : ℤ) - mc_Up W)).card * A := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * β * A := mul_le_mul_of_nonneg_right (hcard W hW) hA0
  have hmain : |mc_main G m Z b| ≤ 16 * β * A := by
    unfold mc_main
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Ico (mc_Lo Z) ((m : ℤ) - mc_Up Z),
          |G (mc_pt m (Z + b) t) + G (mc_pt m (Z - b) t) - 2 * G (mc_pt m Z t)|
        ≤ ∑ _t ∈ Ico (mc_Lo Z) ((m : ℤ) - mc_Up Z), 4 * A := by
          refine sum_le_sum fun t _ => ?_
          have h1 := hA (mc_pt m (Z + b) t)
          have h2 := hA (mc_pt m (Z - b) t)
          have h3 := hA (mc_pt m Z t)
          calc |G (mc_pt m (Z + b) t) + G (mc_pt m (Z - b) t) - 2 * G (mc_pt m Z t)|
              ≤ |G (mc_pt m (Z + b) t)| + |G (mc_pt m (Z - b) t)| + |2 * G (mc_pt m Z t)| :=
                (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
            _ ≤ 4 * A := by rw [abs_mul, abs_two]; linarith
      _ = (Ico (mc_Lo Z) ((m : ℤ) - mc_Up Z)).card * (4 * A) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * β * (4 * A) := mul_le_mul_of_nonneg_right (hcard Z (by linarith)) (by positivity)
      _ = 16 * β * A := by ring
  have h1 := hPhi (Z + b) (by linarith)
  have h2 := hPhi (Z - b) (by linarith)
  have h3 := hPhi Z (by linarith)
  unfold mc_Dt
  calc |mc_Phi G m (Z + b) + mc_Phi G m (Z - b) - 2 * mc_Phi G m Z - mc_main G m Z b|
      ≤ |mc_Phi G m (Z + b)| + |mc_Phi G m (Z - b)| + |2 * mc_Phi G m Z| + |mc_main G m Z b| := by
        refine (abs_sub _ _).trans (add_le_add_right ((abs_sub _ _).trans
          (add_le_add_right (abs_add _ _) _)) _)
    _ ≤ 4 * β * A + 4 * β * A + 2 * (4 * β * A) + 16 * β * A := by
        rw [abs_mul, abs_two]
        gcongr
    _ = 32 * β * A := by ring

/-- Fuera del soporte todas las fibras son vacías. -/
theorem mc_Dt_cero (G : (ι → ℝ) → ℝ) (m : ℕ) (Z b : ι → ℤ) (β : ℤ) (hb : ∀ κ, |b κ| ≤ β)
    (h : (m : ℤ) + 2 * β < mc_Lo Z + mc_Up Z) : mc_Dt G m Z b = 0 := by
  have hbn : ∀ κ, |(-b) κ| ≤ β := fun κ => by rw [Pi.neg_apply, abs_neg]; exact hb κ
  have hZm : Z - b = Z + (-b) := sub_eq_add_neg Z b
  have hLp := abs_le.mp (mc_Lo_lip Z b β hb)
  have hLm := abs_le.mp (mc_Lo_lip Z (-b) β hbn)
  have hUp := abs_le.mp (mc_Up_lip Z b β hb)
  have hUm := abs_le.mp (mc_Up_lip Z (-b) β hbn)
  rw [← hZm] at hLm hUm
  have hvac : ∀ W : ι → ℤ, (m : ℤ) ≤ mc_Lo W + mc_Up W → Ico (mc_Lo W) ((m : ℤ) - mc_Up W) = ∅ := by
    intro W hW
    exact Ico_eq_empty_of_le (by linarith)
  unfold mc_Dt mc_Phi mc_main
  rw [hvac (Z + b) (by linarith), hvac (Z - b) (by linarith), hvac Z (by linarith)]
  simp

end Fibras

/-! ## F. Cajas mixtas y reindexación ternaria -/

/-- Separar una coordenada en una suma sobre una caja de radios variables. -/
theorem mc_sum_split' {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (t : ι → Finset ℤ)
    (f : (ι → ℤ) → ℝ) :
    ∑ η ∈ Fintype.piFinset t, f η =
      ∑ ηp ∈ Fintype.piFinset (fun j : {j // j ≠ k} => t j), ∑ η0 ∈ t k,
        f (fun j => if h : j = k then η0 else ηp ⟨j, h⟩) := by
  rw [← sum_product']
  apply sum_nbij' (fun η : ι → ℤ => ((fun j : {j // j ≠ k} => η j.1), η k))
    (fun q : ({j // j ≠ k} → ℤ) × ℤ => fun j => if h : j = k then q.2 else q.1 ⟨j, h⟩)
  · intro η hη
    rw [Fintype.mem_piFinset] at hη
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨fun j => hη j.1, hη k⟩
  · intro q hq
    rw [mem_product, Fintype.mem_piFinset] at hq
    rw [Fintype.mem_piFinset]
    intro j
    by_cases h : j = k
    · subst h
      simp only [dite_true]
      exact hq.2
    · simp only [h, dite_false]
      exact hq.1 ⟨j, h⟩
  · intro η _
    funext j
    by_cases h : j = k
    · subst h
      simp
    · simp [h]
  · intro q _
    refine Prod.ext ?_ ?_
    · funext j
      simp [j.2]
    · simp
  · intro η _
    congr 1
    funext j
    by_cases h : j = k
    · subst h
      simp
    · simp [h]

/-- Dígitos ternarios centrados en una coordenada: y = 3 y' + τ con τ ∈ {−1, 0, 1}. -/
theorem mc_sum_tern {q : ℕ} (k : Fin q) (rad : Fin q → ℤ) (Bk : ℤ) (f : (Fin q → ℤ) → ℝ) :
    ∑ y ∈ Fintype.piFinset (fun j => Icc (-(Function.update rad k (3 * Bk + 1) j))
        (Function.update rad k (3 * Bk + 1) j)), f y =
      ∑ y ∈ Fintype.piFinset (fun j => Icc (-(Function.update rad k Bk j)) (Function.update rad k Bk j)),
        ∑ τ ∈ Icc (-1 : ℤ) 1, f (Function.update y k (3 * y k + τ)) := by
  rw [← sum_product']
  apply sum_nbij' (fun y : Fin q → ℤ => (Function.update y k ((y k + 1) / 3), (y k + 1) % 3 - 1))
    (fun p : (Fin q → ℤ) × ℤ => Function.update p.1 k (3 * p.1 k + p.2))
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    rw [mem_product, Fintype.mem_piFinset, mem_Icc]
    have h1 := Int.emod_nonneg (y k + 1) (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (y k + 1) (by norm_num : (0 : ℤ) < 3)
    refine ⟨fun j => ?_, by omega, by omega⟩
    by_cases hj : j = k
    · subst hj
      have hyk := mem_Icc.mp (hy j)
      simp only [Function.update_self] at hyk ⊢
      rw [mem_Icc]
      omega
    · have hyj := hy j
      simp only [Function.update_of_ne hj] at hyj ⊢
      exact hyj
  · intro p hp
    rw [mem_product, Fintype.mem_piFinset, mem_Icc] at hp
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j = k
    · subst hj
      have hpk := mem_Icc.mp (hp.1 j)
      simp only [Function.update_self] at hpk ⊢
      rw [mem_Icc]
      omega
    · have hpj := hp.1 j
      simp only [Function.update_of_ne hj] at hpj ⊢
      exact hpj
  · intro y _
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hj]
  · intro p hp
    rw [mem_product, mem_Icc] at hp
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    refine Prod.ext ?_ ?_
    · simp only
      have : (3 * p.1 k + p.2 + 1) / 3 = p.1 k := by omega
      rw [this, Function.update_eq_self]
    · simp only
      omega
  · intro y _
    simp only [Function.update_self, Function.update_idem]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hj]


/-! ## G. Las sumas intermedias: fibra fina y base con escalas mixtas -/

section Mixtas

variable {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ)

/-- Coeficiente de la coordenada j en la etapa i: 1 si ya está refinada, 3 si no. -/
def mc_cf (i : ℕ) (j : Fin q) : ℤ := if (j : ℕ) < i then 1 else 3

/-- El punto base de la etapa i, en unidades de la escala fina. -/
def mc_Yt (i : ℕ) (y : Fin q → ℤ) : ι → ℤ := fun κ => ∑ j, mc_cf i j * y j * b j κ

/-- Radios de la caja de la etapa i. -/
def mc_rad (B : ℤ) (i : ℕ) (j : Fin q) : ℤ := if (j : ℕ) < i then 3 * B + 1 else B

/-- La caja de la etapa i. -/
def mc_cajaM (B : ℤ) (i : ℕ) : Finset (Fin q → ℤ) :=
  Fintype.piFinset (fun j => Icc (-(mc_rad B i j)) (mc_rad B i j))

/-- La suma de la etapa i. -/
noncomputable def mc_S (G : (ι → ℝ) → ℝ) (m : ℕ) (B : ℤ) (i : ℕ) : ℝ :=
  ∑ y ∈ mc_cajaM B i, mc_Phi G m (mc_Yt b i y)

omit [Fintype ι] [Nonempty ι] in
theorem mc_Yt_update (k : Fin q) (y : Fin q → ℤ) (τ : ℤ) :
    mc_Yt b ((k : ℕ) + 1) (Function.update y k (3 * y k + τ)) = mc_Yt b k y + τ • b k := by
  funext κ
  simp only [mc_Yt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k,
    Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin q => mc_cf (↑k) j * y j * b j κ) k]
  have e1 : ∑ j : {j // j ≠ k}, mc_cf ((k : ℕ) + 1) j.1 * Function.update y k (3 * y k + τ) j.1 * b j.1 κ =
      ∑ j : {j // j ≠ k}, mc_cf (k : ℕ) j.1 * y j.1 * b j.1 κ := by
    refine Fintype.sum_congr _ _ fun j => ?_
    have hj : j.1 ≠ k := j.2
    have hj' : (j.1 : ℕ) ≠ (k : ℕ) := fun h => hj (Fin.ext h)
    rw [Function.update_of_ne hj]
    simp only [mc_cf]
    congr 2
    by_cases h : (j.1 : ℕ) < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [e1, Function.update_self]
  simp only [mc_cf, lt_irrefl, if_false, lt_add_one, if_true]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem mc_rad_succ (B : ℤ) (k : Fin q) :
    mc_rad B ((k : ℕ) + 1) = Function.update (mc_rad B k) k (3 * B + 1) := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [mc_rad]
  · rw [Function.update_of_ne hj]
    have hj' : (j : ℕ) ≠ (k : ℕ) := fun h => hj (Fin.ext h)
    simp only [mc_rad]
    by_cases h : (j : ℕ) < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

omit [Fintype ι] [Nonempty ι] in
theorem mc_rad_self (B : ℤ) (k : Fin q) : Function.update (mc_rad B k) k B = mc_rad B k := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp [mc_rad]
  · rw [Function.update_of_ne hj]

theorem mc_Icc_tres : (Icc (-1 : ℤ) 1) = {-1, 0, 1} := by decide

/-- Un paso de la base: S_{k+1} − 3 S_k es la suma de las segundas diferencias de las sumas de fibra. -/
theorem mc_S_paso (G : (ι → ℝ) → ℝ) (m : ℕ) (B : ℤ) (k : Fin q) :
    mc_S b G m B ((k : ℕ) + 1) - 3 * mc_S b G m B k =
      ∑ y ∈ mc_cajaM B k, (mc_main G m (mc_Yt b k y) (b k) + mc_Dt G m (mc_Yt b k y) (b k)) := by
  unfold mc_S mc_cajaM
  rw [mc_rad_succ, mc_sum_tern k (mc_rad B k) B, mc_rad_self, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [mc_Yt_update]
  rw [mc_Icc_tres, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  unfold mc_Dt
  simp only [neg_smul, one_smul, zero_smul, add_zero, ← sub_eq_add_neg]
  ring

/-- Telescópica de las etapas. -/
theorem mc_S_tele (G : (ι → ℝ) → ℝ) (m : ℕ) (B : ℤ) :
    |mc_S b G m B q - 3 ^ q * mc_S b G m B 0| ≤
      3 ^ q * ∑ i ∈ range q, |mc_S b G m B (i + 1) - 3 * mc_S b G m B i| := by
  have key : ∀ i : ℕ, |mc_S b G m B i - 3 ^ i * mc_S b G m B 0| ≤
      3 ^ i * ∑ l ∈ range i, |mc_S b G m B (l + 1) - 3 * mc_S b G m B l| := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      have e : mc_S b G m B (i + 1) - 3 ^ (i + 1) * mc_S b G m B 0 =
          (mc_S b G m B (i + 1) - 3 * mc_S b G m B i) + 3 * (mc_S b G m B i - 3 ^ i * mc_S b G m B 0) := by
        ring
      rw [e]
      have h3 : (1 : ℝ) ≤ 3 ^ (i + 1) := one_le_pow₀ (by norm_num)
      have hs : 0 ≤ ∑ l ∈ range i, |mc_S b G m B (l + 1) - 3 * mc_S b G m B l| :=
        sum_nonneg fun _ _ => abs_nonneg _
      calc |(mc_S b G m B (i + 1) - 3 * mc_S b G m B i) + 3 * (mc_S b G m B i - 3 ^ i * mc_S b G m B 0)|
          ≤ |mc_S b G m B (i + 1) - 3 * mc_S b G m B i| + 3 * |mc_S b G m B i - 3 ^ i * mc_S b G m B 0| := by
            refine (abs_add _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ |mc_S b G m B (i + 1) - 3 * mc_S b G m B i| +
            3 * (3 ^ i * ∑ l ∈ range i, |mc_S b G m B (l + 1) - 3 * mc_S b G m B l|) := by gcongr
        _ ≤ 3 ^ (i + 1) * (∑ l ∈ range i, |mc_S b G m B (l + 1) - 3 * mc_S b G m B l| +
            |mc_S b G m B (i + 1) - 3 * mc_S b G m B i|) := by
            rw [pow_succ]
            have h3' : (1 : ℝ) ≤ 3 ^ i * 3 := by rw [← pow_succ]; exact h3
            have := mul_le_mul_of_nonneg_right h3' (abs_nonneg (mc_S b G m B (i + 1) - 3 * mc_S b G m B i))
            nlinarith
  exact key q


/-- Una sucesión entera convexa de pasos acotados: la suma de sus segundas diferencias es a lo sumo 2β. -/
theorem mc_conv_tele (φ : ℤ → ℤ) (β : ℤ) (hlip : ∀ s, |φ (s + 1) - φ s| ≤ β) (a c : ℤ) (hac : a ≤ c) :
    ∑ s ∈ Ico a c, ((φ (s + 1) + φ (s - 1) - 2 * φ s : ℤ) : ℝ) ≤ 2 * β := by
  set g : ℤ → ℝ := fun s => ((φ s - φ (s - 1) : ℤ) : ℝ) with hg
  have e : ∀ s, ((φ (s + 1) + φ (s - 1) - 2 * φ s : ℤ) : ℝ) = g (s + 1) - g s := by
    intro s
    simp only [hg, add_sub_cancel_right]
    push_cast
    ring
  have hc : c = a + ((c - a).toNat : ℤ) := by omega
  rw [sum_congr rfl fun s _ => e s, hc, mc_tele g a]
  have h1 : g (a + ((c - a).toNat : ℤ)) ≤ β := by
    simp only [hg]
    have := (abs_le.mp (hlip (a + ((c - a).toNat : ℤ) - 1))).2
    rw [sub_add_cancel] at this
    exact_mod_cast this
  have h2 : -(β : ℝ) ≤ g a := by
    simp only [hg]
    have := (abs_le.mp (hlip (a - 1))).1
    rw [sub_add_cancel] at this
    exact_mod_cast this
  linarith

omit [Fintype ι] [Nonempty ι] in
theorem mc_Yt_join (k : Fin q) (yp : {j // j ≠ k} → ℤ) (s : ℤ) :
    mc_Yt b k (fun j => if h : j = k then s else yp ⟨j, h⟩) =
      mc_Yt b k (fun j => if h : j = k then 0 else yp ⟨j, h⟩) + (3 * s) • b k := by
  funext κ
  simp only [mc_Yt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ k,
    Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin q => mc_cf (↑k) j *
      (if h : j = k then 0 else yp ⟨j, h⟩) * b j κ) k]
  have e1 : ∑ j : {j // j ≠ k}, mc_cf (k : ℕ) j.1 * (if h : j.1 = k then s else yp ⟨j.1, h⟩) * b j.1 κ =
      ∑ j : {j // j ≠ k}, mc_cf (k : ℕ) j.1 * (if h : j.1 = k then 0 else yp ⟨j.1, h⟩) * b j.1 κ := by
    refine Fintype.sum_congr _ _ fun j => ?_
    simp [j.2]
  rw [e1]
  simp only [dite_true, mc_cf, lt_irrefl, if_false]
  ring


/-- En una línea: las segundas diferencias de una función convexa de paso acotado, muestreadas cada tres
pasos, suman a lo sumo 2β. -/
theorem mc_linea_conv {ι : Type*} (F : (ι → ℤ) → ℤ) (b0 : ι → ℤ) (β : ℤ)
    (hlip : ∀ Z, |F (Z + b0) - F Z| ≤ β) (hconv : ∀ Z, 2 * F Z ≤ F (Z + b0) + F (Z - b0))
    (Z0 : ι → ℤ) (B : ℤ) (hB : 0 ≤ B) :
    ∑ s ∈ Icc (-B) B, ((F (Z0 + (3 * s) • b0 + b0) + F (Z0 + (3 * s) • b0 - b0) -
      2 * F (Z0 + (3 * s) • b0) : ℤ) : ℝ) ≤ 2 * β := by
  set φ : ℤ → ℤ := fun s => F (Z0 + s • b0) with hφ
  have hp : ∀ s : ℤ, Z0 + s • b0 + b0 = Z0 + (s + 1) • b0 := by intro s; rw [add_smul, one_smul, add_assoc]
  have hmn : ∀ s : ℤ, Z0 + s • b0 - b0 = Z0 + (s - 1) • b0 := by intro s; rw [sub_smul, one_smul]; abel
  have hφlip : ∀ s, |φ (s + 1) - φ s| ≤ β := by
    intro s
    simp only [hφ, ← hp]
    exact hlip _
  have hδ : ∀ s, (0 : ℝ) ≤ ((φ (s + 1) + φ (s - 1) - 2 * φ s : ℤ) : ℝ) := by
    intro s
    have h := hconv (Z0 + s • b0)
    have : (0 : ℤ) ≤ φ (s + 1) + φ (s - 1) - 2 * φ s := by
      simp only [hφ, ← hp, ← hmn]
      linarith
    exact_mod_cast this
  have heq : ∀ s : ℤ, ((F (Z0 + (3 * s) • b0 + b0) + F (Z0 + (3 * s) • b0 - b0) -
      2 * F (Z0 + (3 * s) • b0) : ℤ) : ℝ) = ((φ (3 * s + 1) + φ (3 * s - 1) - 2 * φ (3 * s) : ℤ) : ℝ) := by
    intro s
    simp only [hφ, hp, hmn]
  rw [sum_congr rfl fun s _ => heq s]
  have hsub : (Icc (-B) B).image (fun s => 3 * s) ⊆ Ico (-(3 * B) - 1) (3 * B + 2) := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    rw [mem_Icc] at hs
    rw [mem_Ico]
    constructor <;> omega
  calc ∑ s ∈ Icc (-B) B, ((φ (3 * s + 1) + φ (3 * s - 1) - 2 * φ (3 * s) : ℤ) : ℝ)
      = ∑ x ∈ (Icc (-B) B).image (fun s => 3 * s), ((φ (x + 1) + φ (x - 1) - 2 * φ x : ℤ) : ℝ) := by
        rw [sum_image]
        intro x _ y _ hxy
        simp only at hxy
        omega
    _ ≤ ∑ x ∈ Ico (-(3 * B) - 1) (3 * B + 2), ((φ (x + 1) + φ (x - 1) - 2 * φ x : ℤ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hδ x
    _ ≤ 2 * β := mc_conv_tele φ β hφlip _ _ (by omega)

/-- El número de puntos de la caja de la etapa k sin la coordenada k. -/
theorem mc_card_perp (B : ℤ) (hB : 0 ≤ B) (k : Fin q) :
    ((Fintype.piFinset (fun j : {j // j ≠ k} => Icc (-(mc_rad B k j.1)) (mc_rad B k j.1))).card : ℝ) ≤
      (6 * B + 3) ^ (q - 1) := by
  rw [Fintype.card_piFinset]
  have hc : Fintype.card {j : Fin q // j ≠ k} = q - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  calc ((∏ j : {j // j ≠ k}, (Icc (-(mc_rad B k j.1)) (mc_rad B k j.1)).card : ℕ) : ℝ)
      ≤ ∏ _j : {j // j ≠ k}, ((6 * B + 3 : ℤ) : ℝ) := by
        push_cast
        apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        intro j _
        have hr : mc_rad B k j.1 ≤ 3 * B + 1 := by
          simp only [mc_rad]; split_ifs <;> omega
        have hr0 : 0 ≤ mc_rad B k j.1 := by
          simp only [mc_rad]; split_ifs <;> omega
        rw [Int.card_Icc]
        have h0 : 0 ≤ mc_rad B k j.1 + 1 - -mc_rad B k j.1 := by omega
        have e : ((mc_rad B k j.1 + 1 - -mc_rad B k j.1).toNat : ℝ) =
            ((mc_rad B k j.1 + 1 - -mc_rad B k j.1 : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [e]
        have : (mc_rad B k j.1 : ℝ) ≤ 3 * B + 1 := by exact_mod_cast hr
        push_cast
        linarith
    _ = (6 * B + 3 : ℝ) ^ (q - 1) := by
        rw [prod_const, card_univ, hc]
        push_cast
        ring

omit [Fintype ι] [Nonempty ι] in
/-- Suma de las segundas diferencias de una función convexa de paso acotado sobre la caja de la etapa k. -/
theorem mc_suma_conv (B : ℤ) (hB : 0 ≤ B) (k : Fin q) (F : (ι → ℤ) → ℤ) (β : ℤ)
    (hlip : ∀ Z, |F (Z + b k) - F Z| ≤ β) (hconv : ∀ Z, 2 * F Z ≤ F (Z + b k) + F (Z - b k)) :
    ∑ y ∈ mc_cajaM B k, ((F (mc_Yt b k y + b k) + F (mc_Yt b k y - b k) - 2 * F (mc_Yt b k y) : ℤ) : ℝ) ≤
      2 * β * (6 * B + 3) ^ (q - 1) := by
  classical
  have hβ0 : 0 ≤ β := le_trans (abs_nonneg _) (hlip 0)
  unfold mc_cajaM
  rw [mc_sum_split' k]
  have hradk : mc_rad B k k = B := by simp [mc_rad]
  rw [hradk]
  calc ∑ yp ∈ Fintype.piFinset (fun j : {j // j ≠ k} => Icc (-(mc_rad B k j.1)) (mc_rad B k j.1)),
        ∑ s ∈ Icc (-B) B, ((F (mc_Yt b k (fun j => if h : j = k then s else yp ⟨j, h⟩) + b k) +
          F (mc_Yt b k (fun j => if h : j = k then s else yp ⟨j, h⟩) - b k) -
          2 * F (mc_Yt b k (fun j => if h : j = k then s else yp ⟨j, h⟩)) : ℤ) : ℝ)
      ≤ ∑ _yp ∈ Fintype.piFinset (fun j : {j // j ≠ k} => Icc (-(mc_rad B k j.1)) (mc_rad B k j.1)),
          2 * (β : ℝ) := by
        refine sum_le_sum fun yp _ => ?_
        have := mc_linea_conv F (b k) β hlip hconv
          (mc_Yt b k (fun j => if h : j = k then 0 else yp ⟨j, h⟩)) B hB
        exact (sum_congr rfl fun s _ => by rw [mc_Yt_join b k yp s]).trans_le this
    _ ≤ 2 * β * (6 * B + 3) ^ (q - 1) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (mc_card_perp B hB k) (by positivity)


/-- Pocas bases tienen fibras de longitud cercana a cero: las franjas de una forma lineal no nula. -/
theorem mc_cuenta_malos (B : ℤ) (hB : 0 ≤ B) (k : Fin q) (m : ℕ) (β : ℤ) (hβ : 0 ≤ β) (hmβ : 2 * β < m) :
    (((mc_cajaM B k).filter (fun y => (m : ℤ) - 2 * β < mc_Lo (mc_Yt b k y) + mc_Up (mc_Yt b k y) ∧
        mc_Lo (mc_Yt b k y) + mc_Up (mc_Yt b k y) ≤ m + 2 * β)).card : ℝ) ≤
      (Fintype.card ι : ℝ) ^ 2 * (4 * β * (6 * B + 3) ^ (q - 1)) := by
  classical
  set R : ℕ := (3 * B + 1).toNat with hRdef
  have hR : (R : ℤ) = 3 * B + 1 := Int.toNat_of_nonneg (by omega)
  set w : ℕ := (4 * β).toNat with hwdef
  have hw : (w : ℤ) = 4 * β := Int.toNat_of_nonneg (by omega)
  set b' : Fin q → ι × ι → ℤ := fun j p => mc_cf k j * (b j p.1 - b j p.2) with hb'
  have hB' : ∀ y p, fc_B b' y p = mc_Yt b k y p.1 - mc_Yt b k y p.2 := by
    intro y p
    simp only [fc_B, mc_Yt, hb']
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  set bad := (mc_cajaM B k).filter (fun y => (m : ℤ) - 2 * β < mc_Lo (mc_Yt b k y) + mc_Up (mc_Yt b k y) ∧
    mc_Lo (mc_Yt b k y) + mc_Up (mc_Yt b k y) ≤ m + 2 * β) with hbad
  set piece : ι × ι → Finset (Fin q → ℤ) := fun p =>
    (fc_caja q (R : ℤ)).filter (fc_enFranja b' p ((m : ℤ) - 2 * β + 1) w) with hpiece
  have hsub : bad ⊆ univ.biUnion piece := by
    intro y hy
    rw [hbad, mem_filter] at hy
    obtain ⟨hyc, h1, h2⟩ := hy
    obtain ⟨κ1, hκ1⟩ := mc_Up_eq (mc_Yt b k y)
    obtain ⟨κ2, hκ2⟩ := mc_Lo_eq (mc_Yt b k y)
    rw [mem_biUnion]
    refine ⟨(κ1, κ2), mem_univ _, ?_⟩
    rw [hpiece, mem_filter]
    constructor
    · unfold fc_caja
      rw [Fintype.mem_piFinset]
      intro j
      have := mem_Icc.mp ((Fintype.mem_piFinset.mp hyc) j)
      have hr : mc_rad B k j ≤ 3 * B + 1 := by simp only [mc_rad]; split_ifs <;> omega
      rw [mem_Icc, hR]
      constructor <;> omega
    · unfold fc_enFranja
      rw [hB']
      simp only
      rw [hw]
      constructor <;> omega
  have hq : 1 ≤ q := by have := k.2; omega
  have hpow : ((2 * R + 1 : ℕ) : ℝ) ^ q = (2 * R + 1 : ℕ) * ((2 * R + 1 : ℕ) : ℝ) ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h2R : ((2 * R + 1 : ℕ) : ℝ) = 6 * B + 3 := by
    push_cast
    rw [show (R : ℝ) = ((R : ℤ) : ℝ) from rfl, hR]
    push_cast
    ring
  have hpb : ∀ p, ((piece p).card : ℝ) ≤ 4 * β * (6 * B + 3) ^ (q - 1) := by
    intro p
    by_cases hj : ∃ j0, b' j0 p ≠ 0
    · obtain ⟨j0, hj0⟩ := hj
      have h := fc_franja b' p j0 hj0 ((m : ℤ) - 2 * β + 1) w R
      have h' : ((piece p).card : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ≤ (w : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ q := by
        exact_mod_cast h
      rw [hpow] at h'
      have hpos : (0 : ℝ) < ((2 * R + 1 : ℕ) : ℝ) := by positivity
      have h'' : ((piece p).card : ℝ) ≤ (w : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ (q - 1) := by
        by_contra hc
        push_neg at hc
        have := mul_lt_mul_of_pos_right hc hpos
        nlinarith
      rw [h2R] at h''
      have hwr : (w : ℝ) = 4 * β := by exact_mod_cast hw
      rw [hwr] at h''
      exact h''
    · push_neg at hj
      have hempty : piece p = ∅ := by
        rw [hpiece, filter_eq_empty_iff]
        intro y _ hy
        unfold fc_enFranja at hy
        have h0 : fc_B b' y p = 0 := by simp [fc_B, hj]
        rw [h0] at hy
        omega
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  calc (bad.card : ℝ) ≤ ((univ.biUnion piece).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ p : ι × ι, ((piece p).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p : ι × ι, 4 * (β : ℝ) * (6 * (B : ℝ) + 3) ^ (q - 1) := sum_le_sum fun p _ => hpb p
    _ = (Fintype.card ι : ℝ) ^ 2 * (4 * β * (6 * B + 3) ^ (q - 1)) := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

/-- El defecto total de los extremos en la etapa k es O(n^{q−1}). -/
theorem mc_suma_Dt (G : (ι → ℝ) → ℝ) (A LG : ℝ) (hA : ∀ x, |G x| ≤ A) (hLG0 : 0 ≤ LG)
    (hLG : ∀ x x', |G x - G x'| ≤ LG * ∑ κ, |x κ - x' κ|) (m : ℕ) (hm : 0 < m) (B : ℤ) (hB : 0 ≤ B)
    (k : Fin q) (β : ℤ) (hb : ∀ κ, |b k κ| ≤ β) (hmβ : 2 * β < m) :
    ∑ y ∈ mc_cajaM B k, |mc_Dt G m (mc_Yt b k y) (b k)| ≤
      (6 * B + 3) ^ q * (2 * (β * (LG * (∑ κ, (2 * |(b k κ : ℝ)| + β)) / m))) +
      A * (2 * (2 * β * (6 * B + 3) ^ (q - 1))) +
      32 * β * A * ((Fintype.card ι : ℝ) ^ 2 * (4 * β * (6 * B + 3) ^ (q - 1))) := by
  classical
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have hβ0 := mc_beta_nonneg (b k) β hb
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set C := LG * (∑ κ, (2 * |(b k κ : ℝ)| + β)) / m with hC
  have hC0 : 0 ≤ C := by positivity
  set bad := (mc_cajaM B k).filter (fun y => (m : ℤ) - 2 * β < mc_Lo (mc_Yt b k y) + mc_Up (mc_Yt b k y) ∧
    mc_Lo (mc_Yt b k y) + mc_Up (mc_Yt b k y) ≤ m + 2 * β) with hbad
  set dL : (Fin q → ℤ) → ℝ := fun y => ((mc_Lo (mc_Yt b k y + b k) + mc_Lo (mc_Yt b k y - b k) -
    2 * mc_Lo (mc_Yt b k y) : ℤ) : ℝ) with hdL
  set dU : (Fin q → ℤ) → ℝ := fun y => ((mc_Up (mc_Yt b k y + b k) + mc_Up (mc_Yt b k y - b k) -
    2 * mc_Up (mc_Yt b k y) : ℤ) : ℝ) with hdU
  have hdL0 : ∀ y, 0 ≤ dL y := by
    intro y
    have := mc_Lo_conv (mc_Yt b k y) (b k)
    simp only [hdL]
    exact_mod_cast (by linarith : (0 : ℤ) ≤ _)
  have hdU0 : ∀ y, 0 ≤ dU y := by
    intro y
    have := mc_Up_conv (mc_Yt b k y) (b k)
    simp only [hdU]
    exact_mod_cast (by linarith : (0 : ℤ) ≤ _)
  have hpt : ∀ y ∈ mc_cajaM B k, |mc_Dt G m (mc_Yt b k y) (b k)| ≤
      2 * (β * C) + (dL y + dU y) * A + (if y ∈ bad then 32 * β * A else 0) := by
    intro y hy
    set Z := mc_Yt b k y
    by_cases h1 : mc_Lo Z + mc_Up Z + 2 * β ≤ m
    · have := mc_Dt_bueno G A LG hA hLG0 hLG m hm Z (b k) β hb h1
      have hi : (0 : ℝ) ≤ (if y ∈ bad then 32 * β * A else 0) := by split_ifs <;> positivity
      linarith
    · push_neg at h1
      by_cases h2 : mc_Lo Z + mc_Up Z ≤ m + 2 * β
      · have hyb : y ∈ bad := by
          rw [hbad, mem_filter]
          exact ⟨hy, by linarith, h2⟩
        rw [if_pos hyb]
        have := mc_Dt_malo G A hA m Z (b k) β hb h1
        have : 0 ≤ (dL y + dU y) * A := mul_nonneg (add_nonneg (hdL0 y) (hdU0 y)) hA0
        have : 0 ≤ 2 * (β * C) := by positivity
        linarith
      · push_neg at h2
        rw [mc_Dt_cero G m Z (b k) β hb (by linarith), abs_zero]
        have hi : (0 : ℝ) ≤ (if y ∈ bad then 32 * β * A else 0) := by split_ifs <;> positivity
        have : 0 ≤ (dL y + dU y) * A := mul_nonneg (add_nonneg (hdL0 y) (hdU0 y)) hA0
        have : 0 ≤ 2 * (β * C) := by positivity
        linarith
  have hcardbox : ((mc_cajaM (q := q) B k).card : ℝ) ≤ (6 * B + 3) ^ q := by
    unfold mc_cajaM
    rw [Fintype.card_piFinset]
    push_cast
    calc ∏ j : Fin q, ((Icc (-(mc_rad B k j)) (mc_rad B k j)).card : ℝ) ≤ ∏ _j : Fin q, (6 * B + 3 : ℝ) := by
          apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          intro j _
          have hr : mc_rad B k j ≤ 3 * B + 1 := by simp only [mc_rad]; split_ifs <;> omega
          have hr0 : 0 ≤ mc_rad B k j := by simp only [mc_rad]; split_ifs <;> omega
          rw [Int.card_Icc]
          have h0 : 0 ≤ mc_rad B k j + 1 - -mc_rad B k j := by omega
          have e : ((mc_rad B k j + 1 - -mc_rad B k j).toNat : ℝ) = ((mc_rad B k j + 1 - -mc_rad B k j :
              ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg h0
          rw [e]
          have : (mc_rad B k j : ℝ) ≤ 3 * B + 1 := by exact_mod_cast hr
          push_cast
          linarith
      _ = (6 * B + 3 : ℝ) ^ q := by rw [prod_const, card_univ, Fintype.card_fin]
  have hsL := mc_suma_conv b B hB k mc_Lo β (fun Z => mc_Lo_lip Z (b k) β hb) (fun Z => mc_Lo_conv Z (b k))
  have hsU := mc_suma_conv b B hB k mc_Up β (fun Z => mc_Up_lip Z (b k) β hb) (fun Z => mc_Up_conv Z (b k))
  have hbadc := mc_cuenta_malos b B hB k m β hβ0 hmβ
  calc ∑ y ∈ mc_cajaM B k, |mc_Dt G m (mc_Yt b k y) (b k)|
      ≤ ∑ y ∈ mc_cajaM B k, (2 * (β * C) + (dL y + dU y) * A + (if y ∈ bad then 32 * β * A else 0)) :=
        sum_le_sum hpt
    _ = (mc_cajaM B k).card * (2 * (β * C)) + A * (∑ y ∈ mc_cajaM B k, dL y + ∑ y ∈ mc_cajaM B k, dU y) +
          32 * β * A * bad.card := by
        have hbsub : bad ⊆ mc_cajaM (q := q) B k := filter_subset _ _
        rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
          ← sum_mul, sum_add_distrib, filter_mem_eq_inter, inter_eq_right.mpr hbsub]
        ring
    _ ≤ (6 * B + 3) ^ q * (2 * (β * C)) + A * (2 * β * (6 * B + 3) ^ (q - 1) + 2 * β * (6 * B + 3) ^ (q - 1)) +
          32 * β * A * ((Fintype.card ι : ℝ) ^ 2 * (4 * β * (6 * B + 3) ^ (q - 1))) := by
        gcongr
    _ = _ := by ring

end Mixtas


/-! ## H. La base con el vector de unos y las sumas de fibra -/

/-- La base completa: el vector de unos y una base del hiperplano. -/
def mc_base {ι : Type*} {q : ℕ} (b : Fin q → ι → ℤ) : Fin (q + 1) → ι → ℤ := Fin.cons (fun _ => 1) b

theorem mc_base_B {ι : Type*} {q : ℕ} (b : Fin q → ι → ℤ) (η : Fin (q + 1) → ℤ) (κ : ι) :
    fc_B (mc_base b) η κ = η 0 + fc_B b (Fin.tail η) κ := by
  unfold fc_B mc_base
  rw [Fin.sum_univ_succ]
  simp [Fin.tail]

/-- Separar la primera coordenada en una suma sobre una caja. -/
theorem mc_sum_cons {q : ℕ} (t : Finset ℤ) (f : (Fin (q + 1) → ℤ) → ℝ) :
    ∑ η ∈ Fintype.piFinset (fun _ : Fin (q + 1) => t), f η =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin q => t), ∑ t0 ∈ t, f (Fin.cons t0 y) := by
  rw [← sum_product']
  apply sum_nbij' (fun η : Fin (q + 1) → ℤ => (Fin.tail η, η 0))
    (fun p : (Fin q → ℤ) × ℤ => (Fin.cons p.2 p.1 : Fin (q + 1) → ℤ))
  · intro η hη
    rw [Fintype.mem_piFinset] at hη
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨fun j => hη j.succ, hη 0⟩
  · intro p hp
    rw [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hp.2
    · simpa using hp.1 j
  · intro η _
    exact Fin.cons_self_tail η
  · intro p _
    simp
  · intro η _
    simp

/-- El punto de la red en coordenadas de fibra. -/
theorem mc_pt_base {ι : Type*} [Fintype ι] {q : ℕ} (b : Fin q → ι → ℤ) (m : ℕ) (t : ℤ) (y : Fin q → ℤ) :
    fc_pt (mc_base b) m (Fin.cons t y) = mc_pt m (fun κ => fc_B b y κ) t := by
  funext κ
  unfold fc_pt mc_pt
  rw [mc_base_B]
  simp only [Fin.cons_zero, Fin.tail_cons]
  push_cast
  ring

/-- La suma de la red es la suma de las sumas de fibra. -/
theorem mc_W_fibras {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ) (G : (ι → ℝ) → ℝ)
    (M : ℕ) (hM : fc_CotaCaja (mc_base b) M) (m : ℕ) :
    fc_W (mc_base b) G M m = ∑ y ∈ fc_caja q ((M * m : ℕ) : ℤ), mc_Phi G m (fun κ => fc_B b y κ) := by
  classical
  unfold fc_W fc_Y
  rw [sum_filter]
  unfold fc_caja
  rw [mc_sum_cons]
  refine sum_congr rfl fun y hy => ?_
  unfold mc_Phi
  rw [← sum_filter]
  have hfil : (Icc (-((M * m : ℕ) : ℤ)) ((M * m : ℕ) : ℤ)).filter (fun t0 => fc_Cm (mc_base b) m (Fin.cons
      t0 y)) =
      Ico (mc_Lo (fun κ => fc_B b y κ)) ((m : ℤ) - mc_Up (fun κ => fc_B b y κ)) := by
    ext t0
    rw [mem_filter, mc_fibra_mem]
    have hCm : fc_Cm (mc_base b) m (Fin.cons t0 y) ↔ ∀ κ, 0 ≤ fc_B b y κ + t0 ∧ fc_B b y κ + t0 ≤ (m : ℤ)
        - 1 := by
      unfold fc_Cm
      apply forall_congr'
      intro κ
      rw [mc_base_B]
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [add_comm t0]
    rw [hCm]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have hc := hM m (Fin.cons t0 y) (by rw [hCm]; exact h) 0
      simp only [Fin.cons_zero] at hc
      rw [mem_Icc]
      exact abs_le.mp hc
  rw [hfil]
  exact sum_congr rfl fun t0 _ => by rw [mc_pt_base]


/-- Bloques de longitud r de un intervalo entero cualquiera. -/
theorem mc_sum_bloques_gen (a c : ℤ) (r : ℕ) (hr : 0 < r) (f : ℤ → ℝ) :
    ∑ i ∈ Ico (r * a) (r * c), f i = ∑ j ∈ Ico a c, ∑ s ∈ range r, f (r * j + s) := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  rw [← sum_product']
  apply sum_nbij' (fun i : ℤ => (i / r, (i % r).toNat)) (fun p : ℤ × ℕ => (r : ℤ) * p.1 + p.2)
  · intro i hi
    rw [mem_Ico] at hi
    rw [mem_product, mem_Ico, mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Int.le_ediv_iff_mul_le hr']
      linarith
    · rw [Int.ediv_lt_iff_lt_mul hr']
      linarith
    · have h1 := Int.emod_nonneg i hr'.ne'
      have h2 := Int.emod_lt_of_pos i hr'
      omega
  · intro p hp
    rw [mem_product, mem_Ico, mem_range] at hp
    rw [mem_Ico]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have h3' : (p.2 : ℤ) < r := by exact_mod_cast h3
    have h4 : (r : ℤ) * a ≤ r * p.1 := mul_le_mul_of_nonneg_left h1 hr'.le
    have h5 : (r : ℤ) * p.1 + r ≤ r * c := by
      have := mul_le_mul_of_nonneg_left (show p.1 + 1 ≤ c by omega) hr'.le
      linarith
    constructor
    · have : (0 : ℤ) ≤ p.2 := by positivity
      linarith
    · linarith
  · intro i _
    have h1 := Int.emod_nonneg i hr'.ne'
    simp only
    rw [Int.toNat_of_nonneg h1]
    exact Int.ediv_add_emod i r
  · intro p hp
    rw [mem_product, mem_Ico, mem_range] at hp
    have h3 : (p.2 : ℤ) < r := by exact_mod_cast hp.2
    have h := (Int.ediv_emod_unique (a := (r : ℤ) * p.1 + p.2) (b := r) (q := p.1) (r := p.2) hr').mpr
      ⟨by ring, by positivity, h3⟩
    rw [h.1, h.2, Int.toNat_natCast]
  · intro i _
    simp only
    congr 1
    have h1 := Int.emod_nonneg i hr'.ne'
    rw [Int.toNat_of_nonneg h1]
    exact (Int.ediv_add_emod i r).symm

/-- El paso de la fibra: de la escala n a la 3n sólo en la dirección de unos. -/
theorem mc_fibra_paso {ι : Type*} [Fintype ι] [Nonempty ι] (G : (ι → ℝ) → ℝ) (n : ℕ) (Y : ι → ℤ) :
    mc_Phi G (3 * n) (fun κ => 3 * Y κ) - 3 * mc_Phi G n Y =
      ∑ t ∈ Ico (mc_Lo Y) ((n : ℤ) - mc_Up Y), (G (mc_pt (3 * n) (fun κ => 3 * Y κ) (3 * t + 1 + 1)) +
        G (mc_pt (3 * n) (fun κ => 3 * Y κ) (3 * t + 1 - 1)) -
        2 * G (mc_pt (3 * n) (fun κ => 3 * Y κ) (3 * t + 1))) := by
  unfold mc_Phi
  rw [mc_Lo_tres, mc_Up_tres]
  have e : ((3 * n : ℕ) : ℤ) - 3 * mc_Up Y = ((3 : ℕ) : ℤ) * ((n : ℤ) - mc_Up Y) := by push_cast; ring
  rw [e, show (3 : ℤ) * mc_Lo Y = ((3 : ℕ) : ℤ) * mc_Lo Y by norm_num, mc_sum_bloques_gen _ _ 3 (by norm_num),
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hpt : mc_pt (3 * n) (fun κ => 3 * Y κ) (3 * t + 1) = mc_pt n Y t := by
    funext κ
    simp only [mc_pt]
    push_cast
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
      ring
  rw [← hpt, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  push_cast
  ring_nf

/-- Suma sobre un conjunto que se inyecta en otro, con términos no negativos. -/
theorem mc_inj_sum {α β : Type*} [DecidableEq β] (s : Finset α) (T : Finset β) (e : α → β)
    (he : Set.InjOn e s) (hs : ∀ a ∈ s, e a ∈ T) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ a ∈ s, g (e a) ≤ ∑ x ∈ T, g x := by
  rw [← sum_image he]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hs) fun _ _ _ => hg _

theorem mc_cons_add_cero {q : ℕ} (t0 : ℤ) (z : Fin q → ℤ) (c : ℤ) :
    (Fin.cons t0 z : Fin (q + 1) → ℤ) + c • Pi.single 0 1 = Fin.cons (t0 + c) z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Pi.single_apply, Fin.succ_ne_zero]

theorem mc_cons_add_succ {q : ℕ} (t0 : ℤ) (z : Fin q → ℤ) (k : Fin q) (c : ℤ) :
    (Fin.cons t0 z : Fin (q + 1) → ℤ) + c • Pi.single k.succ 1 = Fin.cons t0 (z + c • Pi.single k 1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm]
  · simp [Pi.single_apply, Fin.succ_inj]

theorem mc_fcB_add {ι : Type*} [Fintype ι] {q : ℕ} (b : Fin q → ι → ℤ) (z : Fin q → ℤ) (k : Fin q) (c : ℤ)
    (κ : ι) : fc_B b (z + c • Pi.single k 1) κ = fc_B b z κ + c * b k κ := by
  unfold fc_B
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp


/-- La suma de las segundas diferencias en la dirección k de la base, a la escala m. -/
noncomputable def mc_core {ι : Type*} [Fintype ι] {q : ℕ} (b : Fin q → ι → ℤ) (G : (ι → ℝ) → ℝ)
    (M m : ℕ) (k : Fin (q + 1)) : ℝ :=
  ∑ η ∈ fc_caja (q + 1) ((M * m : ℕ) : ℤ), |G (fc_pt (mc_base b) m (η + Pi.single k 1)) +
    G (fc_pt (mc_base b) m (η - Pi.single k 1)) - 2 * G (fc_pt (mc_base b) m η)|

theorem mc_sub_single {q : ℕ} (η : Fin (q + 1) → ℤ) (k : Fin (q + 1)) :
    η - Pi.single k 1 = η + (-1 : ℤ) • Pi.single k 1 := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem mc_add_single {q : ℕ} (η : Fin (q + 1) → ℤ) (k : Fin (q + 1)) :
    η + Pi.single k 1 = η + (1 : ℤ) • Pi.single k 1 := by
  rw [one_smul]

/-- El paso de la fibra está acotado por las segundas diferencias en la dirección de unos. -/
theorem mc_cota_fibra {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ)
    (G : (ι → ℝ) → ℝ) (M : ℕ) (hM : fc_CotaCaja (mc_base b) M) (n : ℕ) :
    |∑ y ∈ fc_caja q ((M * n : ℕ) : ℤ), (mc_Phi G (3 * n) (fun κ => 3 * fc_B b y κ) -
      3 * mc_Phi G n (fun κ => fc_B b y κ))| ≤ mc_core b G M (3 * n) 0 := by
  classical
  set fib : (Fin q → ℤ) → Finset ℤ := fun y =>
    Ico (mc_Lo (fun κ => fc_B b y κ)) ((n : ℤ) - mc_Up (fun κ => fc_B b y κ)) with hfib
  set e : (Σ _ : Fin q → ℤ, ℤ) → (Fin (q + 1) → ℤ) := fun p => Fin.cons (3 * p.2 + 1) (fun j => 3 * p.1 j)
    with he
  set g : (Fin (q + 1) → ℤ) → ℝ := fun η => |G (fc_pt (mc_base b) (3 * n) (η + Pi.single 0 1)) +
    G (fc_pt (mc_base b) (3 * n) (η - Pi.single 0 1)) - 2 * G (fc_pt (mc_base b) (3 * n) η)| with hg
  have h3 : ∀ y : Fin q → ℤ, (fun κ => 3 * fc_B b y κ) = (fun κ => fc_B b (fun j => 3 * y j) κ) := by
    intro y
    funext κ
    unfold fc_B
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hterm : ∀ y : Fin q → ℤ, ∀ t : ℤ,
      |G (mc_pt (3 * n) (fun κ => 3 * fc_B b y κ) (3 * t + 1 + 1)) +
        G (mc_pt (3 * n) (fun κ => 3 * fc_B b y κ) (3 * t + 1 - 1)) -
        2 * G (mc_pt (3 * n) (fun κ => 3 * fc_B b y κ) (3 * t + 1))| = g (e ⟨y, t⟩) := by
    intro y t
    simp only [hg, he]
    rw [mc_add_single, mc_sub_single, mc_cons_add_cero, mc_cons_add_cero, mc_pt_base, mc_pt_base, mc_pt_base,
      ← h3]
    simp only [← sub_eq_add_neg]
  calc |∑ y ∈ fc_caja q ((M * n : ℕ) : ℤ), (mc_Phi G (3 * n) (fun κ => 3 * fc_B b y κ) -
        3 * mc_Phi G n (fun κ => fc_B b y κ))|
      = |∑ y ∈ fc_caja q ((M * n : ℕ) : ℤ), ∑ t ∈ fib y,
          (G (mc_pt (3 * n) (fun κ => 3 * fc_B b y κ) (3 * t + 1 + 1)) +
          G (mc_pt (3 * n) (fun κ => 3 * fc_B b y κ) (3 * t + 1 - 1)) -
          2 * G (mc_pt (3 * n) (fun κ => 3 * fc_B b y κ) (3 * t + 1)))| := by
        congr 1
        exact sum_congr rfl fun y _ => mc_fibra_paso G n _
    _ ≤ ∑ y ∈ fc_caja q ((M * n : ℕ) : ℤ), ∑ t ∈ fib y, g (e ⟨y, t⟩) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun t _ => hterm y t
    _ = ∑ p ∈ (fc_caja q ((M * n : ℕ) : ℤ)).sigma fib, g (e p) :=
        (sum_sigma (fc_caja q ((M * n : ℕ) : ℤ)) fib (fun p => g (e p))).symm
    _ ≤ mc_core b G M (3 * n) 0 := by
        apply mc_inj_sum _ _ e
        · intro p _ p' _ hpp
          simp only [he] at hpp
          have h0 := congrFun hpp 0
          simp only [Fin.cons_zero] at h0
          have ht : p.2 = p'.2 := by omega
          have hy : p.1 = p'.1 := by
            funext j
            have := congrFun hpp j.succ
            simp only [Fin.cons_succ] at this
            omega
          exact Sigma.ext hy (heq_of_eq ht)
        · intro p hp
          rw [mem_sigma] at hp
          have hfm := (mc_fibra_mem _ _ _).mp hp.2
          have hCm : fc_Cm (mc_base b) (3 * n) (e p) := by
            intro κ
            rw [mc_base_B]
            simp only [he, Fin.cons_zero, Fin.tail_cons]
            have := hfm κ
            have hb3 : 3 * fc_B b p.1 κ = fc_B b (fun j => 3 * p.1 j) κ := congrFun (h3 p.1) κ
            rw [← hb3]
            push_cast
            constructor <;> omega
          unfold fc_caja
          rw [Fintype.mem_piFinset]
          intro i
          rw [mem_Icc, ← abs_le]
          exact hM _ _ hCm i
        · intro η
          exact abs_nonneg _

/-- Un paso de la base: las segundas diferencias de las fibras en la dirección b_k. -/
theorem mc_cota_base {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ)
    (G : (ι → ℝ) → ℝ) (M : ℕ) (hM : fc_CotaCaja (mc_base b) M) (m : ℕ) (B : ℤ) (k : Fin q) :
    |∑ y ∈ mc_cajaM B k, mc_main G m (mc_Yt b k y) (b k)| ≤ mc_core b G M m k.succ := by
  classical
  set fib : (Fin q → ℤ) → Finset ℤ := fun y =>
    Ico (mc_Lo (mc_Yt b k y)) ((m : ℤ) - mc_Up (mc_Yt b k y)) with hfib
  set e : (Σ _ : Fin q → ℤ, ℤ) → (Fin (q + 1) → ℤ) := fun p => Fin.cons p.2 (fun j => mc_cf k j * p.1 j)
    with he
  set g : (Fin (q + 1) → ℤ) → ℝ := fun η => |G (fc_pt (mc_base b) m (η + Pi.single k.succ 1)) +
    G (fc_pt (mc_base b) m (η - Pi.single k.succ 1)) - 2 * G (fc_pt (mc_base b) m η)| with hg
  have hY : ∀ y : Fin q → ℤ, mc_Yt b k y = (fun κ => fc_B b (fun j => mc_cf k j * y j) κ) := by
    intro y
    funext κ
    simp only [mc_Yt, fc_B]
  have hYc : ∀ (y : Fin q → ℤ) (c : ℤ), mc_Yt b k y + c • b k =
      (fun κ => fc_B b ((fun j => mc_cf k j * y j) + c • Pi.single k 1) κ) := by
    intro y c
    funext κ
    rw [mc_fcB_add, hY]
    simp
  have hterm : ∀ y : Fin q → ℤ, ∀ t : ℤ,
      |G (mc_pt m (mc_Yt b k y + b k) t) + G (mc_pt m (mc_Yt b k y - b k) t) - 2 * G (mc_pt m (mc_Yt b k y) t)|
        = g (e ⟨y, t⟩) := by
    intro y t
    simp only [hg, he]
    rw [mc_add_single, mc_sub_single, mc_cons_add_succ, mc_cons_add_succ, mc_pt_base, mc_pt_base, mc_pt_base,
      ← hYc, ← hYc, ← hY]
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
  calc |∑ y ∈ mc_cajaM B k, mc_main G m (mc_Yt b k y) (b k)|
      ≤ ∑ y ∈ mc_cajaM B k, ∑ t ∈ fib y, g (e ⟨y, t⟩) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        unfold mc_main
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun t _ => hterm y t
    _ = ∑ p ∈ (mc_cajaM B k).sigma fib, g (e p) :=
        (sum_sigma (mc_cajaM B k) fib (fun p => g (e p))).symm
    _ ≤ mc_core b G M m k.succ := by
        apply mc_inj_sum _ _ e
        · intro p _ p' _ hpp
          simp only [he] at hpp
          have h0 := congrFun hpp 0
          simp only [Fin.cons_zero] at h0
          have hy : p.1 = p'.1 := by
            funext j
            have := congrFun hpp j.succ
            simp only [Fin.cons_succ] at this
            have hc : mc_cf k j ≠ 0 := by simp only [mc_cf]; split_ifs <;> norm_num
            exact mul_left_cancel₀ hc this
          exact Sigma.ext hy (heq_of_eq h0)
        · intro p hp
          rw [mem_sigma] at hp
          have hfm := (mc_fibra_mem _ _ _).mp hp.2
          have hCm : fc_Cm (mc_base b) m (e p) := by
            intro κ
            rw [mc_base_B]
            simp only [he, Fin.cons_zero, Fin.tail_cons]
            have := hfm κ
            rw [hY] at this
            simp only at this
            constructor <;> linarith [this.1, this.2]
          unfold fc_caja
          rw [Fintype.mem_piFinset]
          intro i
          rw [mem_Icc, ← abs_le]
          exact hM _ _ hCm i
        · intro η
          exact abs_nonneg _


/-- La etapa 0: base en la escala n, fibra en la 3n. -/
theorem mc_S_cero {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ) (G : (ι → ℝ) → ℝ)
    (m : ℕ) (B : ℤ) :
    mc_S b G m B 0 = ∑ y ∈ fc_caja q B, mc_Phi G m (fun κ => 3 * fc_B b y κ) := by
  unfold mc_S mc_cajaM fc_caja
  have h1 : (fun j : Fin q => Icc (-(mc_rad B 0 j)) (mc_rad B 0 j)) = (fun _ => Icc (-B) B) := by
    funext j
    simp [mc_rad]
  rw [h1]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  funext κ
  simp only [mc_Yt, mc_cf, fc_B, Nat.not_lt_zero, if_false, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- La última etapa es la suma de la red a la escala 3n. -/
theorem mc_S_final {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ) (G : (ι → ℝ) → ℝ)
    (M : ℕ) (hM : fc_CotaCaja (mc_base b) M) (n : ℕ) :
    mc_S b G (3 * n) ((M * n : ℕ) : ℤ) q = fc_W (mc_base b) G M (3 * n) := by
  classical
  rw [mc_W_fibras b G M hM]
  unfold mc_S mc_cajaM
  have h1 : (fun j : Fin q => Icc (-(mc_rad ((M * n : ℕ) : ℤ) q j)) (mc_rad ((M * n : ℕ) : ℤ) q j)) =
      (fun _ => Icc (-(((M * (3 * n) : ℕ) : ℤ) + 1)) (((M * (3 * n) : ℕ) : ℤ) + 1)) := by
    funext j
    simp only [mc_rad, j.2, if_true]
    push_cast
    ring_nf
  rw [h1]
  have hY : ∀ y : Fin q → ℤ, mc_Yt b q y = fun κ => fc_B b y κ := by
    intro y
    funext κ
    simp [mc_Yt, mc_cf, fc_B]
  simp only [hY]
  symm
  apply sum_subset
  · intro y hy
    unfold fc_caja at hy
    rw [Fintype.mem_piFinset] at hy ⊢
    intro j
    have := mem_Icc.mp (hy j)
    rw [mem_Icc]
    constructor <;> omega
  · intro y _ hy
    unfold mc_Phi
    apply sum_eq_zero
    intro t ht
    exfalso
    apply hy
    have hfm := (mc_fibra_mem _ _ _).mp ht
    have hCm : fc_Cm (mc_base b) (3 * n) (Fin.cons t y) := by
      intro κ
      rw [mc_base_B]
      simp only [Fin.cons_zero, Fin.tail_cons]
      have := hfm κ
      constructor <;> linarith [this.1, this.2]
    unfold fc_caja
    rw [Fintype.mem_piFinset]
    intro j
    have := hM _ _ hCm j.succ
    simp only [Fin.cons_succ] at this
    rw [mem_Icc, ← abs_le]
    exact this


/-- La constante del defecto de extremos en la dirección k. -/
noncomputable def mc_K {ι : Type*} [Fintype ι] {q : ℕ} (b : Fin q → ι → ℤ) (A LG : ℝ) (M : ℕ) (k : Fin q) : ℝ :=
  (9 * M : ℝ) ^ q * (2 * ((∑ κ, |b k κ| : ℤ) * (LG * (∑ κ, (2 * |(b k κ : ℝ)| + (∑ κ, |b k κ| : ℤ))) / 3))) +
    (A * (2 * (2 * (∑ κ, |b k κ| : ℤ))) + 32 * (∑ κ, |b k κ| : ℤ) * A *
      ((Fintype.card ι : ℝ) ^ 2 * (4 * (∑ κ, |b k κ| : ℤ)))) * (9 * M : ℝ) ^ (q - 1)

theorem mc_pow_9 (M n j : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ j ≤ (9 * M : ℝ) ^ j * (n : ℝ) ^ j := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

/-- El defecto de extremos es O(n^{q−1}). -/
theorem mc_Ek_cota {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ) (A LG : ℝ)
    (hA0 : 0 ≤ A) (hLG0 : 0 ≤ LG) (M n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) (k : Fin q) :
    (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ q * (2 * ((∑ κ, |b k κ| : ℤ) * (LG * (∑ κ, (2 * |(b k κ : ℝ)| +
        (∑ κ, |b k κ| : ℤ))) / ((3 * n : ℕ) : ℝ)))) +
      A * (2 * (2 * (∑ κ, |b k κ| : ℤ) * (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ (q - 1))) +
      32 * (∑ κ, |b k κ| : ℤ) * A * ((Fintype.card ι : ℝ) ^ 2 * (4 * (∑ κ, |b k κ| : ℤ) *
        (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ (q - 1))) ≤ mc_K b A LG M k * (n : ℝ) ^ (q - 1) := by
  have hq : 1 ≤ q := by have := k.2; omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set β : ℝ := ((∑ κ, |b k κ| : ℤ) : ℝ) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; exact_mod_cast sum_nonneg fun κ _ => abs_nonneg (b k κ)
  set S : ℝ := ∑ κ, (2 * |(b k κ : ℝ)| + β) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun κ _ => by positivity
  have p1 := mc_pow_9 M n q hM hn
  have p2 := mc_pow_9 M n (q - 1) hM hn
  have hnq : (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * n := by rw [← pow_succ]; congr 1; omega
  have e3 : ((3 * n : ℕ) : ℝ) = 3 * n := by push_cast; ring
  rw [e3]
  have hX : 0 ≤ 2 * (β * (LG * S / (3 * n))) := by positivity
  have hY : 0 ≤ 2 * (β * (LG * S / 3)) := by positivity
  unfold mc_K
  rw [← hβ]
  calc (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ q * (2 * (β * (LG * S / (3 * n)))) +
        A * (2 * (2 * β * (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ (q - 1))) +
        32 * β * A * ((Fintype.card ι : ℝ) ^ 2 * (4 * β * (6 * (((M * n : ℕ) : ℤ) : ℝ) + 3) ^ (q - 1)))
      ≤ (9 * M : ℝ) ^ q * (n : ℝ) ^ q * (2 * (β * (LG * S / (3 * n)))) +
        A * (2 * (2 * β * ((9 * M : ℝ) ^ (q - 1) * (n : ℝ) ^ (q - 1)))) +
        32 * β * A * ((Fintype.card ι : ℝ) ^ 2 * (4 * β * ((9 * M : ℝ) ^ (q - 1) * (n : ℝ) ^ (q - 1)))) := by
        gcongr
    _ = ((9 * M : ℝ) ^ q * (2 * (β * (LG * S / 3))) +
        (A * (2 * (2 * β)) + 32 * β * A * ((Fintype.card ι : ℝ) ^ 2 * (4 * β))) * (9 * M : ℝ) ^ (q - 1)) *
          (n : ℝ) ^ (q - 1) := by
        rw [hnq]
        field_simp
        ring


/-- La comparación de las escalas n y 3n: segundas diferencias más el defecto de extremos. -/
theorem mc_paso_cota {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ) (G : (ι → ℝ) → ℝ)
    (A LG : ℝ) (hA : ∀ x, |G x| ≤ A) (hLG0 : 0 ≤ LG) (hLG : ∀ x x', |G x - G x'| ≤ LG * ∑ κ, |x κ - x' κ|)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : fc_CotaCaja (mc_base b) M) (n : ℕ) (hn : 1 ≤ n)
    (hnβ : ∀ k : Fin q, 2 * (∑ κ, |b k κ|) < ((3 * n : ℕ) : ℤ)) :
    |fc_W (mc_base b) G M (3 * n) - 3 ^ (q + 1) * fc_W (mc_base b) G M n| ≤
      3 ^ q * (∑ k : Fin (q + 1), mc_core b G M (3 * n) k + (∑ k : Fin q, mc_K b A LG M k) * (n : ℝ) ^ (q
          - 1)) := by
  classical
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have h3n : 0 < 3 * n := by omega
  set B : ℤ := ((M * n : ℕ) : ℤ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hS3 := mc_S_final b G M hM n
  have hS0 := mc_S_cero b G (3 * n) B
  have hS1 := mc_W_fibras b G M hM n
  have hT1 : |mc_S b G (3 * n) B 0 - 3 * fc_W (mc_base b) G M n| ≤ mc_core b G M (3 * n) 0 := by
    rw [hS0, hS1, mul_sum, ← sum_sub_distrib]
    exact mc_cota_fibra b G M hM n
  have hstep : ∀ k : Fin q, |mc_S b G (3 * n) B ((k : ℕ) + 1) - 3 * mc_S b G (3 * n) B k| ≤
      mc_core b G M (3 * n) k.succ + mc_K b A LG M k * (n : ℝ) ^ (q - 1) := by
    intro k
    rw [mc_S_paso, sum_add_distrib]
    have hb : ∀ κ, |b k κ| ≤ ∑ κ, |b k κ| := fun κ =>
      single_le_sum (f := fun κ => |b k κ|) (fun _ _ => abs_nonneg _) (mem_univ κ)
    have h1 := mc_cota_base b G M hM (3 * n) B k
    have h2 := mc_suma_Dt b G A LG hA hLG0 hLG (3 * n) h3n B hB0 k (∑ κ, |b k κ|) hb (hnβ k)
    have h3 := mc_Ek_cota b A LG hA0 hLG0 M n hM1 hn k
    calc |∑ y ∈ mc_cajaM B k, mc_main G (3 * n) (mc_Yt b k y) (b k) +
          ∑ y ∈ mc_cajaM B k, mc_Dt G (3 * n) (mc_Yt b k y) (b k)|
        ≤ |∑ y ∈ mc_cajaM B k, mc_main G (3 * n) (mc_Yt b k y) (b k)| +
          ∑ y ∈ mc_cajaM B k, |mc_Dt G (3 * n) (mc_Yt b k y) (b k)| :=
          (abs_add _ _).trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
      _ ≤ mc_core b G M (3 * n) k.succ + mc_K b A LG M k * (n : ℝ) ^ (q - 1) :=
          add_le_add h1 (h2.trans h3)
  have hT2 := mc_S_tele b G (3 * n) B
  have hsum : ∑ i ∈ range q, |mc_S b G (3 * n) B (i + 1) - 3 * mc_S b G (3 * n) B i| ≤
      ∑ k : Fin q, (mc_core b G M (3 * n) k.succ + mc_K b A LG M k * (n : ℝ) ^ (q - 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => |mc_S b G (3 * n) B (i + 1) - 3 * mc_S b G (3 * n) B i|) q]
    exact sum_le_sum fun k _ => hstep k
  rw [← hS3]
  have e : mc_S b G (3 * n) B q - 3 ^ (q + 1) * fc_W (mc_base b) G M n =
      (mc_S b G (3 * n) B q - 3 ^ q * mc_S b G (3 * n) B 0) +
        3 ^ q * (mc_S b G (3 * n) B 0 - 3 * fc_W (mc_base b) G M n) := by ring
  rw [e]
  have h3q : (0 : ℝ) < 3 ^ q := by positivity
  calc |(mc_S b G (3 * n) B q - 3 ^ q * mc_S b G (3 * n) B 0) +
        3 ^ q * (mc_S b G (3 * n) B 0 - 3 * fc_W (mc_base b) G M n)|
      ≤ |mc_S b G (3 * n) B q - 3 ^ q * mc_S b G (3 * n) B 0| +
        3 ^ q * |mc_S b G (3 * n) B 0 - 3 * fc_W (mc_base b) G M n| := by
        refine (abs_add _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos h3q]
    _ ≤ 3 ^ q * ∑ k : Fin q, (mc_core b G M (3 * n) k.succ + mc_K b A LG M k * (n : ℝ) ^ (q - 1)) +
        3 ^ q * mc_core b G M (3 * n) 0 := by
        gcongr
        exact hT2.trans (mul_le_mul_of_nonneg_left hsum h3q.le)
    _ = 3 ^ q * (∑ k : Fin (q + 1), mc_core b G M (3 * n) k + (∑ k : Fin q, mc_K b A LG M k) * (n : ℝ) ^
        (q - 1)) := by
        rw [Fin.sum_univ_succ, sum_add_distrib, ← sum_mul]
        ring


/-- La comparación triádica: n |w_{3n} − w_n| → 0. -/
theorem mc_triadico {ι : Type*} [Fintype ι] [Nonempty ι] {q : ℕ} (b : Fin q → ι → ℤ) (G : (ι → ℝ) → ℝ)
    (A LG : ℝ) (hA : ∀ x, |G x| ≤ A) (hLG0 : 0 ≤ LG) (hLG : ∀ x x', |G x - G x'| ≤ LG * ∑ κ, |x κ - x' κ|)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : fc_CotaCaja (mc_base b) M) :
    Tendsto (fun n : ℕ => (n : ℝ) * |fc_W (mc_base b) G M (3 * n) / ((3 * n : ℕ) : ℝ) ^ (q + 1) -
      fc_W (mc_base b) G M n / (n : ℝ) ^ (q + 1)|) atTop (𝓝 0) := by
  classical
  have h0 : ∀ κ, mc_base b 0 κ = 1 := fun κ => by simp [mc_base]
  have hcore : ∀ k : Fin (q + 1), Tendsto (fun m : ℕ => mc_core b G M m k / (m : ℝ) ^ q) atTop (𝓝 0) := by
    intro k
    have := mc_nucleo (mc_base b) 0 h0 G LG hLG0 hLG M k
    simp only [Nat.add_sub_cancel] at this
    exact this
  have h3 : Tendsto (fun n : ℕ => 3 * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun c => ⟨c, fun a ha => by omega⟩
  set K : ℝ := ∑ k : Fin q, mc_K b A LG M k with hK
  set U : ℕ → ℝ := fun n => (∑ k : Fin (q + 1), (3 : ℝ) ^ q *
    (mc_core b G M (3 * n) k / ((3 * n : ℕ) : ℝ) ^ q)) / 3 + K / (3 * n) with hU
  have hUt : Tendsto U atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => (∑ k : Fin (q + 1), (3 : ℝ) ^ q *
        (mc_core b G M (3 * n) k / ((3 * n : ℕ) : ℝ) ^ q)) / 3) atTop (𝓝 0) := by
      have := tendsto_finset_sum (univ : Finset (Fin (q + 1)))
        (fun k _ => ((hcore k).comp h3).const_mul ((3 : ℝ) ^ q))
      simp only [mul_zero, sum_const_zero] at this
      have := this.div_const 3
      rw [zero_div] at this
      exact this
    have t2 : Tendsto (fun n : ℕ => K / (3 * n)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.div_atTop
      exact (tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have := t1.add t2
    rw [add_zero] at this
    exact this
  set N0 : ℕ := (∑ k : Fin q, ∑ κ, |b k κ|).toNat + 1 with hN0
  apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) _ hUt
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hn1 : 1 ≤ n := le_trans (by omega) hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnβ : ∀ k : Fin q, 2 * (∑ κ, |b k κ|) < ((3 * n : ℕ) : ℤ) := by
    intro k
    have h1 : (∑ κ, |b k κ|) ≤ ∑ k : Fin q, ∑ κ, |b k κ| :=
      single_le_sum (f := fun k : Fin q => ∑ κ, |b k κ|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ k)
    have h2 : 0 ≤ ∑ κ, |b k κ| := sum_nonneg fun _ _ => abs_nonneg _
    have h3' : (∑ k : Fin q, ∑ κ, |b k κ|) < N0 := by
      rw [hN0]
      push_cast
      have := Int.self_le_toNat (∑ k : Fin q, ∑ κ, |b k κ|)
      omega
    have h4 : ((N0 : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
    push_cast
    omega
  have hP := mc_paso_cota b G A LG hA hLG0 hLG M hM1 hM n hn1 hnβ
  set S3 := fc_W (mc_base b) G M (3 * n)
  set S1 := fc_W (mc_base b) G M n
  set C := ∑ k : Fin (q + 1), mc_core b G M (3 * n) k with hC
  have e3 : ((3 * n : ℕ) : ℝ) = 3 * n := by push_cast; ring
  have hpos : (0 : ℝ) < (3 * (n : ℝ)) ^ (q + 1) := by positivity
  have e1 : S3 / ((3 * n : ℕ) : ℝ) ^ (q + 1) - S1 / (n : ℝ) ^ (q + 1) =
      (S3 - 3 ^ (q + 1) * S1) / (3 * (n : ℝ)) ^ (q + 1) := by
    rw [e3, mul_pow]
    field_simp
    ring
  rw [e1, abs_div, abs_of_pos hpos]
  have hK0 : 0 ≤ K := sum_nonneg fun k _ => by
    unfold mc_K
    have hβ : (0 : ℝ) ≤ ((∑ κ, |b k κ| : ℤ) : ℝ) := by exact_mod_cast sum_nonneg fun κ _ => abs_nonneg (b k κ)
    have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
    positivity
  calc (n : ℝ) * (|S3 - 3 ^ (q + 1) * S1| / (3 * (n : ℝ)) ^ (q + 1))
      ≤ (n : ℝ) * (3 ^ q * (C + K * (n : ℝ) ^ (q - 1)) / (3 * (n : ℝ)) ^ (q + 1)) := by
        gcongr
    _ = U n := by
        simp only [hU]
        rw [e3]
        have hsum : (∑ k : Fin (q + 1), (3 : ℝ) ^ q * (mc_core b G M (3 * n) k / (3 * (n : ℝ)) ^ q)) =
            C / (n : ℝ) ^ q := by
          rw [hC, Finset.sum_div, mul_pow]
          refine sum_congr rfl fun k _ => ?_
          field_simp
          ring
        rw [hsum]
        rcases Nat.eq_zero_or_pos q with hq | hq
        · have hK' : K = 0 := by rw [hK]; subst hq; simp
          rw [hK']
          subst hq
          field_simp
          ring
        · have hnq : (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * n := by rw [← pow_succ]; congr 1; omega
          rw [pow_succ, mul_pow, hnq]
          field_simp
          ring


/-! ## I. Suma triádica -/

/-- Si n |w_{3n} − w_n| → 0 y w_n → w, el error es o(1/n). -/
theorem mc_plano_triadico (W : ℕ → ℝ) (w : ℝ) (hW : Tendsto W atTop (𝓝 w))
    (h3 : Tendsto (fun n : ℕ => (n : ℝ) * |W (3 * n) - W n|) atTop (𝓝 0)) : ReinasExistencia.Plano W w := by
  intro ε hε
  rw [Metric.tendsto_atTop] at h3
  obtain ⟨N, hN⟩ := h3 (ε / 2) (by positivity)
  refine ⟨max N 1, fun n hn hn0 => ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hstep : ∀ m : ℕ, N ≤ m → 0 < m → |W (3 * m) - W m| ≤ ε / 2 / m := by
    intro m hm hm0
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
    have := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hmr.le (abs_nonneg _))] at this
    rw [le_div_iff₀ hmr, mul_comm]
    exact this.le
  set a : ℕ → ℝ := fun J => W (3 ^ J * n) with ha
  have hbound : ∀ J : ℕ, |a J - W n| ≤ ε / 2 / n * (3 / 2 * (1 - (1 / 3 : ℝ) ^ J)) := by
    intro J
    induction J with
    | zero => simp [ha]
    | succ J ih =>
      have hm : N ≤ 3 ^ J * n := le_trans (le_trans (le_max_left _ _) hn) (Nat.le_mul_of_pos_left n (by
          positivity))
      have hm0 : 0 < 3 ^ J * n := by positivity
      have h1 := hstep (3 ^ J * n) hm hm0
      have e : a (J + 1) = W (3 * (3 ^ J * n)) := by simp only [ha]; congr 1; ring
      have e2 : ε / 2 / ((3 ^ J * n : ℕ) : ℝ) = ε / 2 / n * (1 / 3 : ℝ) ^ J := by
        push_cast
        field_simp
        left
        ring
      calc |a (J + 1) - W n| ≤ |a (J + 1) - a J| + |a J - W n| := abs_sub_le _ _ _
        _ ≤ ε / 2 / n * (1 / 3 : ℝ) ^ J + ε / 2 / n * (3 / 2 * (1 - (1 / 3 : ℝ) ^ J)) := by
            gcongr
            rw [e, ← e2]
            exact h1
        _ = ε / 2 / n * (3 / 2 * (1 - (1 / 3 : ℝ) ^ (J + 1))) := by ring
  have hlim : Tendsto a atTop (𝓝 w) := by
    apply hW.comp
    exact tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_right _ hn0)
      (Nat.tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hle : |w - W n| ≤ ε / 2 / n * (3 / 2) := by
    have ht : Tendsto (fun J => |a J - W n|) atTop (𝓝 |w - W n|) := (hlim.sub_const _).abs
    refine le_of_tendsto ht (Eventually.of_forall fun J => (hbound J).trans ?_)
    have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ J := by positivity
    have h0 : 0 ≤ ε / 2 / n := by positivity
    nlinarith
  rw [abs_mul, Nat.abs_cast, abs_sub_comm]
  calc (n : ℝ) * |w - W n| ≤ n * (ε / 2 / n * (3 / 2)) := mul_le_mul_of_nonneg_left hle hnr.le
    _ = 3 / 4 * ε := by field_simp; ring
    _ ≤ ε := by linarith


/-! ## J. El rango de la red entera: el exponente es la dimensión de la red -/

/-- Vectores racionales independientes sobre ℚ lo son sobre ℝ. -/
theorem mc_indep_QR {s ι' : Type*} [Fintype s] (u : s → ι' → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℝ (fun i κ => ((u i κ : ℚ) : ℝ)) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg i
  have key : ∀ φ : Module.Dual ℚ ℝ, φ (g i) = 0 := by
    intro φ
    refine hu (fun j => φ (g j)) ?_ i
    funext κ
    have hκ := congrFun hg κ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hκ ⊢
    have h0 : φ (∑ j, g j * ((u j κ : ℚ) : ℝ)) = 0 := by rw [hκ, map_zero]
    rw [map_sum] at h0
    rw [← h0]
    refine sum_congr rfl fun j _ => ?_
    have e : g j * ((u j κ : ℚ) : ℝ) = (u j κ : ℚ) • g j := by
      rw [Rat.smul_def]
      ring
    rw [e, map_smul, smul_eq_mul, mul_comm]
  exact (Module.forall_dual_apply_eq_zero_iff ℚ (g i)).mp key

/-- Si las soluciones enteras de un sistema entero están generadas por D vectores, la dimensión real de las
soluciones es a lo sumo D: |ι| ≤ rango real de las filas + D. -/
theorem mc_rango_entero {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {ℓ D : ℕ} (R : Fin ℓ → ι' → ℤ)
    (B : Fin D → ι' → ℤ)
    (hspan : ∀ z : ι' → ℤ, (∀ i, ∑ v, (R i v : ℝ) * (z v : ℝ) = 0) →
      ∃ η : Fin D → ℤ, z = fun κ => ∑ j, η j * B j κ) :
    Fintype.card ι' ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i v => (R i v : ℝ))) + D := by
  classical
  set AQ : Matrix (Fin ℓ) ι' ℚ := Matrix.of fun i v => (R i v : ℚ) with hAQ
  set f := AQ.mulVecLin with hf
  -- rango–nulidad sobre ℚ
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrange : Module.finrank ℚ (LinearMap.range f) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i v => (R i v : ℚ))) := by
    show AQ.rank = _
    rw [Matrix.rank_eq_finrank_span_row]
    rfl
  -- el núcleo racional está generado por la base entera
  set BQ : Fin D → ι' → ℚ := fun j κ => (B j κ : ℚ) with hBQ
  have hker : LinearMap.ker f ≤ Submodule.span ℚ (Set.range BQ) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    set N : ℕ := ∏ κ, (v κ).den with hN
    have hNpos : 0 < N := Finset.prod_pos fun κ _ => (v κ).den_pos
    set z : ι' → ℤ := fun κ => (v κ).num * ∏ κ' ∈ univ.erase κ, ((v κ').den : ℤ) with hz
    have hzv : ∀ κ, ((z κ : ℤ) : ℚ) = N * v κ := by
      intro κ
      simp only [hz, hN]
      push_cast
      rw [← Finset.mul_prod_erase univ (fun κ => ((v κ).den : ℚ)) (mem_univ κ), ← Rat.mul_den_eq_num]
      ring
    have hzmem : ∀ i, ∑ w, (R i w : ℝ) * (z w : ℝ) = 0 := by
      intro i
      have h1 := congrFun hv i
      simp only [hf, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hAQ, Matrix.of_apply,
        Pi.zero_apply] at h1
      have h2 : ∑ w, (R i w : ℚ) * (z w : ℚ) = N * ∑ w, (R i w : ℚ) * v w := by
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [hzv]
        ring
      rw [h1, mul_zero] at h2
      have h3 : ((∑ w, (R i w : ℚ) * (z w : ℚ) : ℚ) : ℝ) = 0 := by rw [h2]; simp
      push_cast at h3
      exact h3
    obtain ⟨η, hη⟩ := hspan z hzmem
    have hv' : v = ∑ j, ((η j : ℚ) / N) • BQ j := by
      funext κ
      have h1 := congrFun hη κ
      have h2 : ((z κ : ℤ) : ℚ) = ∑ j, (η j : ℚ) * (B j κ : ℚ) := by rw [h1]; push_cast; rfl
      rw [hzv] at h2
      have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hBQ]
      have e : ∑ x, (η x : ℚ) / N * (B x κ : ℚ) = (∑ x, (η x : ℚ) * (B x κ : ℚ)) / N := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun x _ => by ring
      rw [e, ← h2]
      field_simp
    rw [hv']
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hkerD : Module.finrank ℚ (LinearMap.ker f) ≤ D :=
    (Submodule.finrank_mono hker).trans (finrank_range_le_card BQ |>.trans (by simp))
  -- el rango racional no pasa del real
  set sQ : Set (ι' → ℚ) := Set.range fun i v => (R i v : ℚ) with hsQ
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℚ sQ
  have hbfin : b.Finite := (Set.finite_range _).subset hbs
  letI : Fintype b := hbfin.fintype
  have hQr : Module.finrank ℚ (Submodule.span ℚ sQ) = Fintype.card b := by
    rw [← hbspan, finrank_span_set_eq_card hbli, Set.toFinset_card]
  set c : b → ι' → ℝ := fun x κ => ((x.1 κ : ℚ) : ℝ) with hc
  have hcli : LinearIndependent ℝ c := mc_indep_QR (fun x : b => x.1) hbli
  set W := Submodule.span ℝ (Set.range fun i v => (R i v : ℝ)) with hW
  have hcW : ∀ x : b, c x ∈ W := by
    intro x
    obtain ⟨i, hi⟩ := hbs x.2
    have : c x = fun v => (R i v : ℝ) := by
      funext v
      simp only [hc, ← hi]
      push_cast
      rfl
    rw [this]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hcard : Fintype.card b ≤ Module.finrank ℝ W := by
    have hli : LinearIndependent ℝ (fun x : b => (⟨c x, hcW x⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hcli
    exact hli.fintype_card_le_finrank
  rw [hrange, hQr] at hrn
  omega


/-- Los coeficientes de las familias, enteros. -/
def mc_cfZ : Fam → Fin 2 → ℤ
  | .R => ![1, 0]
  | .C => ![0, 1]
  | .D => ![1, -1]
  | .A => ![1, 1]

theorem mc_cfZ_cast (F : Fam) (e : Fin 2) : ((mc_cfZ F e : ℤ) : ℝ) = cf F e := by
  cases F <;> fin_cases e <;> simp [mc_cfZ, cf]

/-- La forma de una igualdad, con coeficientes enteros. -/
def mc_formaZ {c a : ℕ} : IgualdadRC c a → (Fin c × Fin 2) ⊕ Fin a → ℤ
  | .cc F α β, .inl v => (if v.1 = α then mc_cfZ F v.2 else 0) - (if v.1 = β then mc_cfZ F v.2 else 0)
  | .cc _ _ _, .inr _ => 0
  | .ce F α _, .inl v => if v.1 = α then mc_cfZ F v.2 else 0
  | .ce _ _ t, .inr u => if u = t then -1 else 0
  | .ee _ _, .inl _ => 0
  | .ee t u, .inr w => (if w = t then 1 else 0) - (if w = u then 1 else 0)

theorem mc_formaZ_cast {c a : ℕ} (E : IgualdadRC c a) (v : (Fin c × Fin 2) ⊕ Fin a) :
    ((mc_formaZ E v : ℤ) : ℝ) = E.forma v := by
  cases E <;> cases v <;> simp only [mc_formaZ, IgualdadRC.forma] <;> push_cast <;> simp [mc_cfZ_cast]

/-- El exponente de una red bien formada no pasa del número de vectores que generan su red entera. -/
theorem mc_d_le (ρ : RedCasillas) (hρ : ρ.Bien) {D : ℕ} (B : Fin D → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ)
    (hspan : ∀ z ∈ fc_Gam ρ, ∃ η : Fin D → ℤ, z = fun κ => fc_B B η κ) : ρ.d ≤ D := by
  classical
  set R : Fin ρ.ecs.length → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ := fun i v => mc_formaZ (ρ.ecs.get i) v with hR
  have h := mc_rango_entero R B (fun z hz => by
    obtain ⟨η, hη⟩ := hspan z (by
      intro i
      have := hz i
      simp only [hR, mc_formaZ_cast] at this
      exact this)
    exact ⟨η, hη⟩)
  have hfun : (fun i v => ((R i v : ℤ) : ℝ)) = fun i : Fin ρ.ecs.length => (ρ.ecs.get i).forma := by
    funext i v
    exact mc_formaZ_cast _ _
  have hrange : (Set.range fun i v => ((R i v : ℤ) : ℝ)) =
      Set.range fun i : Fin ρ.ecs.length => (ρ.ecs.get i).forma := by
    rw [hfun]
  rw [hrange] at h
  have hcard : Fintype.card ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a) = 2 * ρ.c + ρ.a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard] at h
  have hB := hρ.1
  have : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin ρ.ecs.length => (ρ.ecs.get i).forma)) =
      ρ.rango := rfl
  omega


/-! ## K. La base (1, b₁, …, b_q) de la red entera de una red de casillas -/

/-- Las soluciones enteras con la coordenada κ0 nula. -/
def mc_Gam0 (ρ : RedCasillas) (κ0 : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a) :
    Submodule ℤ ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ) where
  carrier := {z | z ∈ fc_Gam ρ ∧ z κ0 = 0}
  add_mem' := by
    intro x y hx hy
    exact ⟨(fc_Gam ρ).add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨(fc_Gam ρ).zero_mem, rfl⟩
  smul_mem' := by
    intro r x hx
    exact ⟨(fc_Gam ρ).smul_mem r hx.1, by simp [hx.2]⟩

/-- La base del hiperplano y sus propiedades. -/
theorem mc_base_existe (ρ : RedCasillas) (hρ : ρ.Bien) (κ0 : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a) :
    ∃ (q : ℕ) (b : Fin q → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ),
      (∀ η : Fin (q + 1) → ℤ, (fun κ => fc_B (mc_base b) η κ) ∈ fc_Gam ρ) ∧
      (∀ z ∈ fc_Gam ρ, ∃ η : Fin (q + 1) → ℤ, z = fun κ => fc_B (mc_base b) η κ) ∧
      (∀ η η' : Fin (q + 1) → ℤ, (fun κ => fc_B (mc_base b) η κ) = (fun κ => fc_B (mc_base b) η' κ) → η =
          η') := by
  classical
  obtain ⟨q, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a)) (mc_Gam0 ρ κ0)
  set b : Fin q → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ := fun j => ((bas j : mc_Gam0 ρ κ0) : _ → ℤ) with hbdef
  have hb0 : ∀ j, b j ∈ fc_Gam ρ ∧ b j κ0 = 0 := fun j => (bas j).2
  have hbind : LinearIndependent ℤ b :=
    bas.linearIndependent.map' (mc_Gam0 ρ κ0).subtype (Submodule.ker_subtype _)
  have hbsum : ∀ c : Fin q → ℤ, (fun κ => fc_B b c κ) = ∑ j, c j • b j := by
    intro c
    funext κ
    simp [fc_B, Finset.sum_apply, smul_eq_mul]
  have huno := fc_uno_mem ρ hρ
  have hB : ∀ η : Fin (q + 1) → ℤ, (fun κ => fc_B (mc_base b) η κ) =
      η 0 • (fun _ => (1 : ℤ)) + ∑ j, Fin.tail η j • b j := by
    intro η
    funext κ
    rw [mc_base_B]
    simp [fc_B, Finset.sum_apply, smul_eq_mul]
  refine ⟨q, b, ?_, ?_, ?_⟩
  · intro η
    rw [hB]
    exact (fc_Gam ρ).add_mem ((fc_Gam ρ).smul_mem _ huno)
      ((fc_Gam ρ).sum_mem fun j _ => (fc_Gam ρ).smul_mem _ (hb0 j).1)
  · intro z hz
    have hz' : z - z κ0 • (fun _ => (1 : ℤ)) ∈ mc_Gam0 ρ κ0 :=
      ⟨(fc_Gam ρ).sub_mem hz ((fc_Gam ρ).smul_mem _ huno), by simp⟩
    set w : mc_Gam0 ρ κ0 := ⟨_, hz'⟩
    refine ⟨Fin.cons (z κ0) (fun j => bas.repr w j), ?_⟩
    rw [hB]
    have hrep := congrArg Subtype.val (bas.sum_repr w)
    rw [Submodule.coe_sum] at hrep
    simp only [Submodule.coe_smul] at hrep
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [hrep]
    simp [w]
  · intro η η' h
    have h0 : η 0 = η' 0 := by
      have := congrFun h κ0
      simp only at this
      rw [mc_base_B, mc_base_B] at this
      have e : ∀ c : Fin q → ℤ, fc_B b c κ0 = 0 := fun c => by simp [fc_B, (hb0 _).2]
      rw [e, e] at this
      simpa using this
    have ht : Fin.tail η = Fin.tail η' := by
      rw [hB, hB, h0] at h
      have h2 : ∑ j, Fin.tail η j • b j = ∑ j, Fin.tail η' j • b j := add_left_cancel h
      have h3 : ∑ j, (Fin.tail η - Fin.tail η') j • b j = 0 := by
        simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h2, sub_self]
      funext j
      have := Fintype.linearIndependent_iff.mp hbind _ h3 j
      rwa [Pi.sub_apply, sub_eq_zero] at this
    rw [← Fin.cons_self_tail η, ← Fin.cons_self_tail η', h0, ht]


/-! ## L. El perfil truncado y el muestreo -/

/-- Truncar al intervalo [0, 1]. -/
noncomputable def mc_cl (u : ℝ) : ℝ := max 0 (min 1 u)

theorem mc_cl_mem (u : ℝ) : mc_cl u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem mc_cl_lip (u u' : ℝ) : |mc_cl u - mc_cl u'| ≤ |u - u'| := by
  unfold mc_cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem mc_cl_id (u : ℝ) (h : u ∈ Set.Icc (0 : ℝ) 1) : mc_cl u = u := by
  unfold mc_cl
  rw [min_eq_right h.2, max_eq_right h.1]

/-- El producto de las lecturas del perfil, con las coordenadas truncadas al cubo. -/
noncomputable def mc_Gt (ρ : RedCasillas) (p : ℝ → ℝ → ℝ) (x : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℝ) : ℝ :=
  fc_G ρ p (fun κ => mc_cl (x κ))

theorem mc_Gt_cotas (ρ : RedCasillas) (p : ℝ → ℝ → ℝ) (Bp L : ℝ)
    (hGA : ∀ x, fc_cubo x → |fc_G ρ p x| ≤ Bp ^ ρ.r)
    (hGL : ∀ x x', fc_cubo x → fc_cubo x' → |fc_G ρ p x - fc_G ρ p x'| ≤ L * ∑ κ, |x κ - x' κ|) (hL0 : 0 ≤ L) :
    (∀ x, |mc_Gt ρ p x| ≤ Bp ^ ρ.r) ∧ ∀ x x', |mc_Gt ρ p x - mc_Gt ρ p x'| ≤ L * ∑ κ, |x κ - x' κ| := by
  have hc : ∀ x : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℝ, fc_cubo (fun κ => mc_cl (x κ)) :=
    fun x κ => mc_cl_mem (x κ)
  refine ⟨fun x => hGA _ (hc x), fun x x' => (hGL _ _ (hc x) (hc x')).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hL0
  exact sum_le_sum fun κ _ => mc_cl_lip _ _

/-- Si no hay coordenadas, la red tiene un único índice y su valor es el peso. -/
theorem mc_vacio (ρ : RedCasillas) (hρ : ρ.Bien) (hι : IsEmpty ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a))
    (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : ρ.valorRC P n = ρ.peso := by
  classical
  have hc : IsEmpty (Fin ρ.c) := ⟨fun α => hι.false (.inl (α, 0))⟩
  have ha : IsEmpty (Fin ρ.a) := ⟨fun t => hι.false (.inr t)⟩
  have hr : IsEmpty (Fin ρ.r) := ⟨fun k => hc.false (ρ.lee k)⟩
  have hc0 : ρ.c = 0 := by
    by_contra h
    exact hc.false ⟨0, Nat.pos_of_ne_zero h⟩
  have ha0 : ρ.a = 0 := by
    by_contra h
    exact ha.false ⟨0, Nat.pos_of_ne_zero h⟩
  have hd : ρ.d = 0 := by
    have := hρ.1
    omega
  have hidx : ρ.indices n = univ := by
    unfold RedCasillas.indices
    apply filter_true_of_mem
    intro z _ E _
    cases E with
    | cc F α β => exact (hc.false α).elim
    | ce F α t => exact (hc.false α).elim
    | ee t u => exact (ha.false t).elim
  have hcard : (univ : Finset ((Fin ρ.c → Fin n × Fin n) × (Fin ρ.a → Fin n))).card = 1 := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hc0, ha0]
    simp
  unfold RedCasillas.valorRC ReinasExistencia.normalizada ReinasOperador.red
  rw [hidx, univ_eq_empty (α := Fin ρ.r)]
  simp only [prod_empty, mul_one, sum_const, hcard, one_smul, hd, pow_zero, div_one]


/-! ## M. `LeyMallaCasillas` -/

/-- lem:centered-mesh con las tablas de (B.1): cada red de casillas bien formada tiene límite con error
o(1/n). -/
theorem mallaCasillas : LeyMallaCasillas := by
  intro ρ hρ p P hP
  classical
  by_cases hι : IsEmpty ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a)
  · exact ⟨ρ.peso, fc_plano_congr (fun n _ => (mc_vacio ρ hρ hι P n).symm) (fc_plano_const ρ.peso)⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨κ0⟩ := hι
  haveI : Nonempty ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a) := ⟨κ0⟩
  obtain ⟨q, b, hmem, hspan, huniq⟩ := mc_base_existe ρ hρ κ0
  set B := mc_base b with hBdef
  have hBsum : ∀ η : Fin (q + 1) → ℤ, (fun κ => fc_B B η κ) = ∑ i, η i • B i := by
    intro η
    funext κ
    simp [fc_B, Finset.sum_apply, smul_eq_mul]
  have hind : LinearIndependent ℤ B := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : (fun κ => fc_B B g κ) = (fun κ => fc_B B 0 κ) := by
      rw [hBsum, hBsum, hg]
      simp
    rw [huniq g 0 h0]
    rfl
  obtain ⟨M, hM1, hM⟩ := fc_caja_cota B (fc_indep_real B hind)
  have hBmem : ∀ i, B i ∈ fc_Gam ρ := by
    intro i
    have := hmem (Pi.single i 1)
    rw [hBsum] at this
    simpa [Pi.single_apply] using this
  have hd : ρ.d = q + 1 := le_antisymm (mc_d_le ρ hρ B hspan) (fc_dim ρ hρ B hind hBmem)
  obtain ⟨⟨Lp, hLp⟩, hPp⟩ := hP
  obtain ⟨Bp, hBp1, hpB, hGA, hGL⟩ := fc_G_cotas ρ p Lp hLp
  have hBp0 : 0 ≤ Bp := le_trans zero_le_one hBp1
  set LG : ℝ := Bp ^ ρ.r * (max Lp 0 * (2 * ρ.r)) with hLG
  have hLG0 : 0 ≤ LG := mul_nonneg (pow_nonneg hBp0 _) (mul_nonneg (le_max_right _ _) (by positivity))
  obtain ⟨hGtA, hGtL⟩ := mc_Gt_cotas ρ p Bp LG hGA hGL hLG0
  set G := mc_Gt ρ p with hGdef
  have hrow : ∀ κ, ∃ i, B i κ ≠ 0 := fun κ => ⟨0, by simp [hBdef, mc_base]⟩
  obtain ⟨w, hw⟩ := fc_nucleo B G (Bp ^ ρ.r) LG (pow_nonneg hBp0 _) hLG0 (fun x _ => hGtA x)
    (fun x x' _ _ => hGtL x x') M hM1 hM hrow
  have htri := mc_triadico b G (Bp ^ ρ.r) LG hGtA hLG0 hGtL M hM1 hM
  have hpl : ReinasExistencia.Plano (fun m : ℕ => fc_W B G M m / (m : ℝ) ^ (q + 1)) w :=
    mc_plano_triadico _ w hw htri
  -- los centros están en el cubo
  have hcen : ∀ (n : ℕ) (i : Fin n), ((((i : ℕ) : ℝ) + 1 / 2) / n) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n i
    have hn : 0 < n := Fin.pos i
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨by positivity, by rw [div_le_one hnr]; linarith⟩
  -- la suma de la red con el perfil en los centros
  have hW : ∀ n : ℕ, fc_W B G M n = ∑ z ∈ ρ.indices n, ∏ k : Fin ρ.r,
      p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n) (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n) := by
    intro n
    have := fc_suma_indices ρ B M hM hmem (fun z hz => hspan z hz) (fun y y' h => huniq y y' h)
      (fun x => G (fun κ => ((x κ : ℝ) + 1 / 2) / n)) n
    rw [fc_W]
    refine (this.symm.trans (sum_congr rfl fun z _ => ?_))
    simp only [hGdef, mc_Gt, fc_G, fc_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    refine prod_congr rfl fun k _ => ?_
    push_cast
    rw [mc_cl_id _ (hcen n _), mc_cl_id _ (hcen n _)]
  have hval : ∀ n : ℕ, ρ.valorRC P n = ρ.peso * (∑ z ∈ ρ.indices n, ∏ k : Fin ρ.r,
      P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2) / (n : ℝ) ^ ρ.d := by
    intro n
    simp only [RedCasillas.valorRC, ReinasExistencia.normalizada, ReinasOperador.red, mul_sum]
  -- el error de muestreo
  have herr : ReinasExistencia.Plano
      (fun n => ρ.valorRC P n - ρ.peso * (fc_W B G M n / (n : ℝ) ^ (q + 1))) 0 := by
    intro ε hε
    set C : ℝ := |ρ.peso| * (Bp ^ ρ.r * ρ.r) + 1 with hC
    have hC0 : 0 < C := by positivity
    set δ : ℝ := min 1 (ε / C) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨N, hN⟩ := hPp δ hδ0
    refine ⟨max N 1, fun n hn hn0 => ?_⟩
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnd : (0 : ℝ) < (n : ℝ) ^ ρ.d := by positivity
    have hPd := hN n (le_trans (le_max_left _ _) hn)
    have hdif : ∀ i j : Fin n,
        |P n i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| ≤ δ / n := by
      intro i j
      rw [le_div_iff₀ hnr, mul_comm]
      exact hPd i j
    have hδn : δ / n ≤ 1 := by
      rw [div_le_one hnr]
      exact le_trans (min_le_left _ _) hn1
    have hterm : ∀ z ∈ ρ.indices n, |∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
        ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
          (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)| ≤ Bp ^ ρ.r * (ρ.r * (δ / n)) := by
      intro z _
      have h1 := fc_prod_dif (univ : Finset (Fin ρ.r))
        (fun k => P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2)
        (fun k => p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
          (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)) Bp hBp1
        (fun k _ => by
          have e1 := hdif (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2
          have e2 := hpB _ _ (hcen n (z.1 (ρ.lee k)).1) (hcen n (z.1 (ρ.lee k)).2)
          have e3 := abs_sub_abs_le_abs_sub (P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2)
            (p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n) (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))
          dsimp only
          linarith)
        (fun k _ => by
          have e2 := hpB _ _ (hcen n (z.1 (ρ.lee k)).1) (hcen n (z.1 (ρ.lee k)).2)
          dsimp only
          linarith)
      rw [card_univ, Fintype.card_fin] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hBp0 _))
      calc ∑ k : Fin ρ.r, |P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
            p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n) (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)|
          ≤ ∑ _k : Fin ρ.r, δ / n := sum_le_sum fun k _ => hdif _ _
        _ = ρ.r * (δ / n) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard := tamCasillas ρ hρ n
    have hsum : |∑ z ∈ ρ.indices n, (∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
        ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
          (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))| ≤ (n : ℝ) ^ ρ.d * (Bp ^ ρ.r * (ρ.r * (δ / n))) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z ∈ ρ.indices n, |∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
            ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
              (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)|
          ≤ ∑ _z ∈ ρ.indices n, Bp ^ ρ.r * (ρ.r * (δ / n)) := sum_le_sum hterm
        _ = ((ρ.indices n).card : ℝ) * (Bp ^ ρ.r * (ρ.r * (δ / n))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ ρ.d * (Bp ^ ρ.r * (ρ.r * (δ / n))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    have e : ρ.valorRC P n - ρ.peso * (fc_W B G M n / (n : ℝ) ^ (q + 1)) =
        ρ.peso * (∑ z ∈ ρ.indices n, (∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
          ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
            (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))) / (n : ℝ) ^ ρ.d := by
      rw [hval n, hW n, ← hd, sum_sub_distrib]
      ring
    rw [sub_zero]
    dsimp only
    rw [e]
    have hδε : δ ≤ ε / C := min_le_right _ _
    calc |(n : ℝ) * (ρ.peso * (∑ z ∈ ρ.indices n, (∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
          ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
            (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))) / (n : ℝ) ^ ρ.d)|
        = n * (|ρ.peso| * |∑ z ∈ ρ.indices n, (∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
          ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
            (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))|) / (n : ℝ) ^ ρ.d := by
          rw [abs_mul, abs_of_pos hnr, mul_div_assoc, abs_mul, abs_div, abs_of_pos hnd]
          ring
      _ ≤ n * (|ρ.peso| * ((n : ℝ) ^ ρ.d * (Bp ^ ρ.r * (ρ.r * (δ / n))))) / (n : ℝ) ^ ρ.d := by
          gcongr
      _ = |ρ.peso| * (Bp ^ ρ.r * ρ.r) * δ := by
          field_simp
          ring
      _ ≤ C * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ0.le
          rw [hC]
          linarith
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hδε hC0.le
      _ = ε := by field_simp
  refine ⟨ρ.peso * w, ?_⟩
  have h2 := fc_plano_mul (fc_plano_const ρ.peso) hpl
  have h3 := fc_plano_add herr h2
  rw [zero_add] at h3
  exact fc_plano_congr (fun n _ => by ring) h3


end ReinasCoste
