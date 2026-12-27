import ReinasCoste.FilasMeta
import ReinasCoste.Cota
import ReinasCoste.Final
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Field

/-!
# Pruebas: B.6 con resto, la brecha, las cotas discretas, la familia física, las capas y los controles

- `b6Resto`: θ(I + H) = I − R da (I + H)·θ Σ_{s<S} R^s = I − R^S, e I − (I + H)^{−1} = H − H(I + H)^{−1}H.
- `brechaFis`: la forma de I + H es Σ_ℓ (1 − m_ℓ) z_ℓ² + Σ_e x_e (Σ_{ℓ∋e} z_ℓ)² + (Σ ω z)²/(2n), con m_ℓ la
  masa de la línea: uno en los ejes y a lo sumo 1 − c en las oblicuas. Da C₀ = 5 y c₀ = c²/16.
- `b6Cotas`: Cauchy–Schwarz para la forma semidefinida de R da ‖R v‖ ≤ ρ‖v‖; la brecha da ‖(I + H)^{−1}‖ ≤ 1/c₀
  y las filas de H tienen norma a lo sumo A/√n.
- `familiaFis`: las filas de |H| suman a lo sumo 4 y sus entradas valen a lo sumo (K + 1/2)/n; el campo vale a
  lo sumo (1/2 + A + A²/c₀)/n.
- `reduccionCapas`: dos campos que difieren en δ dan valores que difieren en C n^{−j} k δ n, con el recuento de
  `cotaValor`; las capas de la serie difieren en θ A² ρ^S / n. Cada valor es continuo en el campo.
-/

namespace ReinasCoste

open Finset Filter Topology Matrix

/-! ## Familias y líneas físicas -/

/-- Las cuatro familias. -/
theorem fa_univ_fam : (univ : Finset Fam) = {.R, .C, .D, .A} := by decide

/-- Una suma sobre las familias. -/
theorem fa_sum_fam {M : Type*} [AddCommMonoid M] (g : Fam → M) :
    ∑ F, g F = g .R + g .C + g .D + g .A := by
  rw [fa_univ_fam]
  simp [add_assoc]

/-- Las imágenes de las familias son disjuntas. -/
theorem fa_disj (n : ℕ) :
    ((univ : Finset Fam) : Set Fam).PairwiseDisjoint fun F => (lineasFis n F).image (Prod.mk F) := by
  intro F _ G _ hFG
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l h1 h2
  simp only [mem_image] at h1 h2
  obtain ⟨b, _, rfl⟩ := h1
  obtain ⟨b', _, h⟩ := h2
  exact hFG (Prod.ext_iff.mp h).1.symm

/-- Número de líneas físicas de cada familia. -/
theorem fa_card_lineas (n : ℕ) (F : Fam) :
    (lineasFis n F).card = if F = .R ∨ F = .C then n else 2 * n - 1 := by
  cases F <;> simp [lineasFis, Int.card_Ico, Int.card_Ioo] <;> omega

/-! ## Controles -/

/-- Los cruces del tablero de lado 2. -/
theorem controlCruces : ControlCruces := by
  intro x
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [cruceFis, Fintype.sum_prod_type, Fin.sum_univ_two, delta, lineaC, idx]

/-- Hay 6n − 2 líneas físicas. -/
theorem controlLineas : ControlLineas := by
  intro n hn
  unfold todasFis
  rw [card_biUnion (fa_disj n)]
  simp only [card_image_of_injective _ (Prod.mk_right_injective _), fa_card_lineas]
  rw [fa_sum_fam]
  simp
  omega

/-- n veces la oblicua libre menos t. -/
theorem fa_oblicua (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℝ) * ((2 * (n : ℝ) - 1) / n - t) = (2 - t) * n - 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- La oblicua libre no tiene límite con error o(1/n): n·(u_n − t) = (2 − t)n − 1. -/
theorem controlOblicuaLibre : ControlOblicuaLibre := by
  rintro ⟨t, ht⟩
  obtain ⟨N, hN⟩ := ht (1 / 2) (by norm_num)
  have h1 := hN (N + 1) (by omega) (by omega)
  have h2 := hN (4 * (N + 1)) (by omega) (by omega)
  rw [fa_oblicua _ (by omega)] at h1 h2
  push_cast at h1 h2
  rw [abs_le] at h1 h2
  nlinarith [h1.1, h2.2]

/-- La diferencia 0 y la suma 1 no se cortan en el tablero de lado 2. -/
theorem controlRefutado : ControlRefutado := by
  unfold ControlRefutado
  simp [cruceFis, Fintype.sum_prod_type, Fin.sum_univ_two, delta, lineaC, idx]

/-! ## B.6 con resto exacto -/

/-- B.6 con resto exacto. -/
theorem b6Resto : LeyB6Resto := by
  intro n x θ S h
  set H := matH n x with hH
  set R := matR n x θ with hRdef
  set G := (1 + H)⁻¹ with hGdef
  have hG1 : (1 + H) * G = 1 := Matrix.mul_nonsing_inv _ h
  have hG2 : G * (1 + H) = 1 := Matrix.nonsing_inv_mul _ h
  have hR : θ • (1 + H) = 1 - R := by rw [hRdef, matR]; abel
  have hgeo : θ • (∑ s ∈ range S, R ^ s) = G - R ^ S * G := by
    have h0 := geom_sum_mul_neg R S
    rw [← hR, Matrix.mul_smul] at h0
    calc θ • (∑ s ∈ range S, R ^ s) = θ • (∑ s ∈ range S, R ^ s) * ((1 + H) * G) := by
          rw [hG1, mul_one]
      _ = (θ • ((∑ s ∈ range S, R ^ s) * (1 + H))) * G := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (1 - R ^ S) * G := by rw [h0]
      _ = G - R ^ S * G := by rw [sub_mul, one_mul]
  have hsum : θ • ∑ s ∈ range S, H * R ^ s * H = H * (θ • ∑ s ∈ range S, R ^ s) * H := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hGH : G * H = 1 - G := by
    have := hG2
    rw [Matrix.mul_add, Matrix.mul_one] at this
    rw [← this]
    abel
  have hkey : 1 - G = H - H * G * H := by
    rw [Matrix.mul_assoc, hGH, Matrix.mul_sub, Matrix.mul_one]
    have : H * G = 1 - G := by
      have := hG1
      rw [Matrix.add_mul, Matrix.one_mul] at this
      rw [← this]
      abel
    rw [this]
    abel
  rw [hsum, hgeo]
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have e1 : H * (R ^ S * G) * H = H * R ^ S * G * H := by
    rw [Matrix.mul_assoc H (R ^ S) G]
  rw [e1, add_sub_assoc, hkey]
  abel

/-! ## Álgebra lineal en dimensión finita -/

section Generico

variable {ι : Type*} [Fintype ι]

/-- La forma de `BrechaFis` como producto escalar. -/
theorem fa_forma_dot (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    ∑ a, ∑ b, v a * M a b * v b = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem fa_sq_dot (v : ι → ℝ) : ∑ a, v a ^ 2 = v ⬝ᵥ v := by
  simp only [dotProduct, sq]

theorem fa_dot_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [← fa_sq_dot]
  exact sum_nonneg fun a _ => sq_nonneg _

/-- Cauchy–Schwarz. -/
theorem fa_cs (u v : ι → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have := sum_mul_sq_le_sq_mul_sq univ u v
  simpa [dotProduct, sq] using this

theorem fa_dot_simetrica {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- Cauchy–Schwarz para una forma simétrica semidefinida positiva. -/
theorem fa_cs_psd {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (hpos : ∀ w, 0 ≤ w ⬝ᵥ (M *ᵥ w)) (u v : ι → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  have h : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ (M *ᵥ v)) * (t * t) + (2 * (u ⬝ᵥ (M *ᵥ v))) * t +
      (u ⬝ᵥ (M *ᵥ u)) := by
    intro t
    have := hpos (u + t • v)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at this
    rw [fa_dot_simetrica hM v u] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-- Una matriz simétrica con 0 ≤ M ≤ ρ contrae por ρ. -/
theorem fa_contrae {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : ∀ w, 0 ≤ w ⬝ᵥ (M *ᵥ w)) (hle : ∀ w, w ⬝ᵥ (M *ᵥ w) ≤ ρ * (w ⬝ᵥ w)) (v : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ρ ^ 2 * (v ⬝ᵥ v) := by
  set w := M *ᵥ v with hw
  have hw0 := fa_dot_nonneg w
  have hv0 := fa_dot_nonneg v
  have h1 : (w ⬝ᵥ w) * (w ⬝ᵥ w) ≤ (w ⬝ᵥ w) * (ρ ^ 2 * (v ⬝ᵥ v)) := by
    have hcs := fa_cs_psd hM hpos w v
    rw [← hw] at hcs
    calc (w ⬝ᵥ w) * (w ⬝ᵥ w) = (w ⬝ᵥ w) ^ 2 := by ring
      _ ≤ (w ⬝ᵥ (M *ᵥ w)) * (v ⬝ᵥ (M *ᵥ v)) := hcs
      _ ≤ (ρ * (w ⬝ᵥ w)) * (ρ * (v ⬝ᵥ v)) :=
          mul_le_mul (hle w) (hle v) (hpos v) (mul_nonneg hρ hw0)
      _ = (w ⬝ᵥ w) * (ρ ^ 2 * (v ⬝ᵥ v)) := by ring
  rcases eq_or_lt_of_le hw0 with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left h1 h0

/-- Potencias de una contracción. -/
theorem fa_contrae_pow [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : ∀ w, 0 ≤ w ⬝ᵥ (M *ᵥ w)) (hle : ∀ w, w ⬝ᵥ (M *ᵥ w) ≤ ρ * (w ⬝ᵥ w)) (s : ℕ)
    (v : ι → ℝ) : ((M ^ s) *ᵥ v) ⬝ᵥ ((M ^ s) *ᵥ v) ≤ (ρ ^ 2) ^ s * (v ⬝ᵥ v) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', ← mulVec_mulVec]
    calc (M *ᵥ (M ^ s *ᵥ v)) ⬝ᵥ (M *ᵥ (M ^ s *ᵥ v)) ≤ ρ ^ 2 * ((M ^ s *ᵥ v) ⬝ᵥ (M ^ s *ᵥ v)) :=
          fa_contrae hM hρ hpos hle _
      _ ≤ ρ ^ 2 * ((ρ ^ 2) ^ s * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (ρ ^ 2) ^ (s + 1) * (v ⬝ᵥ v) := by ring

/-- La inversa de una forma con brecha c₀ tiene norma a lo sumo 1/c₀. -/
theorem fa_inversa [DecidableEq ι] {K G : Matrix ι ι ℝ} (hKG : K * G = 1) {c₀ : ℝ} (hc : 0 < c₀)
    (hlow : ∀ w, c₀ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (K *ᵥ w)) (v : ι → ℝ) :
    c₀ ^ 2 * ((G *ᵥ v) ⬝ᵥ (G *ᵥ v)) ≤ v ⬝ᵥ v := by
  set w := G *ᵥ v with hw
  have hKw : K *ᵥ w = v := by rw [hw, mulVec_mulVec, hKG, one_mulVec]
  have h1 := hlow w
  rw [hKw] at h1
  have hcs := fa_cs w v
  have hw0 := fa_dot_nonneg w
  have hv0 := fa_dot_nonneg v
  have h2 : (c₀ * (w ⬝ᵥ w)) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) :=
    le_trans (pow_le_pow_left₀ (mul_nonneg hc.le hw0) h1 2) hcs
  rcases eq_or_lt_of_le hw0 with h0 | h0
  · rw [← h0, mul_zero]
    exact hv0
  · have h3 : (w ⬝ᵥ w) * (c₀ ^ 2 * (w ⬝ᵥ w)) ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by nlinarith
    exact le_of_mul_le_mul_left h3 h0

/-- Una entrada de H N H como producto escalar de una fila y una columna. -/
theorem fa_entrada_HNH (H N : Matrix ι ι ℝ) (a b : ι) :
    (H * N * H) a b = (fun c => H a c) ⬝ᵥ (N *ᵥ fun c => H c b) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, mulVec, Matrix.mul_apply]

/-- La norma de una fila: a lo sumo A²/n si las filas suman a lo sumo A y las entradas a lo sumo A/n. -/
theorem fa_fila {H : Matrix ι ι ℝ} {A m : ℝ} (a : ι) (hrow : ∑ c, |H a c| ≤ A)
    (hent : ∀ c, |H a c| ≤ m) : (fun c => H a c) ⬝ᵥ (fun c => H a c) ≤ m * A := by
  have hm : 0 ≤ m := le_trans (abs_nonneg _) (hent a)
  simp only [dotProduct]
  calc ∑ c, H a c * H a c = ∑ c, |H a c| * |H a c| := by
        exact sum_congr rfl fun c _ => (abs_mul_abs_self _).symm
    _ ≤ ∑ c, m * |H a c| := sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hent c) (abs_nonneg _)
    _ = m * ∑ c, |H a c| := by rw [mul_sum]
    _ ≤ m * A := mul_le_mul_of_nonneg_left hrow hm

end Generico

/-! ## Sumas sobre las líneas físicas -/

theorem fa_mem_todas {n : ℕ} {l : Fam × ℤ} : l ∈ todasFis n ↔ l.2 ∈ lineasFis n l.1 := by
  unfold todasFis
  simp only [mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨F, b, hb, rfl⟩
    exact hb
  · intro h
    exact ⟨l.1, l.2, h, rfl⟩

theorem fa_lineaC_mem (n : ℕ) (F : Fam) (e : Fin n × Fin n) : lineaC n F e ∈ todasFis n := by
  rw [fa_mem_todas]
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  cases F <;> simp [lineaC, lineasFis, idx] <;> omega

theorem fa_sum_todas (n : ℕ) {M : Type*} [AddCommMonoid M] (f : Fam × ℤ → M) :
    ∑ l ∈ todasFis n, f l = ∑ F, ∑ b ∈ lineasFis n F, f (F, b) := by
  unfold todasFis
  rw [sum_biUnion (fa_disj n)]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_image]
  intro b _ b' _ h
  exact Prod.mk_right_injective F h

theorem fa_estrella (n : ℕ) (e : Fin n × Fin n) (g : Fam × ℤ → ℝ) :
    ∑ l ∈ todasFis n, delta l (lineaC n l.1 e) * g l = ∑ F, g (lineaC n F e) := by
  rw [fa_sum_todas]
  refine sum_congr rfl fun F _ => ?_
  have hm := fa_lineaC_mem n F e
  rw [fa_mem_todas] at hm
  simp only [delta, lineaC, Prod.mk.injEq, true_and, ite_mul, one_mul, zero_mul] at hm ⊢
  rw [sum_ite_eq', if_pos hm]

/-- La masa de la línea de índice b de la familia F. -/
noncomputable def fa_masa (n : ℕ) (x : Fin n → Fin n → ℝ) (F : Fam) (b : ℤ) : ℝ :=
  ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = b), x e.1 e.2

theorem fa_fibras (n : ℕ) (x : Fin n → Fin n → ℝ) (F : Fam) (g : Fam × ℤ → ℝ) :
    ∑ e : Fin n × Fin n, x e.1 e.2 * g (lineaC n F e) =
      ∑ b ∈ lineasFis n F, fa_masa n x F b * g (F, b) := by
  have hmap : ∀ e ∈ (univ : Finset (Fin n × Fin n)), idx F (e.1 : ℤ) (e.2 : ℤ) ∈ lineasFis n F := by
    intro e _
    have := fa_lineaC_mem n F e
    rw [fa_mem_todas] at this
    exact this
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun b _ => ?_
  rw [fa_masa, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [(mem_filter.mp he).2.symm]
  rfl

/-- Extensión por cero de un vector en las líneas físicas. -/
noncomputable def fa_ext {n : ℕ} (z : LinFis n → ℝ) (l : Fam × ℤ) : ℝ :=
  if h : l ∈ todasFis n then z ⟨l, h⟩ else 0

theorem fa_ext_coe {n : ℕ} (z : LinFis n → ℝ) (a : LinFis n) : fa_ext z a.1 = z a := by
  simp [fa_ext, a.2]

theorem fa_forma_lineas (n : ℕ) (x : Fin n → Fin n → ℝ) (z : LinFis n → ℝ) :
    ∑ a, ∑ b, z a * (1 + matH n x) a b * z b =
      ∑ l ∈ todasFis n, ∑ l' ∈ todasFis n,
        fa_ext z l * (delta l l' + HFis n x l l') * fa_ext z l' := by
  rw [← sum_coe_sort (todasFis n)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_coe_sort (todasFis n)]
  refine sum_congr rfl fun b _ => ?_
  rw [fa_ext_coe, fa_ext_coe]
  congr 2
  simp only [Matrix.add_apply, Matrix.one_apply, matH, Matrix.of_apply, delta, Subtype.ext_iff]

/-! ## Cotas discretas de B.6 -/

theorem fa_cruce_simetrico (n : ℕ) (x : Fin n → Fin n → ℝ) (l l' : Fam × ℤ) :
    cruceFis n x l l' = cruceFis n x l' l := by
  unfold cruceFis
  by_cases h : l.1 = l'.1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]
    exact sum_congr rfl fun e _ => by ring

theorem fa_matH_simetrica (n : ℕ) (x : Fin n → Fin n → ℝ) : (matH n x)ᵀ = matH n x := by
  ext a b
  simp only [transpose_apply, matH, of_apply, HFis, proyFis]
  rw [fa_cruce_simetrico]
  ring

theorem fa_raiz {e B : ℝ} (hB : 0 ≤ B) (h : e ^ 2 ≤ B ^ 2) : |e| ≤ B := abs_le_of_sq_le_sq h hB

/-- Las cotas discretas de B.6 bajo la brecha. -/
theorem b6Cotas : LeyB6Cotas := by
  intro n x c₀ C₀ θ A hn hB hθ hθC hrow hent
  obtain ⟨hc₀, hcC, hq⟩ := hB
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set H := matH n x with hHdef
  set R := matR n x θ with hRdef
  have hHt : Hᵀ = H := fa_matH_simetrica n x
  have hKt : (1 + H)ᵀ = 1 + H := by rw [transpose_add, transpose_one, hHt]
  have hRt : Rᵀ = R := by rw [hRdef, matR, transpose_sub, transpose_one, transpose_smul, hKt]
  have hlow : ∀ w, c₀ * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((1 + H) *ᵥ w) := fun w => by
    have := (hq w).1
    rwa [fa_sq_dot, fa_forma_dot] at this
  have hup : ∀ w, w ⬝ᵥ ((1 + H) *ᵥ w) ≤ C₀ * (w ⬝ᵥ w) := fun w => by
    have := (hq w).2
    rwa [fa_sq_dot, fa_forma_dot] at this
  have hRq : ∀ w, w ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ w - θ * (w ⬝ᵥ ((1 + H) *ᵥ w)) := by
    intro w
    rw [hRdef, matR, sub_mulVec, one_mulVec, smul_mulVec_assoc, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith
  have hρ1 : 1 - θ * c₀ < 1 := by nlinarith
  have hRpos : ∀ w, 0 ≤ w ⬝ᵥ (R *ᵥ w) := fun w => by
    rw [hRq]
    have := hup w
    have := fa_dot_nonneg w
    nlinarith
  have hRle : ∀ w, w ⬝ᵥ (R *ᵥ w) ≤ (1 - θ * c₀) * (w ⬝ᵥ w) := fun w => by
    rw [hRq]
    have := hlow w
    nlinarith
  have hdet : IsUnit (1 + H).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := hlow v
    rw [hKv, dotProduct_zero] at h1
    have h2 : v ⬝ᵥ v = 0 := le_antisymm (by nlinarith [fa_dot_nonneg v]) (fa_dot_nonneg v)
    apply hv
    funext a
    have h3 := (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).mp
      (by rw [fa_sq_dot]; exact h2) a (mem_univ a)
    simpa using h3
  have hfila : ∀ a, (fun c => H a c) ⬝ᵥ (fun c => H a c) ≤ A / n * A := fun a =>
    fa_fila a (hrow a) (fun c => hent a c)
  have hcol : ∀ b, (fun c => H c b) ⬝ᵥ (fun c => H c b) ≤ A / n * A := by
    intro b
    have e : (fun c => H c b) = fun c => H b c := by
      funext c
      rw [← transpose_apply H b c, hHt]
    rw [e]
    exact hfila b
  have hAn : 0 ≤ A / n := by
    have ha : ((.R, 0) : Fam × ℤ) ∈ todasFis n := by
      rw [fa_mem_todas]
      simp [lineasFis, hn]
    exact le_trans (abs_nonneg _) (hent ⟨_, ha⟩ ⟨_, ha⟩)
  have hA : 0 ≤ A := by
    have := mul_nonneg hAn hn'.le
    rwa [div_mul_cancel₀ _ hn'.ne'] at this
  -- la cota de una entrada a partir de las normas
  have hent2 : ∀ (u w : LinFis n → ℝ) (t : ℝ), 0 ≤ t → u ⬝ᵥ u ≤ A / n * A →
      w ⬝ᵥ w ≤ t ^ 2 * (A / n * A) → |(n : ℝ) * (u ⬝ᵥ w)| ≤ A ^ 2 * t := by
    intro u w t ht hu hw
    apply fa_raiz (by positivity)
    have hcs := fa_cs u w
    have hu0 := fa_dot_nonneg u
    have hw0 := fa_dot_nonneg w
    have : (u ⬝ᵥ u) * (w ⬝ᵥ w) ≤ (A / n * A) * (t ^ 2 * (A / n * A)) :=
      mul_le_mul hu hw hw0 (by positivity)
    calc ((n : ℝ) * (u ⬝ᵥ w)) ^ 2 = (n : ℝ) ^ 2 * (u ⬝ᵥ w) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 * ((A / n * A) * (t ^ 2 * (A / n * A))) :=
          mul_le_mul_of_nonneg_left (hcs.trans this) (by positivity)
      _ = (A ^ 2 * t) ^ 2 := by field_simp; ring
  have hpot : ∀ (s : ℕ) (v : LinFis n → ℝ),
      ((R ^ s) *ᵥ v) ⬝ᵥ ((R ^ s) *ᵥ v) ≤ ((1 - θ * c₀) ^ s) ^ 2 * (v ⬝ᵥ v) := by
    intro s v
    have := fa_contrae_pow hRt hρ0 hRpos hRle s v
    rwa [← pow_mul, mul_comm 2 s, pow_mul] at this
  have hG : ∀ v : LinFis n → ℝ, ((1 + H)⁻¹ *ᵥ v) ⬝ᵥ ((1 + H)⁻¹ *ᵥ v) ≤ (1 / c₀) ^ 2 * (v ⬝ᵥ v) := by
    intro v
    have := fa_inversa (mul_nonsing_inv _ hdet) hc₀ hlow v
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hserie : ∀ (s : ℕ) (a b : LinFis n),
      |(n : ℝ) * (H * R ^ s * H) a b| ≤ A ^ 2 * (1 - θ * c₀) ^ s := by
    intro s a b
    rw [fa_entrada_HNH]
    apply hent2 _ _ _ (pow_nonneg hρ0 s) (hfila a)
    exact (hpot s _).trans (mul_le_mul_of_nonneg_left (hcol b) (sq_nonneg _))
  have hresto : ∀ (S : ℕ) (a b : LinFis n),
      |(n : ℝ) * (H * R ^ S * (1 + H)⁻¹ * H) a b| ≤ A ^ 2 * (1 - θ * c₀) ^ S / c₀ := by
    intro S a b
    rw [Matrix.mul_assoc H (R ^ S), fa_entrada_HNH, ← mulVec_mulVec, mul_div_assoc]
    apply hent2 _ _ _ (div_nonneg (pow_nonneg hρ0 S) hc₀.le) (hfila a)
    calc (R ^ S *ᵥ ((1 + H)⁻¹ *ᵥ fun c => H c b)) ⬝ᵥ (R ^ S *ᵥ ((1 + H)⁻¹ *ᵥ fun c => H c b))
        ≤ ((1 - θ * c₀) ^ S) ^ 2 * (((1 + H)⁻¹ *ᵥ fun c => H c b) ⬝ᵥ ((1 + H)⁻¹ *ᵥ fun c => H c b)) :=
          hpot S _
      _ ≤ ((1 - θ * c₀) ^ S) ^ 2 * ((1 / c₀) ^ 2 * (A / n * A)) :=
          mul_le_mul_of_nonneg_left ((hG _).trans (mul_le_mul_of_nonneg_left (hcol b) (sq_nonneg _)))
            (sq_nonneg _)
      _ = ((1 - θ * c₀) ^ S / c₀) ^ 2 * (A / n * A) := by ring
  refine ⟨hdet, hserie, hresto, ?_⟩
  intro l l'
  have hrel : ∀ S, campoTrunc n x θ S l l' = campoFis n x l l' +
      nucleoDe (H * R ^ S * (1 + H)⁻¹ * H) l l' := by
    intro S
    have e := b6Resto n x θ S hdet
    unfold campoTrunc campoFis nucleoDe
    split_ifs with h
    · rw [e]
      simp only [sub_apply]
      ring
    · ring
  simp only [hrel]
  have hlim : Tendsto (fun S => nucleoDe (H * R ^ S * (1 + H)⁻¹ * H) l l') atTop (𝓝 0) := by
    have hb : Tendsto (fun S : ℕ => A ^ 2 / c₀ / n * (1 - θ * c₀) ^ S) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (A ^ 2 / c₀ / n)
      rwa [mul_zero] at this
    refine squeeze_zero_norm (fun S => ?_) hb
    rw [Real.norm_eq_abs]
    unfold nucleoDe
    split_ifs with h
    · have := hresto S ⟨l, h.1⟩ ⟨l', h.2⟩
      rw [abs_mul, abs_of_pos hn'] at this
      rw [show A ^ 2 / c₀ / ↑n * (1 - θ * c₀) ^ S = (A ^ 2 * (1 - θ * c₀) ^ S / c₀) / n by ring,
        le_div_iff₀ hn']
      linarith
    · rw [abs_zero]
      positivity
  have := (tendsto_const_nhds (x := campoFis n x l l')).add hlim
  rwa [add_zero] at this

/-! ## La forma de I + H -/

theorem fa_lineaC_fst (n : ℕ) (F : Fam) (e : Fin n × Fin n) : (lineaC n F e).1 = F := rfl

theorem fa_forma_proy (n : ℕ) (Z : Fam × ℤ → ℝ) :
    ∑ l ∈ todasFis n, ∑ l' ∈ todasFis n, Z l * proyFis n l l' * Z l' =
      (∑ l ∈ todasFis n, signoAx l.1 * Z l) ^ 2 / (2 * n) := by
  rw [sq, sum_mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l' _ => ?_
  simp only [proyFis]
  ring

theorem fa_pares (v : Fam → ℝ) :
    ∑ F, v F * ∑ G, v G * (if F = G then (0 : ℝ) else 1) = (∑ F, v F) ^ 2 - ∑ F, v F ^ 2 := by
  simp only [fa_sum_fam, reduceCtorEq, if_true, if_false]
  ring

theorem fa_forma_cruce (n : ℕ) (x : Fin n → Fin n → ℝ) (Z : Fam × ℤ → ℝ) :
    ∑ l ∈ todasFis n, ∑ l' ∈ todasFis n, Z l * cruceFis n x l l' * Z l' =
      ∑ e : Fin n × Fin n, x e.1 e.2 *
        ((∑ F, Z (lineaC n F e)) ^ 2 - ∑ F, Z (lineaC n F e) ^ 2) := by
  have h1 : ∀ l l', Z l * cruceFis n x l l' * Z l' = ∑ e : Fin n × Fin n,
      x e.1 e.2 * (delta l (lineaC n l.1 e) * (Z l * (delta l' (lineaC n l'.1 e) *
        (Z l' * (if l.1 = l'.1 then (0 : ℝ) else 1))))) := by
    intro l l'
    unfold cruceFis
    split_ifs with h
    · simp
    · rw [mul_sum, sum_mul]
      exact sum_congr rfl fun e _ => by ring
  simp only [h1]
  calc ∑ l ∈ todasFis n, ∑ l' ∈ todasFis n, ∑ e : Fin n × Fin n, x e.1 e.2 *
        (delta l (lineaC n l.1 e) * (Z l * (delta l' (lineaC n l'.1 e) *
          (Z l' * (if l.1 = l'.1 then (0 : ℝ) else 1)))))
      = ∑ l ∈ todasFis n, ∑ e : Fin n × Fin n, ∑ l' ∈ todasFis n, x e.1 e.2 *
        (delta l (lineaC n l.1 e) * (Z l * (delta l' (lineaC n l'.1 e) *
          (Z l' * (if l.1 = l'.1 then (0 : ℝ) else 1))))) :=
        sum_congr rfl fun l _ => sum_comm
    _ = ∑ e : Fin n × Fin n, ∑ l ∈ todasFis n, ∑ l' ∈ todasFis n, x e.1 e.2 *
        (delta l (lineaC n l.1 e) * (Z l * (delta l' (lineaC n l'.1 e) *
          (Z l' * (if l.1 = l'.1 then (0 : ℝ) else 1))))) := sum_comm
    _ = ∑ e : Fin n × Fin n, x e.1 e.2 * ∑ l ∈ todasFis n, delta l (lineaC n l.1 e) *
        (Z l * ∑ l' ∈ todasFis n, delta l' (lineaC n l'.1 e) *
          (Z l' * (if l.1 = l'.1 then (0 : ℝ) else 1))) := by
        refine sum_congr rfl fun e _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
    _ = ∑ e : Fin n × Fin n, x e.1 e.2 * ∑ F, Z (lineaC n F e) *
        ∑ G, Z (lineaC n G e) * (if F = G then (0 : ℝ) else 1) := by
        refine sum_congr rfl fun e _ => ?_
        congr 1
        simp only [fa_estrella, fa_lineaC_fst]
    _ = _ := by
        refine sum_congr rfl fun e _ => ?_
        rw [fa_pares]

theorem fa_forma_masa (n : ℕ) (x : Fin n → Fin n → ℝ) (Z : Fam × ℤ → ℝ) :
    ∑ e : Fin n × Fin n, x e.1 e.2 * ∑ F, Z (lineaC n F e) ^ 2 =
      ∑ l ∈ todasFis n, fa_masa n x l.1 l.2 * Z l ^ 2 := by
  rw [fa_sum_todas]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  exact fa_fibras n x F (fun l => Z l ^ 2)

/-- La forma de I + H: vacancias de las líneas, estrellas de las casillas y el proyector. -/
theorem fa_forma_H (n : ℕ) (x : Fin n → Fin n → ℝ) (z : LinFis n → ℝ) :
    ∑ a, ∑ b, z a * (1 + matH n x) a b * z b =
      ∑ l ∈ todasFis n, (1 - fa_masa n x l.1 l.2) * fa_ext z l ^ 2 +
        ∑ e : Fin n × Fin n, x e.1 e.2 * (∑ F, fa_ext z (lineaC n F e)) ^ 2 +
        (∑ l ∈ todasFis n, signoAx l.1 * fa_ext z l) ^ 2 / (2 * n) := by
  rw [fa_forma_lineas]
  set Z := fa_ext z
  have h1 : ∀ l l', Z l * (delta l l' + HFis n x l l') * Z l' =
      Z l * delta l l' * Z l' + Z l * cruceFis n x l l' * Z l' + Z l * proyFis n l l' * Z l' := by
    intro l l'
    simp only [HFis]
    ring
  simp only [h1, sum_add_distrib]
  rw [fa_forma_cruce, fa_forma_proy]
  have h2 : ∑ l ∈ todasFis n, ∑ l' ∈ todasFis n, Z l * delta l l' * Z l' =
      ∑ l ∈ todasFis n, Z l ^ 2 := by
    refine sum_congr rfl fun l hl => ?_
    simp only [delta, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    rw [sum_ite_eq, if_pos hl, sq]
  have h3 := fa_forma_masa n x Z
  rw [h2]
  simp only [mul_sub, sum_sub_distrib] at h3 ⊢
  simp only [sub_mul, one_mul, sum_sub_distrib]
  rw [h3]
  ring

theorem fa_masa_R (n : ℕ) (x : Fin n → Fin n → ℝ) (i : Fin n) :
    fa_masa n x .R ((i : ℕ) : ℤ) = ∑ j, x i j := by
  simp [fa_masa, Finset.sum_filter, Fintype.sum_prod_type, idx, Fin.val_inj]

theorem fa_masa_C (n : ℕ) (x : Fin n → Fin n → ℝ) (j : Fin n) :
    fa_masa n x .C ((j : ℕ) : ℤ) = ∑ i, x i j := by
  simp [fa_masa, Finset.sum_filter, Fintype.sum_prod_type, idx, Fin.val_inj]

theorem fa_sum_Ico (n : ℕ) (g : ℤ → ℝ) : ∑ i : Fin n, g (i : ℕ) = ∑ b ∈ Ico (0 : ℤ) n, g b := by
  refine sum_bij' (fun i _ => ((i : ℕ) : ℤ)) (fun b hb => ⟨b.toNat, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Ico] at hb
    omega
  · intro i _
    simp only [mem_Ico]
    omega
  · intro b _
    exact mem_univ _
  · intro i _
    ext
    simp
  · intro b hb
    simp only [mem_Ico] at hb
    simp only
    omega
  · intro i _
    rfl

/-! ## La brecha (B.4) -/

/-- Las masas de las líneas de una tabla física: entre 0 y 1, y a lo sumo 1 − c en las oblicuas. -/
theorem fa_masas {c K : ℝ} {n : ℕ} {P : Fin n → Fin n → ℝ} (hT : TablaFis c K n P) (l : Fam × ℤ)
    (hl : l ∈ todasFis n) :
    0 ≤ fa_masa n (fun i j => P i j / n) l.1 l.2 ∧ fa_masa n (fun i j => P i j / n) l.1 l.2 ≤ 1 ∧
      (l.1 = .D ∨ l.1 = .A → fa_masa n (fun i j => P i j / n) l.1 l.2 ≤ 1 - c) := by
  obtain ⟨hc, hP, hR, hC, hO⟩ := hT
  rw [fa_mem_todas] at hl
  have hx : ∀ i j, 0 ≤ P i j / n := fun i j => div_nonneg (hc.le.trans (hP i j).1) (Nat.cast_nonneg n)
  refine ⟨sum_nonneg fun e _ => hx _ _, ?_, fun h => hO l.1 l.2 h⟩
  obtain ⟨F, b⟩ := l
  cases F with
  | R =>
    simp only [lineasFis, mem_Ico] at hl
    have h := fa_masa_R n (fun i j => P i j / n) ⟨b.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg hl.1] at h
    simp only
    rw [h, hR]
  | C =>
    simp only [lineasFis, mem_Ico] at hl
    have h := fa_masa_C n (fun i j => P i j / n) ⟨b.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg hl.1] at h
    simp only
    rw [h, hC]
  | D => exact (hO .D b (Or.inl rfl)).trans (by linarith)
  | A => exact (hO .A b (Or.inr rfl)).trans (by linarith)

theorem fa_cuatro (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

theorem fa_sum_signo2 (n : ℕ) : ∑ l ∈ todasFis n, signoAx l.1 ^ 2 = 2 * n := by
  rw [fa_sum_todas, fa_sum_fam]
  simp only [sum_const, fa_card_lineas, signoAx, nsmul_eq_mul]
  simp
  ring

theorem fa_sum_sq_lineas {n : ℕ} (z : LinFis n → ℝ) : ∑ a, z a ^ 2 = ∑ l ∈ todasFis n, fa_ext z l ^ 2 := by
  rw [← sum_coe_sort (todasFis n)]
  exact sum_congr rfl fun a _ => by rw [fa_ext_coe]

/-- La cota clave de los ejes. -/
theorem fa_clave {c X Y A B m : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hm : 0 < m) (hA : A ^ 2 ≤ m * X)
    (hB : B ^ 2 ≤ m * Y) :
    c / 2 * (X + Y) ≤ c / m * (m * X + m * Y + 2 * A * B) + (A - B) ^ 2 / (2 * m) := by
  have h1 : c * A ^ 2 ≤ c * (m * X) := mul_le_mul_of_nonneg_left hA hc.le
  have h2 : c * B ^ 2 ≤ c * (m * Y) := mul_le_mul_of_nonneg_left hB hc.le
  have h3 : 0 ≤ (1 - c / 2) * (A - B) ^ 2 + 3 * c / 2 * (A + B) ^ 2 := by
    have : 0 ≤ 1 - c / 2 := by linarith
    positivity
  have key : 0 ≤ 4 * c * A * B + (A - B) ^ 2 + c * m * (X + Y) := by nlinarith
  have e : c / m * (m * X + m * Y + 2 * A * B) + (A - B) ^ 2 / (2 * m) - c / 2 * (X + Y) =
      (4 * c * A * B + (A - B) ^ 2 + c * m * (X + Y)) / (2 * m) := by
    field_simp
    ring
  have : 0 ≤ (4 * c * A * B + (A - B) ^ 2 + c * m * (X + Y)) / (2 * m) := by positivity
  linarith

/-! ### Piezas de la brecha -/

section Piezas

variable {n : ℕ} (Z : Fam × ℤ → ℝ)

/-- Las oblicuas. -/
noncomputable def fa_ob (n : ℕ) (Z : Fam × ℤ → ℝ) : ℝ :=
  ∑ t ∈ lineasFis n .D, Z (.D, t) ^ 2 + ∑ t ∈ lineasFis n .A, Z (.A, t) ^ 2

theorem fa_ob_nonneg : 0 ≤ fa_ob n Z :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem fa_P1 : ∑ l ∈ todasFis n, Z l ^ 2 =
    ∑ i : Fin n, Z (.R, (i : ℕ)) ^ 2 + ∑ j : Fin n, Z (.C, (j : ℕ)) ^ 2 + fa_ob n Z := by
  rw [fa_sum_todas, fa_sum_fam, fa_ob]
  simp only [lineasFis]
  rw [← fa_sum_Ico n (fun t => Z (.R, t) ^ 2), ← fa_sum_Ico n (fun t => Z (.C, t) ^ 2)]
  ring

theorem fa_P2 : ∑ l ∈ todasFis n, signoAx l.1 * Z l =
    ∑ i : Fin n, Z (.R, (i : ℕ)) - ∑ j : Fin n, Z (.C, (j : ℕ)) := by
  rw [fa_sum_todas, fa_sum_fam]
  simp only [signoAx, lineasFis, one_mul, neg_one_mul, zero_mul, sum_const_zero, add_zero,
    sum_neg_distrib]
  rw [← fa_sum_Ico n (fun t => Z (.R, t)), ← fa_sum_Ico n (fun t => Z (.C, t))]
  ring

theorem fa_P3 {c K : ℝ} {P : Fin n → Fin n → ℝ} (hT : TablaFis c K n P) :
    c * fa_ob n Z ≤ ∑ l ∈ todasFis n, (1 - fa_masa n (fun i j => P i j / n) l.1 l.2) * Z l ^ 2 := by
  have hm := fa_masas hT
  rw [fa_sum_todas, fa_sum_fam, fa_ob, mul_add, mul_sum, mul_sum]
  have hax : ∀ F, 0 ≤ ∑ t ∈ lineasFis n F, (1 - fa_masa n (fun i j => P i j / n) F t) * Z (F, t) ^ 2 := by
    intro F
    refine sum_nonneg fun t ht => mul_nonneg ?_ (sq_nonneg _)
    have := (hm (F, t) (fa_mem_todas.mpr ht)).2.1
    linarith
  have hob : ∀ F, F = Fam.D ∨ F = Fam.A →
      ∑ t ∈ lineasFis n F, c * Z (F, t) ^ 2 ≤
        ∑ t ∈ lineasFis n F, (1 - fa_masa n (fun i j => P i j / n) F t) * Z (F, t) ^ 2 := by
    intro F hF
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := (hm (F, t) (fa_mem_todas.mpr ht)).2.2 hF
    linarith
  have h1 := hax .R
  have h2 := hax .C
  have h3 := hob .D (Or.inl rfl)
  have h4 := hob .A (Or.inr rfl)
  linarith

theorem fa_estrella_ejes (e : Fin n × Fin n) : ∑ F, Z (lineaC n F e) =
    (Z (lineaC n .R e) + Z (lineaC n .C e)) + (Z (lineaC n .D e) + Z (lineaC n .A e)) := by
  rw [fa_sum_fam]
  ring

theorem fa_To {x : Fin n → Fin n → ℝ} (hx0 : ∀ i j, 0 ≤ x i j) :
    ∑ e : Fin n × Fin n, x e.1 e.2 * (Z (lineaC n .R e) + Z (lineaC n .C e)) ^ 2 ≤
      2 * ∑ e : Fin n × Fin n, x e.1 e.2 * (∑ F, Z (lineaC n F e)) ^ 2 +
        2 * ∑ e : Fin n × Fin n, x e.1 e.2 * (Z (lineaC n .D e) + Z (lineaC n .A e)) ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [fa_estrella_ejes]
  have h := mul_nonneg (hx0 e.1 e.2)
    (sq_nonneg ((Z (lineaC n .R e) + Z (lineaC n .C e)) + 2 * (Z (lineaC n .D e) + Z (lineaC n .A e))))
  set u := Z (lineaC n .R e) + Z (lineaC n .C e)
  set v := Z (lineaC n .D e) + Z (lineaC n .A e)
  nlinarith

theorem fa_o2 {c K : ℝ} {P : Fin n → Fin n → ℝ} (hT : TablaFis c K n P) :
    ∑ e : Fin n × Fin n, (fun i j => P i j / n) e.1 e.2 * (Z (lineaC n .D e) + Z (lineaC n .A e)) ^ 2 ≤
      2 * fa_ob n Z := by
  have hm := fa_masas hT
  have hx0 : ∀ i j, 0 ≤ P i j / n := fun i j =>
    div_nonneg (hT.1.le.trans (hT.2.1 i j).1) (Nat.cast_nonneg n)
  have hD := fa_fibras n (fun i j => P i j / n) .D (fun l => Z l ^ 2)
  have hA' := fa_fibras n (fun i j => P i j / n) .A (fun l => Z l ^ 2)
  have hle : ∀ F, ∑ s ∈ lineasFis n F, fa_masa n (fun i j => P i j / n) F s * Z (F, s) ^ 2 ≤
      ∑ s ∈ lineasFis n F, Z (F, s) ^ 2 := by
    intro F
    refine sum_le_sum fun s hs => ?_
    have h := hm (F, s) (fa_mem_todas.mpr hs)
    have := sq_nonneg (Z (F, s))
    nlinarith [h.1, h.2.1]
  calc ∑ e : Fin n × Fin n, (fun i j => P i j / n) e.1 e.2 * (Z (lineaC n .D e) + Z (lineaC n .A e)) ^ 2
      ≤ ∑ e : Fin n × Fin n, (2 * ((fun i j => P i j / n) e.1 e.2 * Z (lineaC n .D e) ^ 2) +
          2 * ((fun i j => P i j / n) e.1 e.2 * Z (lineaC n .A e) ^ 2)) := by
        refine sum_le_sum fun e _ => ?_
        have h := mul_nonneg (hx0 e.1 e.2) (sq_nonneg (Z (lineaC n .D e) - Z (lineaC n .A e)))
        simp only at h ⊢
        nlinarith
    _ = 2 * ∑ s ∈ lineasFis n .D, fa_masa n (fun i j => P i j / n) .D s * Z (.D, s) ^ 2 +
          2 * ∑ s ∈ lineasFis n .A, fa_masa n (fun i j => P i j / n) .A s * Z (.A, s) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hD, hA']
    _ ≤ 2 * fa_ob n Z := by
        rw [fa_ob]
        have := hle .D
        have := hle .A
        linarith

theorem fa_Tc {c : ℝ} {x : Fin n → Fin n → ℝ} (hxc : ∀ i j, c / n ≤ x i j) :
    c / n * (n * ∑ i : Fin n, Z (.R, (i : ℕ)) ^ 2 + n * ∑ j : Fin n, Z (.C, (j : ℕ)) ^ 2 +
        2 * (∑ i : Fin n, Z (.R, (i : ℕ))) * ∑ j : Fin n, Z (.C, (j : ℕ))) ≤
      ∑ e : Fin n × Fin n, x e.1 e.2 * (Z (lineaC n .R e) + Z (lineaC n .C e)) ^ 2 := by
  have hsum : ∑ e : Fin n × Fin n, (Z (lineaC n .R e) + Z (lineaC n .C e)) ^ 2 =
      n * ∑ i : Fin n, Z (.R, (i : ℕ)) ^ 2 + n * ∑ j : Fin n, Z (.C, (j : ℕ)) ^ 2 +
        2 * (∑ i : Fin n, Z (.R, (i : ℕ))) * ∑ j : Fin n, Z (.C, (j : ℕ)) := by
    rw [Fintype.sum_prod_type]
    simp only [lineaC, idx, add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sum, sum_mul]
    rw [add_right_comm, sum_comm (s := (univ : Finset (Fin n))) (t := univ)
      (f := fun (x y : Fin n) => 2 * Z (.R, ((x : ℕ) : ℤ)) * Z (.C, ((y : ℕ) : ℤ)))]
  rw [← hsum, mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hxc _ _) (sq_nonneg _)

end Piezas

/-- La combinación final de la cota inferior. -/
theorem fa_inferior {c m X Y A B Ob Q1 S1 T1 OO : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hm : 0 < m)
    (hOb : 0 ≤ Ob) (hS1 : 0 ≤ S1) (hP3 : c * Ob ≤ Q1) (hTo : T1 ≤ 2 * S1 + 2 * OO) (ho2 : OO ≤ 2 * Ob)
    (hTc : c / m * (m * X + m * Y + 2 * A * B) ≤ T1) (hA : A ^ 2 ≤ m * X) (hB : B ^ 2 ≤ m * Y) :
    c ^ 2 / 16 * (X + Y + Ob) ≤ Q1 + S1 + (A - B) ^ 2 / (2 * m) := by
  have hk := fa_clave hc hc1 hm hA hB
  have hEt : 0 ≤ (A - B) ^ 2 / (2 * m) := by positivity
  have hk2 : c / 2 * (X + Y) ≤ 2 * S1 + 4 * Ob + (A - B) ^ 2 / (2 * m) := by linarith
  have h2 : c / 8 * (c / 2 * (X + Y)) ≤ c / 8 * (2 * S1 + 4 * Ob + (A - B) ^ 2 / (2 * m)) :=
    mul_le_mul_of_nonneg_left hk2 (by positivity)
  have h3 : c / 8 * (2 * S1 + 4 * Ob + (A - B) ^ 2 / (2 * m)) ≤ S1 + c / 2 * Ob + (A - B) ^ 2 / (2 * m) := by
    have : c / 4 * S1 ≤ S1 := by nlinarith
    have : c / 8 * ((A - B) ^ 2 / (2 * m)) ≤ (A - B) ^ 2 / (2 * m) := by nlinarith
    nlinarith
  have h4 : c ^ 2 / 16 * Ob ≤ c / 2 * Ob := by
    have : c ^ 2 / 16 ≤ c / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hOb
  have e : c ^ 2 / 16 * (X + Y + Ob) = c / 8 * (c / 2 * (X + Y)) + c ^ 2 / 16 * Ob := by ring
  linarith

/-- La brecha (B.4) en el tablero físico, con C₀ = 5 y c₀ = c²/16. -/
theorem brechaFis : LeyBrechaFis := by
  intro c K
  by_cases hc1 : 0 < c ∧ c ≤ 1
  swap
  · refine ⟨1, one_pos, fun n P hn hT => ?_⟩
    exfalso
    apply hc1
    refine ⟨hT.1, ?_⟩
    have hrow := hT.2.2.1 ⟨0, hn⟩
    have hP := hT.2.1
    have h : ∑ j : Fin n, c / n ≤ ∑ j, P ⟨0, hn⟩ j / n :=
      sum_le_sum fun j _ => div_le_div_of_nonneg_right (hP _ j).1 (Nat.cast_nonneg n)
    rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] at h
    exact h
  obtain ⟨hc, hc1⟩ := hc1
  refine ⟨c ^ 2 / 16, by positivity, fun n P hn hT => ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨by positivity, by nlinarith, fun z => ?_⟩
  have hx0 : ∀ i j, 0 ≤ P i j / n := fun i j =>
    div_nonneg (hT.1.le.trans (hT.2.1 i j).1) (Nat.cast_nonneg n)
  have hxc : ∀ i j, c / n ≤ P i j / n := fun i j => div_le_div_of_nonneg_right (hT.2.1 i j).1 hn'.le
  have hm := fa_masas hT
  rw [fa_forma_H, fa_sum_sq_lineas]
  have hS10 : 0 ≤ ∑ e : Fin n × Fin n, (fun i j => P i j / n) e.1 e.2 *
      (∑ F, fa_ext z (lineaC n F e)) ^ 2 :=
    sum_nonneg fun e _ => mul_nonneg (hx0 _ _) (sq_nonneg _)
  constructor
  · have hCSA : (∑ i : Fin n, fa_ext z (.R, (i : ℕ))) ^ 2 ≤ n * ∑ i : Fin n, fa_ext z (.R, (i : ℕ)) ^ 2 := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => fa_ext z (.R, (i : ℕ)))
      simpa using this
    have hCSB : (∑ j : Fin n, fa_ext z (.C, (j : ℕ))) ^ 2 ≤ n * ∑ j : Fin n, fa_ext z (.C, (j : ℕ)) ^ 2 := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun j => fa_ext z (.C, (j : ℕ)))
      simpa using this
    rw [fa_P1, fa_P2]
    exact fa_inferior hc hc1 hn' (fa_ob_nonneg _) hS10 (fa_P3 _ hT) (fa_To _ hx0) (fa_o2 _ hT)
      (fa_Tc _ hxc) hCSA hCSB
  · set Z := fa_ext z with hZ
    have hS1le : ∑ e : Fin n × Fin n, (fun i j => P i j / n) e.1 e.2 * (∑ F, Z (lineaC n F e)) ^ 2 ≤
        4 * ∑ l ∈ todasFis n, fa_masa n (fun i j => P i j / n) l.1 l.2 * Z l ^ 2 := by
      rw [← fa_forma_masa, mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [fa_sum_fam, fa_sum_fam]
      have h4 := mul_le_mul_of_nonneg_left
        (fa_cuatro (Z (lineaC n .R e)) (Z (lineaC n .C e)) (Z (lineaC n .D e)) (Z (lineaC n .A e)))
        (hx0 e.1 e.2)
      simp only at h4 ⊢
      linarith
    have hEtle : (∑ l ∈ todasFis n, signoAx l.1 * Z l) ^ 2 / (2 * n) ≤ ∑ l ∈ todasFis n, Z l ^ 2 := by
      have hcs := sum_mul_sq_le_sq_mul_sq (todasFis n) (fun l => signoAx l.1) Z
      rw [fa_sum_signo2] at hcs
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hfin : ∑ l ∈ todasFis n, (1 - fa_masa n (fun i j => P i j / n) l.1 l.2) * Z l ^ 2 +
        4 * ∑ l ∈ todasFis n, fa_masa n (fun i j => P i j / n) l.1 l.2 * Z l ^ 2 +
        ∑ l ∈ todasFis n, Z l ^ 2 ≤ 5 * ∑ l ∈ todasFis n, Z l ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun l hl => ?_
      have h := hm l hl
      have := sq_nonneg (Z l)
      nlinarith [h.2.1]
    linarith

/-! ## Filas y entradas de H -/

theorem fa_corte_unico {n : ℕ} {F G : Fam} (hFG : F ≠ G) {e e' : Fin n × Fin n}
    (h1 : idx F (e.1 : ℤ) (e.2 : ℤ) = idx F (e'.1 : ℤ) (e'.2 : ℤ))
    (h2 : idx G (e.1 : ℤ) (e.2 : ℤ) = idx G (e'.1 : ℤ) (e'.2 : ℤ)) : e = e' := by
  have h : ((e.1 : ℕ) : ℤ) = e'.1 ∧ ((e.2 : ℕ) : ℤ) = e'.2 := by
    cases F <;> cases G <;> simp only [idx] at h1 h2 <;> first | exact absurd rfl hFG | omega
  obtain ⟨ha, hb⟩ := h
  exact Prod.ext (Fin.ext (by exact_mod_cast ha)) (Fin.ext (by exact_mod_cast hb))

theorem fa_cruce_cota {n : ℕ} {x : Fin n → Fin n → ℝ} {B : ℝ} (hB : 0 ≤ B) (hx0 : ∀ i j, 0 ≤ x i j)
    (hxB : ∀ i j, x i j ≤ B) (l l' : Fam × ℤ) : 0 ≤ cruceFis n x l l' ∧ cruceFis n x l l' ≤ B := by
  unfold cruceFis
  split_ifs with h
  · exact ⟨le_rfl, hB⟩
  · have e : ∀ e : Fin n × Fin n, x e.1 e.2 * delta l (lineaC n l.1 e) * delta l' (lineaC n l'.1 e) =
        if l = lineaC n l.1 e ∧ l' = lineaC n l'.1 e then x e.1 e.2 else 0 := by
      intro e
      unfold delta
      by_cases h1 : l = lineaC n l.1 e <;> by_cases h2 : l' = lineaC n l'.1 e
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
        ring
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1)]
        ring
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]
        ring
    simp only [e]
    rw [← sum_filter]
    refine ⟨sum_nonneg fun e _ => hx0 _ _, ?_⟩
    have hcard : (univ.filter fun e : Fin n × Fin n => l = lineaC n l.1 e ∧ l' = lineaC n l'.1 e).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and, lineaC] at ha hb
      apply fa_corte_unico h
      · have := ha.1.symm.trans hb.1
        exact (Prod.ext_iff.mp this).2
      · have := ha.2.symm.trans hb.2
        exact (Prod.ext_iff.mp this).2
    calc ∑ e ∈ univ.filter (fun e : Fin n × Fin n => l = lineaC n l.1 e ∧ l' = lineaC n l'.1 e), x e.1 e.2
        ≤ (univ.filter fun e : Fin n × Fin n => l = lineaC n l.1 e ∧ l' = lineaC n l'.1 e).card • B :=
          sum_le_card_nsmul _ _ _ fun e _ => hxB _ _
      _ ≤ 1 • B := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
      _ = B := one_smul _ _

theorem fa_masa_delta (n : ℕ) (x : Fin n → Fin n → ℝ) (l : Fam × ℤ) :
    ∑ e : Fin n × Fin n, x e.1 e.2 * delta l (lineaC n l.1 e) = fa_masa n x l.1 l.2 := by
  unfold fa_masa
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  unfold delta lineaC
  obtain ⟨F, b⟩ := l
  by_cases h : idx F (e.1 : ℤ) (e.2 : ℤ) = b
  · simp [h]
  · have : ¬ ((F, b) = (F, idx F (e.1 : ℤ) (e.2 : ℤ))) := fun h' => h (Prod.ext_iff.mp h').2.symm
    simp [h, this]

theorem fa_tres (F : Fam) : ∑ G, (if F = G then (0 : ℝ) else 1) = 3 := by
  rw [fa_sum_fam]
  cases F <;> simp <;> norm_num

theorem fa_fila_cruce (n : ℕ) (x : Fin n → Fin n → ℝ) (l : Fam × ℤ) :
    ∑ l' ∈ todasFis n, cruceFis n x l l' = 3 * fa_masa n x l.1 l.2 := by
  have h1 : ∀ l', cruceFis n x l l' = ∑ e : Fin n × Fin n,
      x e.1 e.2 * delta l (lineaC n l.1 e) * (delta l' (lineaC n l'.1 e) *
        (if l.1 = l'.1 then (0 : ℝ) else 1)) := by
    intro l'
    unfold cruceFis
    split_ifs with h
    · simp
    · exact sum_congr rfl fun e _ => by ring
  simp only [h1]
  rw [sum_comm]
  simp only [← mul_sum]
  simp only [fa_estrella, fa_lineaC_fst, fa_tres]
  rw [← fa_masa_delta, mul_sum]
  exact sum_congr rfl fun e _ => by ring

theorem fa_signo_abs (F : Fam) : |signoAx F| ≤ 1 := by
  cases F <;> simp [signoAx]

theorem fa_sum_signo_abs (n : ℕ) : ∑ l ∈ todasFis n, |signoAx l.1| = 2 * n := by
  rw [fa_sum_todas, fa_sum_fam]
  simp only [sum_const, fa_card_lineas, signoAx, nsmul_eq_mul]
  simp
  ring

/-- Las filas de |H| suman a lo sumo 4 y las entradas valen a lo sumo (K + 1/2)/n. -/
theorem fa_cotasH {c K : ℝ} {n : ℕ} {P : Fin n → Fin n → ℝ} (hn : 0 < n) (hT : TablaFis c K n P) :
    (∀ a, ∑ b, |matH n (fun i j => P i j / n) a b| ≤ max 4 (K + 1 / 2)) ∧
      ∀ a b, |matH n (fun i j => P i j / n) a b| ≤ max 4 (K + 1 / 2) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx0 : ∀ i j, 0 ≤ P i j / n := fun i j =>
    div_nonneg (hT.1.le.trans (hT.2.1 i j).1) (Nat.cast_nonneg n)
  have hK0 : 0 ≤ K := hT.1.le.trans ((hT.2.1 ⟨0, hn⟩ ⟨0, hn⟩).1.trans (hT.2.1 ⟨0, hn⟩ ⟨0, hn⟩).2)
  have hxK : ∀ i j, P i j / n ≤ K / n := fun i j => div_le_div_of_nonneg_right (hT.2.1 i j).2 hn'.le
  have hcr := fa_cruce_cota (div_nonneg hK0 hn'.le) hx0 hxK
  have hpr : ∀ l l', |proyFis n l l'| ≤ 1 / (2 * n) := by
    intro l l'
    unfold proyFis
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := fa_signo_abs l.1
    have := fa_signo_abs l'.1
    nlinarith [abs_nonneg (signoAx l.1), abs_nonneg (signoAx l'.1)]
  constructor
  · intro a
    calc ∑ b, |matH n (fun i j => P i j / n) a b|
        ≤ ∑ b : LinFis n, (cruceFis n (fun i j => P i j / n) a.1 b.1 +
            |signoAx a.1.1| * |signoAx b.1.1| / (2 * n)) := by
          refine sum_le_sum fun b _ => ?_
          simp only [matH, of_apply, HFis]
          refine (abs_add _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (hcr _ _).1)) (le_of_eq ?_))
          unfold proyFis
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
      _ = 3 * fa_masa n (fun i j => P i j / n) a.1.1 a.1.2 + |signoAx a.1.1| := by
          rw [sum_add_distrib]
          rw [sum_coe_sort (todasFis n) (fun l => cruceFis n (fun i j => P i j / n) a.1 l),
            fa_fila_cruce]
          rw [sum_coe_sort (todasFis n) (fun l => |signoAx a.1.1| * |signoAx l.1| / (2 * n))]
          rw [← sum_div, ← mul_sum, fa_sum_signo_abs]
          field_simp
      _ ≤ max 4 (K + 1 / 2) := by
          have h1 := (fa_masas hT a.1 a.2).2.1
          have h2 := fa_signo_abs a.1.1
          have h3 : (4 : ℝ) ≤ max 4 (K + 1 / 2) := le_max_left _ _
          linarith
  · intro a b
    simp only [matH, of_apply, HFis]
    calc |cruceFis n (fun i j => P i j / n) a.1 b.1 + proyFis n a.1 b.1|
        ≤ K / n + 1 / (2 * n) := (abs_add _ _).trans (add_le_add
          (by rw [abs_of_nonneg (hcr _ _).1]; exact (hcr _ _).2) (hpr _ _))
      _ = (K + 1 / 2) / n := by field_simp; ring
      _ ≤ max 4 (K + 1 / 2) / n := div_le_div_of_nonneg_right (le_max_right _ _) hn'.le

/-! ## El campo truncado y el campo físico -/

theorem fa_card_le (n : ℕ) (F : Fam) : (lineasFis n F).card ≤ 2 * n := by
  rw [fa_card_lineas]
  split_ifs <;> omega

theorem fa_proy_cota (n : ℕ) (l l' : Fam × ℤ) (hn : 0 < n) : |proyFis n l l'| ≤ 1 / 2 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold proyFis
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := fa_signo_abs l.1
  have := fa_signo_abs l'.1
  nlinarith [abs_nonneg (signoAx l.1), abs_nonneg (signoAx l'.1)]

/-- El campo truncado, sus capas y el campo físico, con la brecha y las cotas de H. -/
theorem fa_campo_cotas {n : ℕ} {x : Fin n → Fin n → ℝ} {c₀ θ A : ℝ} (hn : 0 < n)
    (hB : BrechaFis c₀ 5 n x) (hθ : 0 < θ) (hθ5 : θ ≤ 1 / 5)
    (hrow : ∀ a, ∑ b, |matH n x a b| ≤ A) (hent : ∀ a b, |matH n x a b| ≤ A / n) :
    (∀ S l l', |campoTrunc n x θ S l l'| ≤ (1 / 2 + A + A ^ 2 / c₀) / n) ∧
    (∀ S l l', |campoTrunc n x θ (S + 1) l l' - campoTrunc n x θ S l l'| ≤
      θ * A ^ 2 * (1 - θ * c₀) ^ S / n) ∧
    (∀ l l', |campoFis n x l l'| ≤ (1 / 2 + A + A ^ 2 / c₀) / n) ∧
    (∀ l l', Tendsto (fun S => campoTrunc n x θ S l l') atTop (𝓝 (campoFis n x l l'))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc₀ := hB.1
  have hθC : θ * 5 ≤ 1 := by linarith
  obtain ⟨-, hserie, -, hlim⟩ := b6Cotas n x c₀ 5 θ A hn hB hθ hθC hrow hent
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith [hB.2.1]
  have hA : 0 ≤ A := by
    have ha : ((.R, 0) : Fam × ℤ) ∈ todasFis n := by
      rw [fa_mem_todas]
      simp [lineasFis, hn]
    have := le_trans (abs_nonneg _) (hent ⟨_, ha⟩ ⟨_, ha⟩)
    have := mul_nonneg this hn'.le
    rwa [div_mul_cancel₀ _ hn'.ne'] at this
  have hs : ∀ s a b, |(matH n x * matR n x θ ^ s * matH n x) a b| ≤ A ^ 2 * (1 - θ * c₀) ^ s / n := by
    intro s a b
    have := hserie s a b
    rw [abs_mul, abs_of_pos hn'] at this
    rw [le_div_iff₀ hn']
    linarith
  have hgeo : ∀ S, θ * ∑ s ∈ range S, (1 - θ * c₀) ^ s ≤ 1 / c₀ := by
    intro S
    have h := geom_sum_mul_neg (1 - θ * c₀) S
    rw [show (1 : ℝ) - (1 - θ * c₀) = θ * c₀ by ring] at h
    have h' : (∑ s ∈ range S, (1 - θ * c₀) ^ s) * (θ * c₀) ≤ 1 := by
      rw [h]
      linarith [pow_nonneg hρ0 S]
    rw [le_div_iff₀ hc₀]
    linarith
  have hgeo0 : ∀ S, 0 ≤ ∑ s ∈ range S, (1 - θ * c₀) ^ s := fun S => sum_nonneg fun s _ => pow_nonneg hρ0 s
  have h1 : ∀ S l l', |campoTrunc n x θ S l l'| ≤ (1 / 2 + A + A ^ 2 / c₀) / n := by
    intro S l l'
    unfold campoTrunc nucleoDe
    split_ifs with h
    · simp only [sub_apply, add_apply, smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hE : |matE n ⟨l, h.1⟩ ⟨l', h.2⟩| ≤ 1 / 2 / n := fa_proy_cota n l l' hn
      have hH : |matH n x ⟨l, h.1⟩ ⟨l', h.2⟩| ≤ A / n := hent _ _
      have hS : |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩| ≤
          A ^ 2 / n * ∑ s ∈ range S, (1 - θ * c₀) ^ s := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [mul_sum]
        exact sum_le_sum fun s _ => (hs s _ _).trans (le_of_eq (by ring))
      have hS' : θ * |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩| ≤
          A ^ 2 / n * (1 / c₀) := by
        calc θ * |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩|
            ≤ θ * (A ^ 2 / n * ∑ s ∈ range S, (1 - θ * c₀) ^ s) := mul_le_mul_of_nonneg_left hS hθ.le
          _ = A ^ 2 / n * (θ * ∑ s ∈ range S, (1 - θ * c₀) ^ s) := by ring
          _ ≤ A ^ 2 / n * (1 / c₀) := mul_le_mul_of_nonneg_left (hgeo S) (by positivity)
      calc |matE n ⟨l, h.1⟩ ⟨l', h.2⟩ + matH n x ⟨l, h.1⟩ ⟨l', h.2⟩ -
            θ * ∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩|
          ≤ |matE n ⟨l, h.1⟩ ⟨l', h.2⟩| + |matH n x ⟨l, h.1⟩ ⟨l', h.2⟩| +
            θ * |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩| := by
            refine (abs_sub _ _).trans (add_le_add (abs_add _ _) (le_of_eq ?_))
            rw [abs_mul, abs_of_pos hθ]
        _ ≤ 1 / 2 / n + A / n + A ^ 2 / n * (1 / c₀) := add_le_add (add_le_add hE hH) hS'
        _ = (1 / 2 + A + A ^ 2 / c₀) / n := by
            field_simp
            ring
    · rw [abs_zero]
      positivity
  have h2 : ∀ S l l', |campoTrunc n x θ (S + 1) l l' - campoTrunc n x θ S l l'| ≤
      θ * A ^ 2 * (1 - θ * c₀) ^ S / n := by
    intro S l l'
    unfold campoTrunc nucleoDe
    split_ifs with h
    · rw [sum_range_succ]
      simp only [sub_apply, add_apply, smul_apply, Matrix.sum_apply, smul_eq_mul]
      have e : matE n ⟨l, h.1⟩ ⟨l', h.2⟩ + matH n x ⟨l, h.1⟩ ⟨l', h.2⟩ -
            θ * (∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩ +
              (matH n x * matR n x θ ^ S * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩) -
          (matE n ⟨l, h.1⟩ ⟨l', h.2⟩ + matH n x ⟨l, h.1⟩ ⟨l', h.2⟩ -
            θ * ∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩) =
          -(θ * (matH n x * matR n x θ ^ S * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩) := by ring
      rw [e, abs_neg, abs_mul, abs_of_pos hθ]
      calc θ * |(matH n x * matR n x θ ^ S * matH n x) ⟨l, h.1⟩ ⟨l', h.2⟩|
          ≤ θ * (A ^ 2 * (1 - θ * c₀) ^ S / n) := mul_le_mul_of_nonneg_left (hs S _ _) hθ.le
        _ = θ * A ^ 2 * (1 - θ * c₀) ^ S / n := by ring
    · simp only [sub_self, abs_zero]
      positivity
  have h3 : ∀ l l', |campoFis n x l l'| ≤ (1 / 2 + A + A ^ 2 / c₀) / n := fun l l' =>
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hlim l l')) (fun S => h1 S l l')
  exact ⟨h1, h2, h3, hlim⟩

/-- La familia física es una familia acotada. -/
theorem familiaFis : LeyFamiliaFis := by
  intro c K P hT
  obtain ⟨c₀, hc₀, hBr⟩ := brechaFis c K
  set K₁ := 1 / 2 + max 4 (K + 1 / 2) + max 4 (K + 1 / 2) ^ 2 / c₀ with hK₁
  have hK' : (2 : ℝ) ≤ max 2 K₁ := le_max_left _ _
  refine ⟨max 2 K₁, by linarith, fun n hn => ⟨?_, fun F => ?_, fun l l' => ?_⟩⟩
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · have h := fa_card_le n F
    have h' : ((lineasFis n F).card : ℝ) ≤ 2 * n := by exact_mod_cast h
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨hrow, hent⟩ := fa_cotasH hn (hT n hn)
    have h := (fa_campo_cotas hn (hBr n (P n) hn (hT n hn)) (θ := 1 / 5) (by norm_num) le_rfl
      hrow hent).2.2.1 l l'
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn'.le)

/-! ## Diferencias de valores y continuidad en el campo -/

section Capas

open Diagrama

/-- El campo del tablero. -/
theorem fa_tableroDe_d (n : ℕ) (L : Fam → Finset ℤ) (P : Fin n → Fin n → ℝ)
    (d : Fam × ℤ → Fam × ℤ → ℝ) (σ : ℝ) : (tableroDe n L P d σ).d = d := rfl

/-- Una entrada es afín en el campo: constante en las identidades y ±d en los enlaces. -/
theorem fa_entrada_afin (D : Diagrama) (n : ℕ) (L : Fam → Finset ℤ) (P : Fin n → Fin n → ℝ) (σ : ℝ)
    (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) (pp : Puerto) :
    ∃ (a b : ℝ) (l₁ l₂ : Fam × ℤ), |b| ≤ 1 ∧ (D.tipo pp = .identidad → b = 0) ∧
      ∀ d, D.entrada (tableroDe n L P d σ) pos lam mu pp = a + b * d l₁ l₂ := by
  obtain ⟨L0, hL0⟩ : ∃ L0 : Puerto → Fam × ℤ, ∀ d, D.lineaP (tableroDe n L P d σ) pos lam mu = L0 :=
    ⟨D.lineaP (tableroDe n L P (fun _ _ => 0) σ) pos lam mu, fun d => rfl⟩
  rcases ht : D.tipo pp with _ | _ <;> rcases h1 : pp.esNudo <;> rcases h2 : (D.par pp).esNudo
  · exact ⟨-delta (L0 pp) (L0 (D.par pp)), 0, (.R, 0), (.R, 0), by simp, fun _ => rfl, fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, zero_mul, add_zero]⟩
  · exact ⟨delta (L0 pp) (L0 (D.par pp)), 0, (.R, 0), (.R, 0), by simp, fun _ => rfl, fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, zero_mul, add_zero]⟩
  · exact ⟨delta (L0 pp) (L0 (D.par pp)), 0, (.R, 0), (.R, 0), by simp, fun _ => rfl, fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, zero_mul, add_zero]⟩
  · exact ⟨0, 0, (.R, 0), (.R, 0), by simp, fun _ => rfl, fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, zero_mul, add_zero]⟩
  · exact ⟨0, 1, L0 pp, L0 (D.par pp), by simp, (by intro h; cases h), fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, fa_tableroDe_d, one_mul, zero_add]⟩
  · exact ⟨0, -1, L0 pp, L0 (D.par pp), by simp, (by intro h; cases h), fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, fa_tableroDe_d, neg_one_mul, zero_add]⟩
  · exact ⟨0, -1, L0 (D.par pp), L0 pp, by simp, (by intro h; cases h), fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, fa_tableroDe_d, neg_one_mul, zero_add]⟩
  · exact ⟨0, 1, L0 pp, L0 (D.par pp), by simp, (by intro h; cases h), fun d => by
      simp only [Diagrama.entrada, ht, h1, h2, hL0, fa_tableroDe_d, one_mul, zero_add]⟩

/-! ## Productos de entradas -/

theorem fa_prod_cota {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (g : α → ℝ) {B : ℝ}
    (h : ∀ i ∈ s, |g i| ≤ if p i then B else 1) : |∏ i ∈ s, g i| ≤ B ^ (s.filter p).card := by
  rw [abs_prod]
  calc ∏ i ∈ s, |g i| ≤ ∏ i ∈ s, (if p i then B else 1) :=
        prod_le_prod (fun _ _ => abs_nonneg _) h
    _ = B ^ (s.filter p).card := by rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- Diferencia de dos productos que sólo difieren en los factores marcados por p. -/
theorem fa_prod_dif {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f g : α → ℝ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (h1 : ∀ i ∈ s, ¬ p i → f i = g i ∧ |g i| ≤ 1)
    (h2 : ∀ i ∈ s, p i → |f i| ≤ B ∧ |g i| ≤ B ∧ |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ (s.filter p).card * ((s.filter p).card * δ / B) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => h1 i (mem_insert_of_mem hi)) (fun i hi => h2 i (mem_insert_of_mem hi))
    have hg : |∏ i ∈ s, g i| ≤ B ^ (s.filter p).card := by
      apply fa_prod_cota
      intro i hi
      by_cases hp : p i
      · rw [if_pos hp]
        exact (h2 i (mem_insert_of_mem hi) hp).2.1
      · rw [if_neg hp]
        exact (h1 i (mem_insert_of_mem hi) hp).2
    rw [prod_insert ha, prod_insert ha, filter_insert]
    by_cases hp : p a
    · rw [if_pos hp, card_insert_of_not_mem (fun h => ha (mem_filter.mp h).1)]
      obtain ⟨hfa, -, hd⟩ := h2 a (mem_insert_self a s) hp
      have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
          f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
      rw [e]
      calc |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i|
          ≤ |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add _ _
        _ ≤ B * (B ^ (s.filter p).card * ((s.filter p).card * δ / B)) + δ * B ^ (s.filter p).card :=
            add_le_add (mul_le_mul hfa ih' (abs_nonneg _) hB.le) (mul_le_mul hd hg (abs_nonneg _) hδ)
        _ = B ^ ((s.filter p).card + 1) * ((((s.filter p).card + 1 : ℕ) : ℝ) * δ / B) := by
            push_cast
            field_simp
            ring
    · rw [if_neg hp]
      obtain ⟨hfg, hga⟩ := h1 a (mem_insert_self a s) hp
      rw [hfg, ← mul_sub, abs_mul]
      calc |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i|
          ≤ 1 * (B ^ (s.filter p).card * ((s.filter p).card * δ / B)) :=
            mul_le_mul hga ih' (abs_nonneg _) zero_le_one
        _ = _ := one_mul _

/-- Los pares del campo de un diagrama son k. -/
theorem fa_card_campo (D : Diagrama) : (D.primeros.filter fun pp => D.tipo pp = .campo).card = D.k := by
  unfold Diagrama.k Diagrama.primeros
  rw [filter_filter]
  exact congrArg card (filter_congr fun p _ => and_comm)

/-- La diferencia de los productos de entradas con dos campos. -/
theorem fa_entradas_dif (D : Diagrama) {n : ℕ} {L : Fam → Finset ℤ} {P : Fin n → Fin n → ℝ}
    {d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ} {σ K δ : ℝ} (hKs : 0 < K / σ) (hδ : 0 ≤ δ)
    (hd₁ : ∀ l l', |d₁ l l'| ≤ K / σ) (hd₂ : ∀ l l', |d₂ l l'| ≤ K / σ)
    (hdd : ∀ l l', |d₁ l l' - d₂ l l'| ≤ δ)
    (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    |∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₁ σ) pos lam mu pp -
        ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₂ σ) pos lam mu pp| ≤
      (K / σ) ^ D.k * (D.k * δ / (K / σ)) := by
  rw [← fa_card_campo]
  apply fa_prod_dif _ _ _ _ hKs hδ
  · intro pp _ hp
    obtain ⟨a, b, l₁, l₂, -, hb, he⟩ := fa_entrada_afin D n L P σ pos lam mu pp
    have hid : D.tipo pp = .identidad := by
      cases h : D.tipo pp
      · rfl
      · exact absurd h hp
    refine ⟨by rw [he, he, hb hid]; ring, ?_⟩
    have := ct_entrada_cota D (tableroDe n L P d₂ σ) pos lam mu (K := K) hd₂ pp
    rwa [if_neg hp] at this
  · intro pp _ hp
    obtain ⟨a, b, l₁, l₂, hb1, -, he⟩ := fa_entrada_afin D n L P σ pos lam mu pp
    have h1 := ct_entrada_cota D (tableroDe n L P d₁ σ) pos lam mu (K := K) hd₁ pp
    have h2 := ct_entrada_cota D (tableroDe n L P d₂ σ) pos lam mu (K := K) hd₂ pp
    rw [if_pos hp] at h1 h2
    refine ⟨h1, h2, ?_⟩
    rw [he, he, show a + b * d₁ l₁ l₂ - (a + b * d₂ l₁ l₂) = b * (d₁ l₁ l₂ - d₂ l₁ l₂) by ring,
      abs_mul]
    calc |b| * |d₁ l₁ l₂ - d₂ l₁ l₂| ≤ 1 * δ := mul_le_mul hb1 (hdd _ _) (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ

open Classical in
/-- Cota de un término de la diferencia de dos valores. -/
theorem fa_termino_dif {D : Diagrama} (hv : D.Valido) {K : ℝ} {n : ℕ}
    {L : Fam → Finset ℤ} {P : Fin n → Fin n → ℝ} {d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ} {σ δ : ℝ}
    (hT : Acotado K (tableroDe n L P d₁ σ)) (hKs : 0 < K / σ) (hδ : 0 ≤ δ)
    (hd₂ : ∀ l l', |d₂ l l'| ≤ K / σ) (hdd : ∀ l l', |d₁ l l' - d₂ l l'| ≤ δ)
    (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    |(∏ i, (tableroDe n L P d₁ σ).x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
        D.pesoMarca (tableroDe n L P d₁ σ) *
        (∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₁ σ) pos lam mu pp -
          ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₂ σ) pos lam mu pp)| ≤
      ((K / σ) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| *
          ((K / σ) ^ D.k * (D.k * δ / (K / σ)))) *
        (if ct_S D pos then 1 else 0) * (∏ κ, if ct_N D pos κ (lam κ) then (1 : ℝ) else 0) *
        (|D.pesoMarca (tableroDe n L P d₁ σ)| *
          if ct_M D (tableroDe n L P d₁ σ) pos lam mu then 1 else 0) := by
  have hd₁ : ∀ l l', |d₁ l l'| ≤ K / σ := hT.2.2.2.2
  have hKs0 := hKs.le
  have hdif0 : 0 ≤ (K / σ) ^ D.k * (D.k * δ / (K / σ)) := by positivity
  by_cases h : ct_S D pos ∧ (∀ κ, ct_N D pos κ (lam κ)) ∧ ct_M D (tableroDe n L P d₁ σ) pos lam mu
  · obtain ⟨h1, h2, h3⟩ := h
    rw [if_pos h1, if_pos h3, prod_eq_one (fun κ _ => if_pos (h2 κ))]
    rw [abs_mul, abs_mul, abs_mul]
    have hx := ct_prod_x (tableroDe n L P d₁ σ) pos hT.2.2.2.1
    have he := fa_entradas_dif D hKs hδ hd₁ hd₂ hdd pos lam mu (L := L) (P := P)
    calc |∏ i, (tableroDe n L P d₁ σ).x (pos i).1 (pos i).2| * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| *
          |D.pesoMarca (tableroDe n L P d₁ σ)| *
          |∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₁ σ) pos lam mu pp -
            ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₂ σ) pos lam mu pp|
        ≤ (K / σ) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * |D.pesoMarca (tableroDe n L P d₁ σ)| *
          ((K / σ) ^ D.k * (D.k * δ / (K / σ))) := by
          apply mul_le_mul _ he (abs_nonneg _)
          · exact mul_nonneg (mul_nonneg (pow_nonneg hKs0 _) (abs_nonneg _)) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  · have h0 : ∀ d : Fam × ℤ → Fam × ℤ → ℝ,
        ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d σ) pos lam mu pp = 0 := by
      intro d
      simp only [not_and_or, not_forall] at h
      rcases h with h | ⟨κ, h⟩ | h
      · exact ct_cero_S hv (tableroDe n L P d σ) pos lam mu h
      · exact ct_cero_N hv (tableroDe n L P d σ) pos lam mu κ h
      · exact ct_cero_M hv (tableroDe n L P d σ) pos lam mu h
    rw [h0 d₁, h0 d₂, sub_zero, mul_zero, abs_zero]
    have hi : ∀ Q : Prop, 0 ≤ (if Q then (1 : ℝ) else 0) := fun Q => by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hKs0 _) (abs_nonneg _))
      hdif0) (hi _)) (prod_nonneg fun _ _ => hi _)) (mul_nonneg (abs_nonneg _) (hi _))

/-- La constante de `cotaValor`. -/
noncomputable def fa_cte (D : Diagrama) (K : ℝ) : ℝ :=
  1 / ((D.q.factorial : ℝ) * D.m.factorial) * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * K ^ D.q *
    K ^ D.k * K * K ^ D.f * K ^ (2 * D.q - D.rango)

open Classical in
/-- Dos campos que difieren en δ dan valores que difieren en C σ^{−j} k δ / (K/σ). -/
theorem fa_dif_valor {D : Diagrama} (hv : D.Valido) {K : ℝ} (hK : 1 ≤ K) {n : ℕ}
    {L : Fam → Finset ℤ} {P : Fin n → Fin n → ℝ} {d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ} {σ δ : ℝ}
    (hT : Acotado K (tableroDe n L P d₁ σ)) (hδ : 0 ≤ δ)
    (hd₂ : ∀ l l', |d₂ l l'| ≤ K / σ) (hdd : ∀ l l', |d₁ l l' - d₂ l l'| ≤ δ) :
    |valor (tableroDe n L P d₁ σ) D - valor (tableroDe n L P d₂ σ) D| ≤
      fa_cte D K * σ ^ (-D.coste) * (D.k * δ / (K / σ)) := by
  have hs : 0 < σ := lt_of_lt_of_le one_pos hT.1
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hKs : 0 < K / σ := div_pos (by linarith) hs
  have hKs' : 0 ≤ K * σ := mul_nonneg hK0 hs.le
  have hfac : 0 < 1 / ((D.q.factorial : ℝ) * D.m.factorial) := by positivity
  have hi : ∀ {P : Prop} {d : Decidable P}, 0 ≤ @ite ℝ P d 1 0 := fun {P d} => by
    split_ifs <;> norm_num
  have hsub : valor (tableroDe n L P d₁ σ) D - valor (tableroDe n L P d₂ σ) D =
      1 / ((D.q.factorial : ℝ) * D.m.factorial) *
      ∑ pos : Fin D.q → Fin n × Fin n, ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => L (D.fam κ)),
        ∑ mu ∈ D.lineasMarca (tableroDe n L P d₁ σ),
          (∏ i, (tableroDe n L P d₁ σ).x (pos i).1 (pos i).2) *
            (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca (tableroDe n L P d₁ σ) *
            (∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₁ σ) pos lam mu pp -
              ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₂ σ) pos lam mu pp) := by
    have e : ∀ d' : Fam × ℤ → Fam × ℤ → ℝ, valor (tableroDe n L P d' σ) D =
        1 / ((D.q.factorial : ℝ) * D.m.factorial) *
        ∑ pos : Fin D.q → Fin n × Fin n, ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => L (D.fam κ)),
          ∑ mu ∈ D.lineasMarca (tableroDe n L P d₁ σ),
            (∏ i, (tableroDe n L P d₁ σ).x (pos i).1 (pos i).2) *
              (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca (tableroDe n L P d₁ σ) *
              ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d' σ) pos lam mu pp := fun d' => rfl
    rw [e d₁, e d₂, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun pos _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun lam _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun mu _ => ?_
    rw [mul_sub]
  have key := ct_triple (univ : Finset (Fin D.q → Fin n × Fin n))
    (fun _ => Fintype.piFinset (fun κ : Fin D.m => L (D.fam κ)))
    (fun _ _ => D.lineasMarca (tableroDe n L P d₁ σ))
    (fun pos lam mu => (∏ i, (tableroDe n L P d₁ σ).x (pos i).1 (pos i).2) *
      (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca (tableroDe n L P d₁ σ) *
      (∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₁ σ) pos lam mu pp -
        ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d₂ σ) pos lam mu pp))
    (fun pos => if ct_S D pos then 1 else 0)
    (fun pos lam => ∏ κ, if ct_N D pos κ (lam κ) then (1 : ℝ) else 0)
    (fun pos lam mu => |D.pesoMarca (tableroDe n L P d₁ σ)| *
      if ct_M D (tableroDe n L P d₁ σ) pos lam mu then 1 else 0)
    ((K / σ) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * ((K / σ) ^ D.k * (D.k * δ / (K / σ))))
    ((K * σ) ^ (2 * D.q - D.rango)) ((K * σ) ^ D.f) (K * σ ^ (-(D.xb : ℤ)))
    (by positivity) (fun _ => hi) (fun _ _ => prod_nonneg fun _ _ => hi)
    (fun pos lam mu => fa_termino_dif hv hT hKs hδ hd₂ hdd pos lam mu)
    (fun pos lam => ct_suma_mu hv hK _ hT pos lam) (fun pos => ct_suma_lam D _ hT pos)
    (ct_suma_pos D _ hT) (mul_nonneg hK0 (zpow_nonneg hs.le _)) (pow_nonneg hKs' _)
  rw [hsub, abs_mul, abs_of_pos hfac]
  refine le_trans (mul_le_mul_of_nonneg_left key hfac.le) (le_of_eq ?_)
  have e1 : (K / σ) ^ D.q = K ^ D.q * σ ^ (-(D.q : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e2 : (K / σ) ^ D.k = K ^ D.k * σ ^ (-(D.k : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e3 : (K * σ) ^ D.f = K ^ D.f * σ ^ (D.f : ℤ) := by rw [mul_pow, zpow_natCast]
  have e4 : (K * σ) ^ (2 * D.q - D.rango) = K ^ (2 * D.q - D.rango) * σ ^ (2 * (D.q : ℤ) - D.rango) := by
    rw [mul_pow, ← zpow_natCast σ]
    congr 2
    have := ct_rango_le D
    push_cast [this]
    ring
  rw [e1, e2, e3, e4, ← escala D σ hs.ne', fa_cte]
  ring

/-- El valor es continuo en el campo, entrada a entrada. -/
theorem fa_valor_tendsto (D : Diagrama) (n : ℕ) (L : Fam → Finset ℤ) (P : Fin n → Fin n → ℝ) (σ : ℝ)
    (dS : ℕ → Fam × ℤ → Fam × ℤ → ℝ) (d : Fam × ℤ → Fam × ℤ → ℝ)
    (h : ∀ l l', Tendsto (fun S => dS S l l') atTop (𝓝 (d l l'))) :
    Tendsto (fun S => valor (tableroDe n L P (dS S) σ) D) atTop (𝓝 (valor (tableroDe n L P d σ) D)) := by
  have e : ∀ d' : Fam × ℤ → Fam × ℤ → ℝ, valor (tableroDe n L P d' σ) D =
      1 / ((D.q.factorial : ℝ) * D.m.factorial) *
      ∑ pos : Fin D.q → Fin n × Fin n, ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => L (D.fam κ)),
        ∑ mu ∈ D.lineasMarca (tableroDe n L P d σ),
          (∏ i, (tableroDe n L P d σ).x (pos i).1 (pos i).2) *
            (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca (tableroDe n L P d σ) *
            ∏ pp ∈ D.primeros, D.entrada (tableroDe n L P d' σ) pos lam mu pp := fun d' => rfl
  simp only [e]
  refine Tendsto.const_mul _ (tendsto_finset_sum _ fun pos _ => tendsto_finset_sum _ fun lam _ =>
    tendsto_finset_sum _ fun mu _ => Tendsto.const_mul _ (tendsto_finset_prod _ fun pp _ => ?_))
  obtain ⟨a, b, l₁, l₂, -, -, he⟩ := fa_entrada_afin D n L P σ pos lam mu pp
  simp only [he]
  exact tendsto_const_nhds.add ((h l₁ l₂).const_mul b)

/-- Las capas de la serie, acotadas desde la brecha, B.6 y sus cotas y el recuento de lem:cost. -/
theorem fa_capas (hB : LeyBrechaFis) : LeyCapasAcotadas := by
  intro c K P hT
  refine ⟨1 / 5, by norm_num, fun θ hθ hθ5 D hv hcx => ?_⟩
  obtain ⟨c₀, hc₀, hBr⟩ := hB c K
  have hc₀5 : c₀ ≤ 5 := (hBr 1 (P 1) one_pos (hT 1 one_pos)).2.1
  set A := max 4 (K + 1 / 2) with hA
  set K₁ := 1 / 2 + A + A ^ 2 / c₀ with hK₁
  set K₂ := max (max 2 K) K₁ with hK₂
  have hK₂1 : 1 ≤ K₂ := le_trans (by norm_num) (le_trans (le_max_left 2 K) (le_max_left _ _))
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith
  have hρ1 : 1 - θ * c₀ < 1 := by nlinarith
  have hcoste := (costeCeroFinal D hv hcx).1
  refine ⟨fun S => fa_cte D K₂ * (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S) / K₂), 1, ?_, ?_, ?_⟩
  · have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (fa_cte D K₂ * D.k * θ * A ^ 2 / K₂)
    convert h using 1
    funext S
    ring
  · intro S n _ hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hTn := hT n hn
    obtain ⟨hrow, hent⟩ := fa_cotasH hn hTn
    obtain ⟨h1, h2, -, -⟩ := fa_campo_cotas hn (hBr n (P n) hn hTn) hθ hθ5 hrow hent
    have hK₁₂ : K₁ / n ≤ K₂ / n := div_le_div_of_nonneg_right (le_max_right _ _) hn'.le
    have hAc : Acotado K₂ (tableroDe n (lineasFis n) (P n)
        (campoTrunc n (fun i j => P n i j / n) θ (S + 1)) n) := by
      refine ⟨?_, ?_, fun F => ?_, fun i j => ?_, fun l l' => (h1 _ l l').trans hK₁₂⟩
      · show (1 : ℝ) ≤ n
        exact_mod_cast hn
      · show (n : ℝ) ≤ K₂ * n
        nlinarith
      · show ((lineasFis n F).card : ℝ) ≤ K₂ * n
        have h' : ((lineasFis n F).card : ℝ) ≤ 2 * n := by exact_mod_cast fa_card_le n F
        have : (2 : ℝ) ≤ K₂ := le_trans (le_max_left 2 K) (le_max_left _ _)
        nlinarith
      · show |P n i j / n| ≤ K₂ / n
        have hP := hTn.2.1 i j
        rw [abs_of_nonneg (div_nonneg (hTn.1.le.trans hP.1) hn'.le)]
        exact div_le_div_of_nonneg_right (hP.2.trans (le_trans (le_max_right 2 K) (le_max_left _ _)))
          hn'.le
    have hd := fa_dif_valor hv hK₂1 hAc (by positivity) (fun l l' => (h1 S l l').trans hK₁₂)
      (fun l l' => h2 S l l')
    have hpot : (n : ℝ) ^ D.coste.toNat * (n : ℝ) ^ (-D.coste) = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hcoste, zpow_neg, mul_inv_cancel₀]
      exact zpow_ne_zero _ hn'.ne'
    show |(n : ℝ) ^ D.coste.toNat * (valor (tableroDe n (lineasFis n) (P n)
        (campoTrunc n (fun i j => P n i j / n) θ (S + 1)) n) D - valor (tableroDe n (lineasFis n) (P n)
          (campoTrunc n (fun i j => P n i j / n) θ S) n) D)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (n : ℝ) ^ D.coste.toNat * |valor (tableroDe n (lineasFis n) (P n)
          (campoTrunc n (fun i j => P n i j / n) θ (S + 1)) n) D - valor (tableroDe n (lineasFis n) (P n)
            (campoTrunc n (fun i j => P n i j / n) θ S) n) D|
        ≤ (n : ℝ) ^ D.coste.toNat * (fa_cte D K₂ * (n : ℝ) ^ (-D.coste) *
            (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S / n) / (K₂ / n))) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = fa_cte D K₂ * ((n : ℝ) ^ D.coste.toNat * (n : ℝ) ^ (-D.coste)) *
            (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S / n) / (K₂ / n)) := by ring
      _ = fa_cte D K₂ * (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S) / K₂) := by
          rw [hpot]
          field_simp
  · intro n _ hn
    have hTn := hT n hn
    obtain ⟨hrow, hent⟩ := fa_cotasH hn hTn
    obtain ⟨-, -, -, h4⟩ := fa_campo_cotas hn (hBr n (P n) hn hTn) hθ hθ5 hrow hent
    exact fa_valor_tendsto D n (lineasFis n) (P n) n _ _ h4

/-- Las capas acotadas desde la brecha, B.6 y sus cotas y el recuento de lem:cost. -/
theorem reduccionCapas : ReduccionCapas := fun _ hB _ _ => fa_capas hB

end Capas

end ReinasCoste
