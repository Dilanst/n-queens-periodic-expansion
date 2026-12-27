import ReinasCoste.FilasMeta
import ReinasCoste.Cota
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pruebas: las reducciones de L4 y el límite de las redes de casillas

Las reducciones de `FilasMeta.lean`: Tannery sobre las capas de la serie (con límite ordinario y con error
o(1/n)), la suma diádica de la mayorante, y el paso de los diagramas a 𝓑_j por las sumas finitas de lem:cost
y los productos de componentes marcadas.

Después, `LeyLimiteCasillas`: las soluciones enteras de las igualdades forman una red con base entera
(`Submodule.basisOfPid`) de rango a lo sumo d; en sus coordenadas, los índices de la escala k n se agrupan en
bloques k y + [0, k)^{d'} y sólo los bloques cerca de una pared (O(n^{d'−1}) de ellos) no entran enteros. Eso
da |w_{kn} − w_n| ≤ C/n y la sucesión es de Cauchy. Sin integrales ni teoría de la medida.

Por último, `LeyCapasAcotadas` desde `LeyBrechaFis` y `LeyB6Cotas`: las filas de H_n valen a lo sumo K + 5 y sus
entradas (K + 5)/n en el tablero físico; el valor de un diagrama es lipschitziano en el campo con la escala de
lem:cost (la prueba de `cotaValor` con un factor del campo sustituido por la diferencia) y continuo en él.
-/

namespace ReinasCoste

open Finset Filter Topology ReinasExistencia

/-! ## 1. `Plano` como límite -/

/-- `Plano u t` equivale a n (u n − t) → 0. -/
theorem fc_plano_iff (u : ℕ → ℝ) (t : ℝ) :
    Plano u t ↔ Tendsto (fun n : ℕ => (n : ℝ) * (u n - t)) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right N 1) hn)
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hN n (le_trans (le_max_left N 1) hn) hn1) (half_lt_self hε)
  · intro h ε hε
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn _ => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    exact this.le

/-- `Plano` sólo depende de los valores en n > 0. -/
theorem fc_plano_congr {u v : ℕ → ℝ} {t : ℝ} (h : ∀ n, 0 < n → u n = v n) (hu : Plano u t) :
    Plano v t := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun n hn hn0 => by rw [← h n hn0]; exact hN n hn hn0⟩

/-- `Plano` implica el límite ordinario. -/
theorem fc_plano_tendsto {u : ℕ → ℝ} {t : ℝ} (h : Plano u t) : Tendsto u atTop (𝓝 t) := by
  have h1 := (fc_plano_iff u t).mp h
  have h2 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ((n : ℝ) * (u n - t))) atTop (𝓝 0) := by
    have := tendsto_one_div_atTop_nhds_zero_nat.mul h1
    rwa [zero_mul] at this
  have h3 : Tendsto (fun n : ℕ => u n - t) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have := h3.add_const t
  simpa using this

/-- Constantes. -/
theorem fc_plano_const (a : ℝ) : Plano (fun _ => a) a := by
  intro ε hε
  exact ⟨0, fun n _ _ => by simp [hε.le]⟩

/-- Sumas. -/
theorem fc_plano_add {u v : ℕ → ℝ} {t s : ℝ} (hu : Plano u t) (hv : Plano v s) :
    Plano (fun n => u n + v n) (t + s) := by
  rw [fc_plano_iff] at *
  have := hu.add hv
  rw [add_zero] at this
  refine this.congr (fun n => ?_)
  ring

/-- Diferencias. -/
theorem fc_plano_sub {u v : ℕ → ℝ} {t s : ℝ} (hu : Plano u t) (hv : Plano v s) :
    Plano (fun n => u n - v n) (t - s) := by
  rw [fc_plano_iff] at *
  have := hu.sub hv
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  ring

/-- Productos. -/
theorem fc_plano_mul {u v : ℕ → ℝ} {t s : ℝ} (hu : Plano u t) (hv : Plano v s) :
    Plano (fun n => u n * v n) (t * s) := by
  have hv' := fc_plano_tendsto hv
  rw [fc_plano_iff] at *
  have h1 := hu.mul hv'
  have h2 := hv.const_mul t
  rw [zero_mul] at h1
  rw [mul_zero] at h2
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr (fun n => ?_)
  ring

/-- Sumas finitas. -/
theorem fc_plano_sum {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ} {t : ι → ℝ}
    (h : ∀ i ∈ s, Plano (u i) (t i)) : Plano (fun n => ∑ i ∈ s, u i n) (∑ i ∈ s, t i) := by
  rw [fc_plano_iff]
  have := tendsto_finset_sum s (fun i hi => (fc_plano_iff _ _).mp (h i hi))
  rw [sum_const_zero] at this
  refine this.congr (fun n => ?_)
  rw [← sum_sub_distrib, mul_sum]

/-- Productos de una lista. -/
theorem fc_plano_prod {α : Type*} (L : List α) {u : α → ℕ → ℝ} {t : α → ℝ}
    (h : ∀ x ∈ L, Plano (u x) (t x)) : Plano (fun n => (L.map fun x => u x n).prod) (L.map t).prod := by
  induction L with
  | nil => simpa using fc_plano_const 1
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact fc_plano_mul (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Una cota C/n de la distancia da el límite. -/
theorem fc_tendsto_de_cota {u : ℕ → ℝ} {t C : ℝ} {N : ℕ}
    (h : ∀ n, N ≤ n → 0 < n → (n : ℝ) * |u n - t| ≤ C) : Tendsto u atTop (𝓝 t) := by
  have hb : Tendsto (fun n : ℕ => C * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x := C)).mul tendsto_one_div_atTop_nhds_zero_nat
    rwa [mul_zero] at t
  have h0 : Tendsto (fun n => u n - t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right N 1) hn)
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have := h n (le_trans (le_max_left N 1) hn) hn1
    rw [Real.norm_eq_abs, mul_one_div, le_div_iff₀ hpos, mul_comm]
    exact this
  have := h0.add_const t
  simpa using this

/-! ## 2. Capas de la serie -/

/-- n^j por el valor de D con el campo truncado en S términos. -/
noncomputable def fc_tr (P : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (D : Diagrama) (S n : ℕ) : ℝ :=
  (n : ℝ) ^ D.coste.toNat * valor (tableroTrunc n (P n) θ S) D

/-- La capa S: n^j (valor con S + 1 términos − valor con S términos). -/
noncomputable def fc_capa (P : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (D : Diagrama) (S n : ℕ) : ℝ :=
  (n : ℝ) ^ D.coste.toNat * (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D)

theorem fc_capa_eq (P : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (D : Diagrama) (S n : ℕ) :
    fc_capa P θ D S n = fc_tr P θ D (S + 1) n - fc_tr P θ D S n := by
  unfold fc_capa fc_tr
  ring

/-- Con las redes de casillas y lem:centered-mesh, cada valor truncado tiene límite con error o(1/n). -/
theorem fc_tr_plano (hC : LeyCampoEnCasillas) (hM : LeyMallaCasillas) {p : ℝ → ℝ → ℝ}
    {P : ∀ n, Fin n → Fin n → ℝ} (hP : MuestreaPerfil p P) {D : Diagrama} (hv : D.Valido)
    (hc : D.Conexo) (θ : ℝ) (S : ℕ) : ∃ t, Plano (fc_tr P θ D S) t := by
  obtain ⟨N, ρ, hb, he⟩ := hC D hv hc θ S
  have h : ∀ i : Fin N, ∃ t, Plano ((ρ i).valorRC P) t := fun i => hM (ρ i) (hb i) p P hP
  choose t ht using h
  exact ⟨∑ i, t i, fc_plano_congr (fun n hn => (he P n hn).symm) (fc_plano_sum univ (fun i _ => ht i))⟩

/-- Con las redes de casillas y su límite ordinario, cada valor truncado converge. -/
theorem fc_tr_limite (hC : LeyCampoEnCasillas) (hL : LeyLimiteCasillas) {p : ℝ → ℝ → ℝ}
    {P : ∀ n, Fin n → Fin n → ℝ} (hP : MuestreaPerfil p P) {D : Diagrama} (hv : D.Valido)
    (hc : D.Conexo) (θ : ℝ) (S : ℕ) : ∃ t, Tendsto (fc_tr P θ D S) atTop (𝓝 t) := by
  obtain ⟨N, ρ, hb, he⟩ := hC D hv hc θ S
  have h : ∀ i : Fin N, ∃ t, Tendsto ((ρ i).valorRC P) atTop (𝓝 t) := fun i => hL (ρ i) (hb i) p P hP
  choose t ht using h
  refine ⟨∑ i, t i, (tendsto_finset_sum univ (fun i _ => ht i)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (he P n hn).symm

/-- El valor límite es el truncado en cero más la suma de las capas. -/
theorem fc_suma_capas {M : ℕ → ℝ} (hMs : Summable M) {a : ℝ} {f g : ℕ → ℝ}
    (hg : ∀ S, g S = f (S + 1) - f S) (hb : ∀ S, |g S| ≤ M S) (hconv : Tendsto f atTop (𝓝 a)) :
    a = f 0 + ∑' S, g S := by
  have hs : Summable g :=
    Summable.of_norm_bounded M hMs (fun S => by rw [Real.norm_eq_abs]; exact hb S)
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : (fun K => ∑ S ∈ range K, g S) = fun K => f K - f 0 := by
    funext K
    rw [← sum_range_sub f K]
    exact sum_congr rfl fun S _ => hg S
  rw [h2] at h1
  have h3 : Tendsto (fun K => f K - f 0) atTop (𝓝 (a - f 0)) := hconv.sub_const _
  have := tendsto_nhds_unique h1 h3
  linarith

/-- La identidad anterior en el tablero físico, desde las cotas de las capas. -/
theorem fc_fis_eq {P : ∀ n, Fin n → Fin n → ℝ} {θ : ℝ} {D : Diagrama} {M : ℕ → ℝ} (hMs : Summable M)
    {n : ℕ} (hb : ∀ S, |fc_capa P θ D S n| ≤ M S)
    (hconv : Tendsto (fun S => valor (tableroTrunc n (P n) θ S) D) atTop
      (𝓝 (valor (tableroFis n (P n)) D))) :
    (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D =
      fc_tr P θ D 0 n + ∑' S, fc_capa P θ D S n :=
  fc_suma_capas (f := fun S => fc_tr P θ D S n) hMs (fun S => fc_capa_eq P θ D S n) hb
    (hconv.const_mul _)

/-! ## 3. L4 para un diagrama -/

/-- L4 con límite ordinario, por Tannery sobre las capas. -/
theorem reduccionL4DiagramaLimite : ReduccionL4DiagramaLimite := by
  intro hC hL hK c K p P hT hP D hv hc
  obtain ⟨θ, hθ, hcap⟩ := hK c K P hT
  obtain ⟨M, N₀, hMs, hMb, hconv⟩ := hcap θ hθ le_rfl D hv hc
  have hlim : ∀ S, ∃ t, Tendsto (fc_tr P θ D S) atTop (𝓝 t) :=
    fun S => fc_tr_limite hC hL hP hv hc θ S
  choose ℓ hℓ using hlim
  refine ⟨ℓ 0 + ∑' S, (ℓ (S + 1) - ℓ S), ?_⟩
  have hTa : Tendsto (fun n => ∑' S, fc_capa P θ D S n) atTop (𝓝 (∑' S, (ℓ (S + 1) - ℓ S))) := by
    apply tendsto_tsum_of_dominated_convergence (f := fun n S => fc_capa P θ D S n) hMs
    · intro S
      refine ((hℓ (S + 1)).sub (hℓ S)).congr (fun n => ?_)
      exact (fc_capa_eq P θ D S n).symm
    · filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn S
      rw [Real.norm_eq_abs]
      exact hMb S n (le_trans (le_max_left _ _) hn)
        (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn))
  refine ((hℓ 0).add hTa).congr' ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
  exact (fc_fis_eq hMs (fun S => hMb S n hn0 hn1) (hconv n hn0 hn1)).symm

/-- L4 con error o(1/n), por Tannery sobre las capas con la mayorante. -/
theorem reduccionL4Diagrama : ReduccionL4Diagrama := by
  intro hC hM hK hMay c K p P hT hP D hv hc
  obtain ⟨θ₁, hθ₁, hcap⟩ := hK c K P hT
  obtain ⟨θ₂, hθ₂, hmay⟩ := hMay c K p P hT hP
  have hθ : 0 < min θ₁ θ₂ := lt_min hθ₁ hθ₂
  obtain ⟨M, N₀, hMs, hMb, hconv⟩ := hcap (min θ₁ θ₂) hθ (min_le_left _ _) D hv hc
  obtain ⟨δ, M', N₁, hM's, hM'b⟩ := hmay (min θ₁ θ₂) hθ (min_le_right _ _) D hv hc
  set θ := min θ₁ θ₂ with hθdef
  have hpl : ∀ S, ∃ t, Plano (fc_tr P θ D S) t := fun S => fc_tr_plano hC hM hP hv hc θ S
  choose ℓ hℓ using hpl
  -- cada capa tiene límite δ S con error o(1/n)
  have hcapa : ∀ S, Plano (fc_capa P θ D S) (δ S) := by
    intro S
    have h1 : Plano (fc_capa P θ D S) (ℓ (S + 1) - ℓ S) :=
      fc_plano_congr (fun n _ => (fc_capa_eq P θ D S n).symm) (fc_plano_sub (hℓ (S + 1)) (hℓ S))
    have h2 : Tendsto (fc_capa P θ D S) atTop (𝓝 (δ S)) :=
      fc_tendsto_de_cota (N := N₁) (fun n hn hn0 => hM'b S n hn hn0)
    rwa [tendsto_nhds_unique (fc_plano_tendsto h1) h2] at h1
  set n₁ := max (max N₀ N₁) 1 with hn₁
  have hn₁0 : N₀ ≤ n₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn₁1 : N₁ ≤ n₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn₁p : 0 < n₁ := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hn₁r : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁p
  -- δ es sumable
  have hδ : Summable δ := by
    refine Summable.of_norm_bounded (fun S => M S + M' S) (hMs.add hM's) (fun S => ?_)
    rw [Real.norm_eq_abs]
    have e1 := hMb S n₁ hn₁0 hn₁p
    have e2 := hM'b S n₁ hn₁1 hn₁p
    have e3 : |fc_capa P θ D S n₁ - δ S| ≤ M' S := by
      refine le_trans ?_ e2
      exact le_mul_of_one_le_left (abs_nonneg _) hn₁r
    calc |δ S| = |fc_capa P θ D S n₁ - (fc_capa P θ D S n₁ - δ S)| := by ring_nf
      _ ≤ |fc_capa P θ D S n₁| + |fc_capa P θ D S n₁ - δ S| := abs_sub _ _
      _ ≤ M S + M' S := add_le_add e1 e3
  refine ⟨ℓ 0 + ∑' S, δ S, ?_⟩
  rw [fc_plano_iff]
  have hTa : Tendsto (fun n : ℕ => ∑' S, (n : ℝ) * (fc_capa P θ D S n - δ S)) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun (n : ℕ) S => (n : ℝ) * (fc_capa P θ D S n - δ S))
      (g := fun _ => (0 : ℝ)) hM's (fun S => (fc_plano_iff _ _).mp (hcapa S)) ?_
    · rwa [tsum_zero] at this
    · filter_upwards [eventually_ge_atTop (max N₁ 1)] with n hn S
      have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      exact hM'b S n (le_trans (le_max_left _ _) hn) hn1
  have h0 := (fc_plano_iff _ _).mp (hℓ 0)
  have hsum := h0.add hTa
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop n₁] with n hn
  have hn0 : N₀ ≤ n := le_trans hn₁0 hn
  have hn1 : 0 < n := lt_of_lt_of_le hn₁p hn
  have hs : Summable (fun S => fc_capa P θ D S n) :=
    Summable.of_norm_bounded M hMs (fun S => by rw [Real.norm_eq_abs]; exact hMb S n hn0 hn1)
  rw [fc_fis_eq hMs (fun S => hMb S n hn0 hn1) (hconv n hn0 hn1), tsum_mul_left, hs.tsum_sub hδ]
  ring

/-! ## 4. La mayorante por suma diádica -/

/-- Suma diádica: si m |u m − u (2m)| ≤ M para m ≥ N y u → t, entonces n |u n − t| ≤ 2M. -/
theorem fc_diadica {u : ℕ → ℝ} {t M : ℝ} {N : ℕ} (hu : Tendsto u atTop (𝓝 t))
    (h : ∀ m, N ≤ m → 0 < m → (m : ℝ) * |u m - u (2 * m)| ≤ M) (n : ℕ) (hn : N ≤ n) (hn0 : 0 < n) :
    (n : ℝ) * |u n - t| ≤ 2 * M := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hM : 0 ≤ M := le_trans (mul_nonneg hpos.le (abs_nonneg _)) (h n hn hn0)
  -- cada paso diádico
  have hpaso : ∀ k : ℕ, |u (2 ^ k * n) - u (2 ^ (k + 1) * n)| ≤ M / n * (1 / 2) ^ k := by
    intro k
    have hk : N ≤ 2 ^ k * n := le_trans hn (Nat.le_mul_of_pos_left n (pow_pos two_pos k))
    have hk0 : 0 < 2 ^ k * n := Nat.mul_pos (pow_pos two_pos k) hn0
    have e := h (2 ^ k * n) hk hk0
    rw [show 2 * (2 ^ k * n) = 2 ^ (k + 1) * n by ring] at e
    have hp : (0 : ℝ) < ((2 ^ k * n : ℕ) : ℝ) := Nat.cast_pos.mpr hk0
    calc |u (2 ^ k * n) - u (2 ^ (k + 1) * n)| ≤ M / ((2 ^ k * n : ℕ) : ℝ) := by
          rw [le_div_iff₀ hp, mul_comm]; exact e
      _ = M / n * (1 / 2) ^ k := by
          push_cast
          field_simp
          left
          ring
  -- suma telescópica
  have htel : ∀ K : ℕ, |u n - u (2 ^ K * n)| ≤ 2 * M / n := by
    intro K
    have e : u n - u (2 ^ K * n) = ∑ k ∈ range K, (u (2 ^ k * n) - u (2 ^ (k + 1) * n)) := by
      rw [sum_range_sub' (fun k => u (2 ^ k * n)) K]
      simp
    rw [e]
    calc |∑ k ∈ range K, (u (2 ^ k * n) - u (2 ^ (k + 1) * n))|
        ≤ ∑ k ∈ range K, |u (2 ^ k * n) - u (2 ^ (k + 1) * n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range K, M / n * (1 / 2) ^ k := sum_le_sum fun k _ => hpaso k
      _ = M / n * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
      _ ≤ M / n * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (div_nonneg hM hpos.le)
      _ = 2 * M / n := by ring
  -- límite en K
  have hlim : Tendsto (fun K : ℕ => u (2 ^ K * n)) atTop (𝓝 t) := by
    refine hu.comp (tendsto_atTop_mono (fun K => ?_) tendsto_id)
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    have h2 : 2 ^ K ≤ 2 ^ K * n := Nat.le_mul_of_pos_right _ hn0
    exact le_trans h1.le h2
  have hle : |u n - t| ≤ 2 * M / n :=
    le_of_tendsto' ((tendsto_const_nhds.sub hlim).abs) htel
  calc (n : ℝ) * |u n - t| ≤ n * (2 * M / n) := mul_le_mul_of_nonneg_left hle hpos.le
    _ = 2 * M := by field_simp

/-- La mayorante continua desde la diádica. -/
theorem reduccionMayorante : ReduccionMayorante := by
  intro hC hM hDi c K p P hT hP
  obtain ⟨θ₀, hθ₀, hd⟩ := hDi c K p P hT hP
  refine ⟨θ₀, hθ₀, fun θ hθ hθle D hv hc => ?_⟩
  obtain ⟨M, N₀, hMs, hMb⟩ := hd θ hθ hθle D hv hc
  have hpl : ∀ S, ∃ t, Plano (fc_tr P θ D S) t := fun S => fc_tr_plano hC hM hP hv hc θ S
  choose ℓ hℓ using hpl
  refine ⟨fun S => ℓ (S + 1) - ℓ S, fun S => 2 * M S, N₀, hMs.mul_left 2, fun S n hn hn0 => ?_⟩
  have hlim : Tendsto (fc_capa P θ D S) atTop (𝓝 (ℓ (S + 1) - ℓ S)) := by
    refine ((fc_plano_tendsto (hℓ (S + 1))).sub (fc_plano_tendsto (hℓ S))).congr (fun m => ?_)
    exact (fc_capa_eq P θ D S m).symm
  exact fc_diadica hlim (fun m hm hm0 => hMb S m hm hm0) n hn hn0

/-! ## 5. De los diagramas a 𝓑_j -/

/-- Los diagramas de U_j, fijados. -/
noncomputable def fc_sU (j : ℕ) : Finset Diagrama := Classical.choose (ct_U_fin j)

/-- Los diagramas de V_j, fijados. -/
noncomputable def fc_sV (j : ℕ) : Finset Diagrama := Classical.choose (ct_V_fin j)

theorem fc_sU_mem {j : ℕ} {D : Diagrama} (h : D ∈ fc_sU j) : D.Valido ∧ D.Conexo ∧ D.coste = j :=
  (Classical.choose_spec (ct_U_fin j)).1 D h

theorem fc_sV_mem {j : ℕ} {D : Diagrama} (h : D ∈ fc_sV j) : D.Valido ∧ D.Conexo ∧ D.coste = j :=
  (Classical.choose_spec (ct_V_fin j)).1 D h

theorem fc_U_eq (j : ℕ) (T : Tablero) : U j T = ∑ D ∈ fc_sU j, valor T D :=
  (Classical.choose_spec (ct_U_fin j)).2 T

theorem fc_V_eq (j : ℕ) (T : Tablero) : V j T = ∑ D ∈ fc_sV j, valor T D :=
  (Classical.choose_spec (ct_V_fin j)).2 T

/-- Suma sobre una lista aplanada. -/
theorem fc_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Las listas de diagramas de un producto de V sobre una composición: uno de V_i por cada parte i. -/
noncomputable def fc_expande : List ℕ → List (List Diagrama)
  | [] => [[]]
  | i :: c => (fc_sV i).toList.flatMap fun D => (fc_expande c).map (D :: ·)

theorem fc_expande_prop : ∀ (c : List ℕ), ∀ L ∈ fc_expande c,
    (∀ D ∈ L, D.Valido ∧ D.Conexo) ∧ (L.map fun D => D.coste.toNat).sum = c.sum
  | [], L, hL => by
    simp only [fc_expande, List.mem_singleton] at hL
    subst hL
    simp
  | i :: c, L, hL => by
    simp only [fc_expande, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hL
    obtain ⟨D, hD, L', hL', rfl⟩ := hL
    obtain ⟨hv, hc, hj⟩ := fc_sV_mem hD
    obtain ⟨h1, h2⟩ := fc_expande_prop c L' hL'
    refine ⟨fun D' hD' => ?_, ?_⟩
    · rcases List.mem_cons.mp hD' with rfl | h
      · exact ⟨hv, hc⟩
      · exact h1 D' h
    · simp only [List.map_cons, List.sum_cons, h2, hj, Int.toNat_natCast]

/-- Potencias en un producto sobre una lista. -/
theorem fc_prod_pow (a : ℝ) (f : ℕ → ℝ) : ∀ c : List ℕ,
    (c.map fun i => a ^ i * f i).prod = a ^ c.sum * (c.map f).prod
  | [] => by simp
  | i :: c => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, fc_prod_pow a f c, pow_add]
    ring

/-- El producto de V sobre una composición, desarrollado en listas de diagramas. -/
theorem fc_expande_prod (a : ℝ) (T : Tablero) : ∀ c : List ℕ,
    (c.map fun i => a ^ i * V i T).prod =
      ((fc_expande c).map fun L => (L.map fun D => a ^ D.coste.toNat * valor T D).prod).sum
  | [] => by simp [fc_expande]
  | i :: c => by
    rw [List.map_cons, List.prod_cons, fc_expande_prod a T c, fc_expande, fc_sum_flatMap,
      Finset.sum_map_toList, fc_V_eq, mul_sum, sum_mul]
    refine sum_congr rfl fun D hD => ?_
    rw [List.map_map]
    have hj := (fc_sV_mem hD).2.2
    simp only [Function.comp_def, List.map_cons, List.prod_cons, hj, Int.toNat_natCast]
    rw [List.sum_map_mul_left]

/-- Los términos de n^j 𝓑_j: coeficiente y lista de diagramas (eq:marked-products). -/
noncomputable def fc_terminos (j : ℕ) : List (ℝ × List Diagrama) :=
  (fc_sU j).toList.map (fun D => ((1 : ℝ), [D])) ++
    (Icc 1 j).toList.flatMap fun v => (composiciones v j).flatMap fun c =>
      (fc_expande c).map fun L => ((-1) ^ (v - 1) / (v : ℝ), L)

theorem fc_terminos_prop (j : ℕ) : ∀ tm ∈ fc_terminos j,
    (∀ D ∈ tm.2, D.Valido ∧ D.Conexo) ∧ (tm.2.map fun D => D.coste.toNat).sum = j := by
  intro tm htm
  simp only [fc_terminos, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList] at htm
  rcases htm with ⟨D, hD, rfl⟩ | ⟨v, -, c, hc, L, hL, rfl⟩
  · obtain ⟨hv, hc, hj⟩ := fc_sU_mem hD
    refine ⟨fun D' hD' => ?_, ?_⟩
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact ⟨hv, hc⟩
    · simp [hj]
  · obtain ⟨h1, h2⟩ := fc_expande_prop c L hL
    exact ⟨h1, h2.trans (ct_comp_suma v j c hc)⟩

/-- n^j 𝓑_j como suma de los términos. -/
theorem fc_terminos_suma (j : ℕ) (a : ℝ) (T : Tablero) :
    a ^ j * B j T = ((fc_terminos j).map fun tm =>
      tm.1 * (tm.2.map fun D => a ^ D.coste.toNat * valor T D).prod).sum := by
  unfold B fc_terminos
  rw [List.map_append, List.sum_append, List.map_map, fc_sum_flatMap, Finset.sum_map_toList,
    Finset.sum_map_toList, fc_U_eq, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun D hD => ?_
    have hj := (fc_sU_mem hD).2.2
    simp [hj]
  · refine sum_congr rfl fun v _ => ?_
    rw [fc_sum_flatMap]
    have e : ∀ c ∈ composiciones v j,
        (((fc_expande c).map fun L => ((-1) ^ (v - 1) / (v : ℝ), L)).map fun tm =>
          tm.1 * (tm.2.map fun D => a ^ D.coste.toNat * valor T D).prod).sum =
        (-1) ^ (v - 1) / (v : ℝ) * (a ^ j * (c.map fun i => V i T).prod) := by
      intro c hc
      rw [List.map_map, ← ct_comp_suma v j c hc, ← fc_prod_pow, fc_expande_prod]
      simp only [Function.comp_def]
      rw [List.sum_map_mul_left]
    rw [List.map_congr_left e, List.sum_map_mul_left, List.sum_map_mul_left]
    ring

/-- L4 desde L4 para cada diagrama, con error o(1/n). -/
theorem reduccionL4 : ReduccionL4 := by
  intro hL4 c K p P hT hP j _
  have hD : ∀ D : Diagrama, D.Valido ∧ D.Conexo → ∃ τ,
      Plano (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) τ :=
    fun D h => hL4 c K p P hT hP D h.1 h.2
  choose! τD hτD using hD
  set l := fc_terminos j with hl
  have hprop := fc_terminos_prop j
  have hterm : ∀ t : Fin l.length, Plano (fun n : ℕ => (l[t.1]).1 *
      ((l[t.1]).2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)
      ((l[t.1]).1 * ((l[t.1]).2.map τD).prod) := fun t =>
    fc_plano_mul (fc_plano_const _)
      (fc_plano_prod _ fun D hD => hτD D ((hprop _ (List.getElem_mem _)).1 D hD))
  refine ⟨l.length, fun t => (l[t.1]).1, fun t => (l[t.1]).2,
    fun t => (l[t.1]).1 * ((l[t.1]).2.map τD).prod, fun t => (hprop _ (List.getElem_mem _)).1,
    fun t => (hprop _ (List.getElem_mem _)).2, fun n _ => ?_, hterm, ?_⟩
  · rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact (Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)).symm
  · refine fc_plano_congr (fun n _ => ?_) (fc_plano_sum univ fun t _ => hterm t)
    rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)

/-- L4 desde L4 para cada diagrama, con límite ordinario. -/
theorem reduccionL4Limite : ReduccionL4Limite := by
  intro hL4 c K p P hT hP j _
  have hD : ∀ D : Diagrama, D.Valido ∧ D.Conexo → ∃ τ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) atTop (𝓝 τ) :=
    fun D h => hL4 c K p P hT hP D h.1 h.2
  choose! τD hτD using hD
  set l := fc_terminos j with hl
  have hprop := fc_terminos_prop j
  have hterm : ∀ t : Fin l.length, Tendsto (fun n : ℕ => (l[t.1]).1 *
      ((l[t.1]).2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) atTop
      (𝓝 ((l[t.1]).1 * ((l[t.1]).2.map τD).prod)) := fun t =>
    (tendsto_list_prod _ fun D hD => hτD D ((hprop _ (List.getElem_mem _)).1 D hD)).const_mul _
  refine ⟨l.length, fun t => (l[t.1]).1, fun t => (l[t.1]).2,
    fun t => (l[t.1]).1 * ((l[t.1]).2.map τD).prod, fun t => (hprop _ (List.getElem_mem _)).1,
    fun t => (hprop _ (List.getElem_mem _)).2, fun n _ => ?_, hterm, ?_⟩
  · rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact (Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)).symm
  · refine (tendsto_finset_sum univ fun t _ => hterm t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)

/-- Las dos filas que pide `LeyC2Partes`: j = 1 con error o(1/n) y j = 2 con límite ordinario. -/
theorem reduccionFilasC2 : ReduccionFilasC2 := by
  intro hL4 hL4L c K p P hT hP
  obtain ⟨_, _, _, _, -, -, -, -, h1⟩ := hL4 c K p P hT hP 1 le_rfl
  obtain ⟨_, _, _, _, -, -, -, -, h2⟩ := hL4L c K p P hT hP 2 (by norm_num)
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩



/-! ## 6. Sumas de Riemann sobre una red entera -/

section Nucleo

open scoped Classical

variable {ι : Type*} [Fintype ι] {d' : ℕ} (b : Fin d' → ι → ℤ)

/-- La imagen de y por la base: Σ_i y_i b_i. -/
def fc_B (y : Fin d' → ℤ) (κ : ι) : ℤ := ∑ i, y i * b i κ

/-- La caja de radio R. -/
def fc_caja (d' : ℕ) (R : ℤ) : Finset (Fin d' → ℤ) := Fintype.piFinset fun _ => Icc (-R) R

/-- El bloque [0, k)^d'. -/
def fc_bloque (d' : ℕ) (k : ℤ) : Finset (Fin d' → ℤ) := Fintype.piFinset fun _ => Ico 0 k

/-- Las restricciones de la escala m: 0 ≤ (B y)_κ ≤ m − 1. -/
def fc_Cm (m : ℕ) (y : Fin d' → ℤ) : Prop := ∀ κ, 0 ≤ fc_B b y κ ∧ fc_B b y κ ≤ (m : ℤ) - 1

/-- Los índices de la escala m. -/
noncomputable def fc_Y (M m : ℕ) : Finset (Fin d' → ℤ) :=
  (fc_caja d' ((M * m : ℕ) : ℤ)).filter (fc_Cm b m)

/-- El centro de y a la escala m. -/
noncomputable def fc_pt (m : ℕ) (y : Fin d' → ℤ) (κ : ι) : ℝ := ((fc_B b y κ : ℝ) + 1 / 2) / m

/-- La suma de G sobre los índices de la escala m. -/
noncomputable def fc_W (G : (ι → ℝ) → ℝ) (M m : ℕ) : ℝ := ∑ y ∈ fc_Y b M m, G (fc_pt b m y)

/-- La anchura β_κ = Σ_i |b_i κ|. -/
def fc_beta (κ : ι) : ℕ := ∑ i, (b i κ).natAbs

/-- El cubo unidad. -/
def fc_cubo (x : ι → ℝ) : Prop := ∀ κ, 0 ≤ x κ ∧ x κ ≤ 1

omit [Fintype ι] in
theorem fc_B_bloque (k : ℤ) (y s : Fin d' → ℤ) (κ : ι) :
    fc_B b (fun l => k * y l + s l) κ = k * fc_B b y κ + fc_B b s κ := by
  unfold fc_B
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
theorem fc_B_cota (k : ℤ) (s : Fin d' → ℤ) (hs : s ∈ fc_bloque d' k) (κ : ι) :
    |fc_B b s κ| ≤ (k - 1) * (fc_beta b κ : ℤ) := by
  unfold fc_B fc_beta
  rw [Nat.cast_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi := (Fintype.mem_piFinset.mp hs) i
  rw [mem_Ico] at hi
  rw [abs_mul, Int.natCast_natAbs, abs_of_nonneg hi.1]
  exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)

/-- Fuera de las dos franjas, el bloque k y + [0, k)^d' entra entero o no entra. -/
theorem fc_estado (k n v e β : ℤ) (hk : 1 ≤ k) (hβ : 0 ≤ β) (he : |e| ≤ (k - 1) * β)
    (h1 : ¬ (-β ≤ v ∧ v < -β + 2 * β)) (h2 : ¬ (n - β ≤ v ∧ v < n - β + 2 * β)) :
    (0 ≤ k * v + e ∧ k * v + e ≤ k * n - 1) ↔ (0 ≤ v ∧ v ≤ n - 1) := by
  have he1 := (abs_le.mp he).1
  have he2 := (abs_le.mp he).2
  rcases lt_or_le v (-β) with hv | hv
  · have : k * v ≤ k * (-β - 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    constructor
    · intro h; nlinarith
    · intro h; omega
  · have hv' : β ≤ v := by
      by_contra hc
      exact h1 ⟨hv, by omega⟩
    rcases lt_or_le v (n - β) with hv2 | hv2
    · have a1 : k * β ≤ k * v := mul_le_mul_of_nonneg_left hv' (by omega)
      have a2 : k * v ≤ k * (n - β - 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      constructor
      · intro _; constructor <;> omega
      · intro _; constructor <;> nlinarith
    · have hv3 : n + β ≤ v := by
        by_contra hc
        exact h2 ⟨hv2, by omega⟩
      have : k * (n + β) ≤ k * v := mul_le_mul_of_nonneg_left hv3 (by omega)
      constructor
      · intro h; nlinarith
      · intro h; omega

theorem fc_card_caja (R : ℕ) : (fc_caja d' (R : ℤ)).card = (2 * R + 1) ^ d' := by
  unfold fc_caja
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [this]

theorem fc_card_bloque (k : ℕ) : (fc_bloque d' (k : ℤ)).card = k ^ d' := by
  unfold fc_bloque
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ico]
  have : ((k : ℤ) - 0).toNat = k := by omega
  rw [this]

/-- La franja [a, a + w) en la dirección κ. -/
def fc_enFranja (κ : ι) (a : ℤ) (w : ℕ) (y : Fin d' → ℤ) : Prop := a ≤ fc_B b y κ ∧ fc_B b y κ < a + w

omit [Fintype ι] in
/-- Una franja de anchura w en la dirección κ tiene a lo sumo w (2R + 1)^{d'−1} puntos de la caja. -/
theorem fc_franja (κ : ι) (i₀ : Fin d') (hi₀ : b i₀ κ ≠ 0) (a : ℤ) (w R : ℕ) :
    ((fc_caja d' (R : ℤ)).filter (fc_enFranja b κ a w)).card * (2 * R + 1) ≤ w * (2 * R + 1) ^ d' := by
  set S := (fc_caja d' (R : ℤ)).filter (fc_enFranja b κ a w) with hS
  have h1 : (S ×ˢ Icc (-(R : ℤ)) R).card ≤ (fc_caja d' (R : ℤ) ×ˢ Ico (0 : ℤ) w).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Function.update p.1 i₀ p.2, fc_B b p.1 κ - a))
    · intro p hp
      rw [mem_product] at hp ⊢
      obtain ⟨hp1, hp2⟩ := hp
      rw [hS, mem_filter] at hp1
      simp only [fc_enFranja] at hp1
      refine ⟨?_, ?_⟩
      · unfold fc_caja at hp1 ⊢
        rw [Fintype.mem_piFinset] at hp1 ⊢
        intro l
        dsimp only
        by_cases hl : l = i₀
        · subst hl
          rw [Function.update_self]
          exact hp2
        · rw [Function.update_of_ne hl]
          exact hp1.1 l
      · rw [mem_Ico]
        constructor <;> omega
    · intro p hp p' hp' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he1, he2⟩ := he
      have ht : p.2 = p'.2 := by
        have := congrFun he1 i₀
        rwa [Function.update_self, Function.update_self] at this
      have hother : ∀ l, l ≠ i₀ → p.1 l = p'.1 l := by
        intro l hl
        have := congrFun he1 l
        rwa [Function.update_of_ne hl, Function.update_of_ne hl] at this
      have hB : fc_B b p.1 κ = fc_B b p'.1 κ := by omega
      unfold fc_B at hB
      rw [Fintype.sum_eq_add_sum_compl i₀, Fintype.sum_eq_add_sum_compl i₀ (fun i => p'.1 i * b i κ)] at hB
      have hrest : ∑ i ∈ {i₀}ᶜ, p.1 i * b i κ = ∑ i ∈ {i₀}ᶜ, p'.1 i * b i κ := by
        refine sum_congr rfl fun i hi => ?_
        rw [hother i (by simpa using hi)]
      rw [hrest] at hB
      have h0 : p.1 i₀ = p'.1 i₀ := mul_right_cancel₀ hi₀ (by omega)
      have hy : p.1 = p'.1 := by
        funext l
        by_cases hl : l = i₀
        · subst hl; exact h0
        · exact hother l hl
      exact Prod.ext hy ht
  rw [card_product, card_product, fc_card_caja, Int.card_Icc, Int.card_Ico] at h1
  have e1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  have e2 : ((w : ℤ) - 0).toNat = w := by omega
  rw [e1, e2] at h1
  linarith

/-- La cota de caja: las restricciones de la escala m acotan los coeficientes por M m. -/
def fc_CotaCaja (M : ℕ) : Prop := ∀ (m : ℕ) (y : Fin d' → ℤ), fc_Cm b m y → ∀ i, |y i| ≤ ((M * m : ℕ) : ℤ)

omit [Fintype ι] in
/-- Descomposición de la escala k n en bloques: y' = k y + s. -/
theorem fc_descompone (G : (ι → ℝ) → ℝ) (M : ℕ) (hM : fc_CotaCaja b M) (k n : ℕ) (hk : 0 < k) :
    fc_W b G M (k * n) = ∑ y ∈ fc_caja d' ((M * n : ℕ) : ℤ), ∑ s ∈ fc_bloque d' k,
      if fc_Cm b (k * n) (fun l => (k : ℤ) * y l + s l) then
        G (fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l)) else 0 := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have e : (∑ p ∈ (fc_caja d' ((M * n : ℕ) : ℤ) ×ˢ fc_bloque d' k).filter
      (fun p => fc_Cm b (k * n) (fun l => (k : ℤ) * p.1 l + p.2 l)),
        G (fc_pt b (k * n) (fun l => (k : ℤ) * p.1 l + p.2 l))) =
      ∑ y ∈ fc_caja d' ((M * n : ℕ) : ℤ), ∑ s ∈ fc_bloque d' k,
        if fc_Cm b (k * n) (fun l => (k : ℤ) * y l + s l) then
          G (fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l)) else 0 := by
    rw [sum_filter, sum_product]
  rw [← e]
  unfold fc_W fc_Y
  have hdm : ∀ y' : Fin d' → ℤ, (fun l => (k : ℤ) * (y' l / k) + y' l % k) = y' := by
    intro y'
    funext l
    exact Int.ediv_add_emod (y' l) k
  apply sum_nbij' (fun y' : Fin d' → ℤ => ((fun l => y' l / (k : ℤ)), (fun l => y' l % (k : ℤ))))
    (fun p : (Fin d' → ℤ) × (Fin d' → ℤ) => fun l => (k : ℤ) * p.1 l + p.2 l)
  · intro y' hy'
    rw [mem_filter] at hy' ⊢
    obtain ⟨hb1, hb2⟩ := hy'
    refine ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · unfold fc_caja at hb1 ⊢
      rw [Fintype.mem_piFinset] at hb1 ⊢
      intro l
      have h1 := mem_Icc.mp (hb1 l)
      have hq := (Int.ediv_emod_unique (a := y' l) (q := y' l / k) (r := y' l % k) hk').mp ⟨rfl, rfl⟩
      rw [mem_Icc]
      push_cast at h1 ⊢
      constructor
      · by_contra hc
        have : (k : ℤ) * (y' l / k) ≤ k * (-(M * n : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left (by omega) hk'.le
        nlinarith
      · by_contra hc
        have : (k : ℤ) * ((M * n : ℤ) + 1) ≤ k * (y' l / k) :=
          mul_le_mul_of_nonneg_left (by omega) hk'.le
        nlinarith
    · unfold fc_bloque
      rw [Fintype.mem_piFinset]
      intro l
      rw [mem_Ico]
      exact ⟨Int.emod_nonneg _ hk'.ne', Int.emod_lt_of_pos _ hk'⟩
    · show fc_Cm b (k * n) (fun l => (k : ℤ) * (y' l / k) + y' l % k)
      rw [hdm]
      exact hb2
  · intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    unfold fc_caja
    rw [Fintype.mem_piFinset]
    intro l
    rw [mem_Icc]
    have := hM (k * n) _ hp.2 l
    rw [abs_le] at this
    exact this
  · intro y' _
    exact hdm y'
  · intro p hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨_, hp2⟩, _⟩ := hp
    unfold fc_bloque at hp2
    rw [Fintype.mem_piFinset] at hp2
    have h : ∀ l, ((k : ℤ) * p.1 l + p.2 l) / k = p.1 l ∧ ((k : ℤ) * p.1 l + p.2 l) % k = p.2 l :=
      fun l => (Int.ediv_emod_unique hk').mpr ⟨by ring, (mem_Ico.mp (hp2 l)).1, (mem_Ico.mp (hp2 l)).2⟩
    exact Prod.ext (funext fun l => (h l).1) (funext fun l => (h l).2)
  · intro y' _
    dsimp only
    rw [hdm]

omit [Fintype ι] in
/-- La escala n repetida k^{d'} veces, escrita sobre los mismos bloques. -/
theorem fc_repite (G : (ι → ℝ) → ℝ) (M k n : ℕ) :
    (k : ℝ) ^ d' * fc_W b G M n = ∑ y ∈ fc_caja d' ((M * n : ℕ) : ℤ), ∑ _s ∈ fc_bloque d' k,
      if fc_Cm b n y then G (fc_pt b n y) else 0 := by
  simp only [sum_const, fc_card_bloque, nsmul_eq_mul]
  rw [← mul_sum, ← sum_filter]
  push_cast
  rfl

omit [Fintype ι] in
/-- Los centros de los índices están en el cubo unidad. -/
theorem fc_pt_cubo (m : ℕ) (y : Fin d' → ℤ) (h : fc_Cm b m y) : fc_cubo (fc_pt b m y) := by
  intro κ
  have h1 := (h κ).1
  have h2 := (h κ).2
  have hm : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have c1 : (0 : ℝ) ≤ (fc_B b y κ : ℝ) := by exact_mod_cast h1
  have c2 : (fc_B b y κ : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h2
  unfold fc_pt
  constructor
  · exact div_nonneg (by linarith) hmr.le
  · rw [div_le_one hmr]
    linarith

omit [Fintype ι] in
/-- El centro de k y + s a la escala k n dista a lo sumo (β_κ + 1)/n del centro de y a la escala n. -/
theorem fc_pt_dist (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (y s : Fin d' → ℤ) (hs : s ∈ fc_bloque d' k)
    (κ : ι) :
    |fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l) κ - fc_pt b n y κ| ≤ ((fc_beta b κ : ℝ) + 1) / n := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have key : fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l) κ - fc_pt b n y κ =
      ((fc_B b s κ : ℝ) + 1 / 2 - k / 2) / (k * n) := by
    unfold fc_pt
    rw [fc_B_bloque]
    push_cast
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < k * n)]
  have he : |(fc_B b s κ : ℝ)| ≤ ((k : ℝ) - 1) * fc_beta b κ := by
    have := fc_B_cota b (k : ℤ) s hs κ
    exact_mod_cast this
  have hβ : (0 : ℝ) ≤ fc_beta b κ := Nat.cast_nonneg _
  have h1 : |(fc_B b s κ : ℝ) + 1 / 2 - k / 2| ≤ k * ((fc_beta b κ : ℝ) + 1) := by
    calc |(fc_B b s κ : ℝ) + 1 / 2 - k / 2| ≤ |(fc_B b s κ : ℝ)| + |1 / 2 - (k : ℝ) / 2| := by
          rw [add_sub_assoc]; exact abs_add _ _
      _ ≤ ((k : ℝ) - 1) * fc_beta b κ + ((k : ℝ) - 1) / 2 := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ ≤ k * ((fc_beta b κ : ℝ) + 1) := by nlinarith
  rw [div_le_div_iff₀ (by positivity) hnr]
  calc |(fc_B b s κ : ℝ) + 1 / 2 - k / 2| * n ≤ k * ((fc_beta b κ : ℝ) + 1) * n := by gcongr
    _ = ((fc_beta b κ : ℝ) + 1) * (k * n) := by ring

/-- La suma de las anchuras más el número de direcciones. -/
noncomputable def fc_c1 : ℝ := ∑ κ, ((fc_beta b κ : ℝ) + 1)

/-- Los y de la caja a distancia menor que β_κ de una pared, en alguna dirección κ. -/
noncomputable def fc_malos (R : ℤ) (n : ℕ) : Finset (Fin d' → ℤ) :=
  (fc_caja d' R).filter fun y => ∃ κ, fc_enFranja b κ (-(fc_beta b κ : ℤ)) (2 * fc_beta b κ) y ∨
    fc_enFranja b κ ((n : ℤ) - fc_beta b κ) (2 * fc_beta b κ) y

/-- Cota de cada término de la diferencia entre las escalas k n y n. -/
theorem fc_termino (G : (ι → ℝ) → ℝ) (A L : ℝ) (hA0 : 0 ≤ A) (hL0 : 0 ≤ L)
    (hA : ∀ x, fc_cubo x → |G x| ≤ A)
    (hL : ∀ x x', fc_cubo x → fc_cubo x' → |G x - G x'| ≤ L * ∑ κ, |x κ - x' κ|)
    (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (R : ℤ) (y s : Fin d' → ℤ) (hyR : y ∈ fc_caja d' R)
    (hs : s ∈ fc_bloque d' k) :
    |(if fc_Cm b (k * n) (fun l => (k : ℤ) * y l + s l) then
        G (fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l)) else 0) -
      (if fc_Cm b n y then G (fc_pt b n y) else 0)| ≤
      L * (fc_c1 b / n) + (if y ∈ fc_malos b R n then 2 * A else 0) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : 0 ≤ L * (fc_c1 b / n) := by
    unfold fc_c1
    exact mul_nonneg hL0 (div_nonneg (sum_nonneg fun κ _ => by positivity) hnr.le)
  by_cases hy : y ∈ fc_malos b R n
  · rw [if_pos hy]
    have b1 : ∀ (P : Prop) [Decidable P] (m : ℕ) (z : Fin d' → ℤ), (P → fc_Cm b m z) →
        |(if P then G (fc_pt b m z) else 0)| ≤ A := by
      intro P _ m z hPz
      split_ifs with hP
      · exact hA _ (fc_pt_cubo b m z (hPz hP))
      · simpa using hA0
    calc _ ≤ |(if fc_Cm b (k * n) (fun l => (k : ℤ) * y l + s l) then
            G (fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l)) else 0)| +
          |(if fc_Cm b n y then G (fc_pt b n y) else 0)| := abs_sub _ _
      _ ≤ A + A := add_le_add (b1 _ _ _ id) (b1 _ _ _ id)
      _ ≤ _ := by linarith
  · rw [if_neg hy, add_zero]
    have hgood : ∀ κ, ¬ fc_enFranja b κ (-(fc_beta b κ : ℤ)) (2 * fc_beta b κ) y ∧
        ¬ fc_enFranja b κ ((n : ℤ) - fc_beta b κ) (2 * fc_beta b κ) y := by
      intro κ
      by_contra hc
      apply hy
      rw [fc_malos, mem_filter]
      refine ⟨hyR, κ, ?_⟩
      tauto
    have hiff : fc_Cm b (k * n) (fun l => (k : ℤ) * y l + s l) ↔ fc_Cm b n y := by
      unfold fc_Cm
      apply forall_congr'
      intro κ
      rw [fc_B_bloque]
      have h1 := (hgood κ).1
      have h2 := (hgood κ).2
      simp only [fc_enFranja] at h1 h2
      push_cast at h1 h2 ⊢
      have := fc_estado (k : ℤ) (n : ℤ) (fc_B b y κ) (fc_B b s κ) (fc_beta b κ : ℤ) (by exact_mod_cast hk)
        (by positivity) (fc_B_cota b (k : ℤ) s hs κ) h1 h2
      rw [← this]
    by_cases h2 : fc_Cm b n y
    · rw [if_pos (hiff.mpr h2), if_pos h2]
      calc _ ≤ L * ∑ κ, |fc_pt b (k * n) (fun l => (k : ℤ) * y l + s l) κ - fc_pt b n y κ| :=
            hL _ _ (fc_pt_cubo b _ _ (hiff.mpr h2)) (fc_pt_cubo b _ _ h2)
        _ ≤ L * ∑ κ, ((fc_beta b κ : ℝ) + 1) / n := by
            gcongr with κ
            exact fc_pt_dist b k n hk hn y s hs κ
        _ = L * (fc_c1 b / n) := by
            rw [fc_c1, div_eq_mul_inv, sum_mul]
            simp only [div_eq_mul_inv]
    · rw [if_neg (mt hiff.mp h2), if_neg h2, sub_zero, abs_zero]
      exact hc1

/-- La diferencia entre la escala k n y k^{d'} veces la escala n. -/
theorem fc_dif (G : (ι → ℝ) → ℝ) (A L : ℝ) (hA0 : 0 ≤ A) (hL0 : 0 ≤ L)
    (hA : ∀ x, fc_cubo x → |G x| ≤ A)
    (hL : ∀ x x', fc_cubo x → fc_cubo x' → |G x - G x'| ≤ L * ∑ κ, |x κ - x' κ|)
    (M : ℕ) (hM : fc_CotaCaja b M) (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    |fc_W b G M (k * n) - (k : ℝ) ^ d' * fc_W b G M n| ≤
      (k : ℝ) ^ d' * ((fc_caja d' ((M * n : ℕ) : ℤ)).card * (L * (fc_c1 b / n)) +
        2 * A * (fc_malos b ((M * n : ℕ) : ℤ) n).card) := by
  rw [fc_descompone b G M hM k n (by omega), fc_repite, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y ∈ fc_caja d' ((M * n : ℕ) : ℤ), ∑ _s ∈ fc_bloque d' k,
        (L * (fc_c1 b / n) + (if y ∈ fc_malos b ((M * n : ℕ) : ℤ) n then 2 * A else 0)) :=
        sum_le_sum fun y hy => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs =>
          fc_termino b G A L hA0 hL0 hA hL k n hk hn _ y s hy hs)
    _ = (k : ℝ) ^ d' * ((fc_caja d' ((M * n : ℕ) : ℤ)).card * (L * (fc_c1 b / n)) +
        2 * A * (fc_malos b ((M * n : ℕ) : ℤ) n).card) := by
        simp only [sum_const, fc_card_bloque, nsmul_eq_mul]
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_mem, sum_const, nsmul_eq_mul]
        have : fc_caja d' ((M * n : ℕ) : ℤ) ∩ fc_malos b ((M * n : ℕ) : ℤ) n =
            fc_malos b ((M * n : ℕ) : ℤ) n := inter_eq_right.mpr (filter_subset _ _)
        rw [this]
        push_cast
        ring

/-- Los malos de la caja son pocos: a lo sumo Σ_κ 4 β_κ (2R + 1)^{d'−1}. -/
theorem fc_card_malos (hrow : ∀ κ, ∃ i, b i κ ≠ 0) (R n : ℕ) :
    (fc_malos b (R : ℤ) n).card * (2 * R + 1) ≤ (∑ κ, 4 * fc_beta b κ) * (2 * R + 1) ^ d' := by
  have hsub : fc_malos b (R : ℤ) n ⊆ univ.biUnion (fun κ =>
      (fc_caja d' (R : ℤ)).filter (fc_enFranja b κ (-(fc_beta b κ : ℤ)) (2 * fc_beta b κ)) ∪
        (fc_caja d' (R : ℤ)).filter (fc_enFranja b κ ((n : ℤ) - fc_beta b κ) (2 * fc_beta b κ))) := by
    intro y hy
    rw [fc_malos, mem_filter] at hy
    obtain ⟨hyc, κ, hκ⟩ := hy
    rw [mem_biUnion]
    refine ⟨κ, mem_univ _, ?_⟩
    rw [mem_union, mem_filter, mem_filter]
    tauto
  have hc : (fc_malos b (R : ℤ) n).card ≤ ∑ κ,
      (((fc_caja d' (R : ℤ)).filter (fc_enFranja b κ (-(fc_beta b κ : ℤ)) (2 * fc_beta b κ))).card +
        ((fc_caja d' (R : ℤ)).filter (fc_enFranja b κ ((n : ℤ) - fc_beta b κ) (2 * fc_beta b κ))).card) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun κ _ => card_union_le _ _))
  calc (fc_malos b (R : ℤ) n).card * (2 * R + 1)
      ≤ (∑ κ, (((fc_caja d' (R : ℤ)).filter (fc_enFranja b κ (-(fc_beta b κ : ℤ)) (2 * fc_beta b κ))).card +
        ((fc_caja d' (R : ℤ)).filter
          (fc_enFranja b κ ((n : ℤ) - fc_beta b κ) (2 * fc_beta b κ))).card)) * (2 * R + 1) :=
        Nat.mul_le_mul_right _ hc
    _ = ∑ κ, (((fc_caja d' (R : ℤ)).filter
          (fc_enFranja b κ (-(fc_beta b κ : ℤ)) (2 * fc_beta b κ))).card * (2 * R + 1) +
        ((fc_caja d' (R : ℤ)).filter
          (fc_enFranja b κ ((n : ℤ) - fc_beta b κ) (2 * fc_beta b κ))).card * (2 * R + 1)) := by
        rw [sum_mul]
        exact sum_congr rfl fun κ _ => by ring
    _ ≤ ∑ κ, (2 * fc_beta b κ * (2 * R + 1) ^ d' + 2 * fc_beta b κ * (2 * R + 1) ^ d') := by
        refine sum_le_sum fun κ _ => ?_
        obtain ⟨i₀, hi₀⟩ := hrow κ
        exact add_le_add (fc_franja b κ i₀ hi₀ _ _ R) (fc_franja b κ i₀ hi₀ _ _ R)
    _ = (∑ κ, 4 * fc_beta b κ) * (2 * R + 1) ^ d' := by
        rw [sum_mul]
        exact sum_congr rfl fun κ _ => by ring

/-- El paso: |w_{k n} − w_n| ≤ C/n, uniforme en k. -/
theorem fc_paso (G : (ι → ℝ) → ℝ) (A L : ℝ) (hA0 : 0 ≤ A) (hL0 : 0 ≤ L)
    (hA : ∀ x, fc_cubo x → |G x| ≤ A)
    (hL : ∀ x x', fc_cubo x → fc_cubo x' → |G x - G x'| ≤ L * ∑ κ, |x κ - x' κ|)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : fc_CotaCaja b M) (hrow : ∀ κ, ∃ i, b i κ ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      |fc_W b G M (k * n) / ((k * n : ℕ) : ℝ) ^ d' - fc_W b G M n / (n : ℝ) ^ d'| ≤ C / n := by
  have hc1 : 0 ≤ fc_c1 b := sum_nonneg fun κ _ => by positivity
  set E : ℝ := ∑ κ, 4 * (fc_beta b κ : ℝ) with hE
  have hE0 : 0 ≤ E := sum_nonneg fun κ _ => by positivity
  refine ⟨((2 * M + 1 : ℝ)) ^ d' * (L * fc_c1 b + 2 * A * E), by positivity, fun k n hk hn => ?_⟩
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hd := fc_dif b G A L hA0 hL0 hA hL M hM k n hk hn
  set Z : ℝ := ((fc_caja d' ((M * n : ℕ) : ℤ)).card : ℝ) with hZ
  set B : ℝ := ((fc_malos b ((M * n : ℕ) : ℤ) n).card : ℝ) with hB
  have hgr : (2 * ((M * n : ℕ) : ℝ) + 1) ≤ (2 * M + 1) * n := by push_cast; nlinarith
  have hZb : Z ≤ (2 * M + 1 : ℝ) ^ d' * (n : ℝ) ^ d' := by
    rw [hZ, fc_card_caja, ← mul_pow]
    push_cast
    gcongr
    push_cast at hgr
    exact hgr
  have hBb : B * n ≤ E * ((2 * M + 1 : ℝ) ^ d' * (n : ℝ) ^ d') := by
    have h := fc_card_malos b hrow (M * n) n
    have h' : B * (2 * ((M * n : ℕ) : ℝ) + 1) ≤ E * (2 * ((M * n : ℕ) : ℝ) + 1) ^ d' := by
      rw [hB, hE]
      exact_mod_cast h
    calc B * n ≤ B * (2 * ((M * n : ℕ) : ℝ) + 1) := by
          gcongr
          push_cast
          nlinarith
      _ ≤ E * (2 * ((M * n : ℕ) : ℝ) + 1) ^ d' := h'
      _ ≤ E * ((2 * M + 1 : ℝ) ^ d' * (n : ℝ) ^ d') := by
          rw [← mul_pow]
          gcongr
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hkd : (0 : ℝ) < (k : ℝ) ^ d' := by positivity
  have hnd : (0 : ℝ) < (n : ℝ) ^ d' := by positivity
  have e : fc_W b G M (k * n) / ((k * n : ℕ) : ℝ) ^ d' - fc_W b G M n / (n : ℝ) ^ d' =
      (fc_W b G M (k * n) - (k : ℝ) ^ d' * fc_W b G M n) / ((k : ℝ) ^ d' * (n : ℝ) ^ d') := by
    push_cast
    rw [mul_pow]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos hkd hnd), div_le_div_iff₀ (mul_pos hkd hnd) hnr]
  calc |fc_W b G M (k * n) - (k : ℝ) ^ d' * fc_W b G M n| * n
      ≤ (k : ℝ) ^ d' * (Z * (L * (fc_c1 b / n)) + 2 * A * B) * n := by gcongr
    _ = (k : ℝ) ^ d' * (Z * (L * fc_c1 b) + 2 * A * (B * n)) := by field_simp; ring
    _ ≤ (k : ℝ) ^ d' * ((2 * M + 1 : ℝ) ^ d' * (n : ℝ) ^ d' * (L * fc_c1 b) +
          2 * A * (E * ((2 * M + 1 : ℝ) ^ d' * (n : ℝ) ^ d'))) := by
        gcongr
    _ = (2 * M + 1 : ℝ) ^ d' * (L * fc_c1 b + 2 * A * E) * ((k : ℝ) ^ d' * (n : ℝ) ^ d') := by ring

/-- Las sumas de Riemann normalizadas convergen. -/
theorem fc_nucleo (G : (ι → ℝ) → ℝ) (A L : ℝ) (hA0 : 0 ≤ A) (hL0 : 0 ≤ L)
    (hA : ∀ x, fc_cubo x → |G x| ≤ A)
    (hL : ∀ x x', fc_cubo x → fc_cubo x' → |G x - G x'| ≤ L * ∑ κ, |x κ - x' κ|)
    (M : ℕ) (hM1 : 1 ≤ M) (hM : fc_CotaCaja b M) (hrow : ∀ κ, ∃ i, b i κ ≠ 0) :
    ∃ w, Tendsto (fun m : ℕ => fc_W b G M m / (m : ℝ) ^ d') atTop (𝓝 w) := by
  obtain ⟨C, hC0, hC⟩ := fc_paso b G A L hA0 hL0 hA hL M hM1 hM hrow
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨N + 1, fun m hm n hn => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have h1 := hC n m hn1 hm1
  have h2 := hC m n hm1 hn1
  rw [mul_comm m n] at h2
  have hmr : ((N : ℝ) + 1) ≤ m := by exact_mod_cast hm
  have hnr : ((N : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hb1 : C / m ≤ C / ((N : ℝ) + 1) := div_le_div_of_nonneg_left hC0 hN1 hmr
  have hb2 : C / n ≤ C / ((N : ℝ) + 1) := div_le_div_of_nonneg_left hC0 hN1 hnr
  have hlt : 2 * (C / ((N : ℝ) + 1)) < ε := by
    rw [div_lt_iff₀ hε] at hN
    rw [← mul_div_assoc, div_lt_iff₀ hN1]
    nlinarith
  rw [Real.dist_eq]
  calc _ ≤ |fc_W b G M (n * m) / ((n * m : ℕ) : ℝ) ^ d' - fc_W b G M m / (m : ℝ) ^ d'| +
        |fc_W b G M (n * m) / ((n * m : ℕ) : ℝ) ^ d' - fc_W b G M n / (n : ℝ) ^ d'| := by
        rw [abs_sub_comm (fc_W b G M (n * m) / ((n * m : ℕ) : ℝ) ^ d') _]
        exact abs_sub_le _ _ _
    _ ≤ C / m + C / n := add_le_add h1 h2
    _ < ε := by linarith

end Nucleo

/-! ## 7. Álgebra lineal de la red entera -/

/-- Vectores enteros independientes sobre ℤ lo son sobre ℝ. -/
theorem fc_indep_real {ι : Type*} [Fintype ι] {d' : ℕ} (b : Fin d' → ι → ℤ)
    (hb : LinearIndependent ℤ b) : LinearIndependent ℝ (fun i κ => (b i κ : ℝ)) := by
  have hQ : LinearIndependent ℚ (fun i κ => (b i κ : ℚ)) := by
    let f : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
      { toFun := fun z κ => (z κ : ℚ)
        map_add' := fun x y => by funext κ; simp
        map_smul' := fun r x => by funext κ; simp }
    have hf : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro z hz
      funext κ
      have := congrFun hz κ
      simpa [f] using this
    have h1 : LinearIndependent ℤ (fun i κ => (b i κ : ℚ)) := hb.map' f hf
    exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp h1
  rw [Fintype.linearIndependent_iff] at hQ ⊢
  intro g hg i
  have key : ∀ φ : Module.Dual ℚ ℝ, φ (g i) = 0 := by
    intro φ
    refine hQ (fun j => φ (g j)) ?_ i
    funext κ
    have hκ := congrFun hg κ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hκ ⊢
    have h0 : φ (∑ j, g j * (b j κ : ℝ)) = 0 := by rw [hκ, map_zero]
    rw [map_sum] at h0
    rw [← h0]
    refine sum_congr rfl fun j _ => ?_
    have e : g j * (b j κ : ℝ) = (b j κ : ℚ) • g j := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [e, map_smul, smul_eq_mul, mul_comm]
  exact (Module.forall_dual_apply_eq_zero_iff ℚ (g i)).mp key

/-- Una base independiente sobre ℝ da la cota de caja. -/
theorem fc_caja_cota {ι : Type*} [Fintype ι] {d' : ℕ} (b : Fin d' → ι → ℤ)
    (hR : LinearIndependent ℝ (fun i κ => (b i κ : ℝ))) : ∃ M : ℕ, 1 ≤ M ∧ fc_CotaCaja b M := by
  classical
  let Bt : Matrix ι (Fin d') ℝ := Matrix.of fun κ i => (b i κ : ℝ)
  have hker : LinearMap.ker Bt.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h := Fintype.linearIndependent_iff.mp hR y
    funext i
    refine h ?_ i
    funext κ
    have := congrFun hy κ
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Bt, Matrix.of_apply,
      Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl fun j _ => by ring
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective Bt.mulVecLin hker
  set K : ℝ := ∑ i, ∑ κ, |g (fun j => if κ = j then 1 else 0) i| with hK
  have hK0 : 0 ≤ K := sum_nonneg fun i _ => sum_nonneg fun κ _ => abs_nonneg _
  refine ⟨⌈K⌉₊ + 1, by omega, fun m y hy i => ?_⟩
  have hyi : (y i : ℝ) = ∑ κ, (fc_B b y κ : ℝ) * g (fun j => if κ = j then 1 else 0) i := by
    have h1 : (fun l => (y l : ℝ)) = g (Bt.mulVecLin fun l => (y l : ℝ)) := by
      rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
    have h2 : Bt.mulVecLin (fun l => (y l : ℝ)) = fun κ => (fc_B b y κ : ℝ) := by
      funext κ
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Bt, Matrix.of_apply, fc_B]
      push_cast
      exact sum_congr rfl fun j _ => by ring
    have h3 := congrFun h1 i
    rw [h2, LinearMap.pi_apply_eq_sum_univ g] at h3
    rw [h3, Finset.sum_apply]
    exact sum_congr rfl fun κ _ => by rw [Pi.smul_apply, smul_eq_mul]
  have hb : ∀ κ, |(fc_B b y κ : ℝ)| ≤ m := by
    intro κ
    have h1 : (0 : ℝ) ≤ fc_B b y κ := by exact_mod_cast (hy κ).1
    have h2 : (fc_B b y κ : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (hy κ).2
    rw [abs_of_nonneg h1]
    linarith
  have hle : |(y i : ℝ)| ≤ m * K := by
    rw [hyi]
    calc |∑ κ, (fc_B b y κ : ℝ) * g (fun j => if κ = j then 1 else 0) i|
        ≤ ∑ κ, |(fc_B b y κ : ℝ) * g (fun j => if κ = j then 1 else 0) i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ κ, (m : ℝ) * |g (fun j => if κ = j then 1 else 0) i| := by
          refine sum_le_sum fun κ _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hb κ) (abs_nonneg _)
      _ = m * ∑ κ, |g (fun j => if κ = j then 1 else 0) i| := by rw [mul_sum]
      _ ≤ m * K := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [hK]
          exact single_le_sum (f := fun i => ∑ κ, |g (fun j => if κ = j then 1 else 0) i|)
            (fun i _ => sum_nonneg fun κ _ => abs_nonneg _) (mem_univ i)
  have hKc : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil K]
  have : |(y i : ℝ)| ≤ (((⌈K⌉₊ + 1) * m : ℕ) : ℝ) := by
    push_cast
    calc |(y i : ℝ)| ≤ m * K := hle
      _ ≤ m * ((⌈K⌉₊ : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          push_cast at hKc
          exact hKc
      _ = ((⌈K⌉₊ : ℝ) + 1) * m := by ring
  exact_mod_cast this

/-! ## 8. Las redes de casillas como redes enteras -/

/-- Las coordenadas enteras de un índice: fila y columna de cada casilla y cada etiqueta. -/
def fc_coord {c a n : ℕ} (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n)) : (Fin c × Fin 2) ⊕ Fin a → ℤ
  | .inl v => ![(((z.1 v.1).1 : ℕ) : ℤ), (((z.1 v.1).2 : ℕ) : ℤ)] v.2
  | .inr t => ((z.2 t : ℕ) : ℤ)

theorem fc_idx_cf (F : Fam) (i j : ℤ) : ((idx F i j : ℤ) : ℝ) = cf F 0 * i + cf F 1 * j := by
  cases F <;> (simp [idx, cf]; try ring)

theorem fc_suma_ind {c a : ℕ} (f : (Fin c × Fin 2) ⊕ Fin a → ℝ) :
    ∑ v, f v = ∑ γ : Fin c, (f (.inl (γ, 0)) + f (.inl (γ, 1))) + ∑ t, f (.inr t) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

/-- Una igualdad se cumple si y sólo si su forma se anula en las coordenadas. -/
theorem fc_cumple_iff {c a n : ℕ} (E : IgualdadRC c a) (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n)) :
    E.cumple z ↔ ∑ v, E.forma v * (fc_coord z v : ℝ) = 0 := by
  rw [fc_suma_ind]
  cases E with
  | cc F α β =>
    simp only [IgualdadRC.cumple, IgualdadRC.forma, fc_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, zero_mul, sum_const_zero, add_zero, sub_mul, ite_mul, sum_add_distrib,
      sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← @Int.cast_inj ℝ, fc_idx_cf, fc_idx_cf]
    push_cast
    constructor <;> intro h <;> linarith
  | ce F α t =>
    simp only [IgualdadRC.cumple, IgualdadRC.forma, fc_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true, neg_mul,
      one_mul]
    rw [← @Int.cast_inj ℝ, fc_idx_cf]
    push_cast
    constructor <;> intro h <;> linarith
  | ee t u =>
    simp only [IgualdadRC.cumple, IgualdadRC.forma, fc_coord, zero_mul, sum_const_zero, add_zero,
      zero_add, sub_mul, ite_mul, one_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    rw [sub_eq_zero]
    constructor
    · intro h; rw [h]
    · intro h; exact Fin.ext (by exact_mod_cast h)

theorem fc_coord_inj {c a n : ℕ} {z z' : (Fin c → Fin n × Fin n) × (Fin a → Fin n)}
    (h : fc_coord z = fc_coord z') : z = z' := by
  have h1 : ∀ α, z.1 α = z'.1 α := by
    intro α
    have e0 := congrFun h (.inl (α, 0))
    have e1 := congrFun h (.inl (α, 1))
    simp only [fc_coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Nat.cast_inj,
      Fin.val_inj] at e0 e1
    exact Prod.ext e0 e1
  have h2 : ∀ t, z.2 t = z'.2 t := by
    intro t
    have e := congrFun h (.inr t)
    simp only [fc_coord, Nat.cast_inj, Fin.val_inj] at e
    exact e
  exact Prod.ext (funext h1) (funext h2)

/-- La matriz de las igualdades de una red. -/
noncomputable def fc_A (ρ : RedCasillas) : Matrix (Fin ρ.ecs.length) ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a) ℝ :=
  Matrix.of fun i => (ρ.ecs.get i).forma

/-- La red entera de las soluciones de las igualdades. -/
def fc_Gam (ρ : RedCasillas) : Submodule ℤ ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ) where
  carrier := {z | ∀ i, ∑ v, fc_A ρ i v * (z v : ℝ) = 0}
  add_mem' := by
    intro x y hx hy i
    simp only [Set.mem_setOf_eq, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib] at hx hy ⊢
    rw [hx i, hy i, add_zero]
  zero_mem' := by
    intro i
    simp
  smul_mem' := by
    intro r x hx i
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, Int.cast_mul] at hx ⊢
    have : ∑ v, fc_A ρ i v * ((r : ℝ) * (x v : ℝ)) = (r : ℝ) * ∑ v, fc_A ρ i v * (x v : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [this, hx i, mul_zero]

/-- Un índice está en la red si y sólo si sus coordenadas están en la red entera. -/
theorem fc_mem_indices (ρ : RedCasillas) (n : ℕ) (z : (Fin ρ.c → Fin n × Fin n) × (Fin ρ.a → Fin n)) :
    z ∈ ρ.indices n ↔ fc_coord z ∈ fc_Gam ρ := by
  classical
  simp only [RedCasillas.indices, mem_filter, mem_univ, true_and]
  constructor
  · intro h i
    exact (fc_cumple_iff _ z).mp (h _ (List.get_mem _ _))
  · intro h E hE
    obtain ⟨i, rfl⟩ := List.get_of_mem hE
    exact (fc_cumple_iff _ z).mpr (h i)

/-- El rango entero de la red no pasa del exponente d. -/
theorem fc_dim (ρ : RedCasillas) (hρ : ρ.Bien) {d' : ℕ} (b : Fin d' → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ)
    (hb : LinearIndependent ℤ b) (hmem : ∀ i, b i ∈ fc_Gam ρ) : d' ≤ ρ.d := by
  have hR := fc_indep_real b hb
  set f := (fc_A ρ).mulVecLin with hf
  have hker : ∀ i, (fun κ => (b i κ : ℝ)) ∈ LinearMap.ker f := by
    intro i
    rw [LinearMap.mem_ker]
    funext j
    simp only [hf, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact hmem i j
  have hli : LinearIndependent ℝ (fun i => (⟨fun κ => (b i κ : ℝ), hker i⟩ : LinearMap.ker f)) :=
    LinearIndependent.of_comp (LinearMap.ker f).subtype hR
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 : Module.finrank ℝ (LinearMap.range f) = ρ.rango := by
    show Matrix.rank (fc_A ρ) = ρ.rango
    rw [Matrix.rank_eq_finrank_span_row]
    rfl
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod] at h2
  simp only [Fintype.card_fin] at h2
  have := hρ.1
  omega

/-- El vector (1, …, 1) está en la red entera: las etiquetas son axiales. -/
theorem fc_uno_mem (ρ : RedCasillas) (hρ : ρ.Bien) : (fun _ => (1 : ℤ)) ∈ fc_Gam ρ := by
  classical
  let z1 : (Fin ρ.c → Fin 2 × Fin 2) × (Fin ρ.a → Fin 2) := (fun _ => (1, 1), fun _ => 1)
  have hz : z1 ∈ ρ.indices 2 := by
    simp only [RedCasillas.indices, mem_filter, mem_univ, true_and]
    intro E hE
    cases E with
    | cc F α β => rfl
    | ce F α t =>
      rcases hρ.2 _ hE F α t rfl with h | h <;> subst h <;> rfl
    | ee t u => rfl
  have h := (fc_mem_indices ρ 2 z1).mp hz
  have e : fc_coord z1 = fun _ => (1 : ℤ) := by
    funext v
    rcases v with ⟨α, e⟩ | t
    · fin_cases e <;> rfl
    · rfl
  rwa [e] at h

/-- El índice de un punto con coordenadas en [0, n). -/
def fc_indice {c a n : ℕ} (x : (Fin c × Fin 2) ⊕ Fin a → ℤ) (h : ∀ κ, (x κ).toNat < n) :
    (Fin c → Fin n × Fin n) × (Fin a → Fin n) :=
  (fun α => (⟨(x (.inl (α, 0))).toNat, h _⟩, ⟨(x (.inl (α, 1))).toNat, h _⟩),
    fun t => ⟨(x (.inr t)).toNat, h _⟩)

theorem fc_coord_indice {c a n : ℕ} (x : (Fin c × Fin 2) ⊕ Fin a → ℤ) (h : ∀ κ, (x κ).toNat < n)
    (h0 : ∀ κ, 0 ≤ x κ) : fc_coord (fc_indice x h) = x := by
  funext κ
  rcases κ with ⟨α, e⟩ | t
  · fin_cases e <;> simp [fc_coord, fc_indice, Int.toNat_of_nonneg (h0 _)]
  · simp [fc_coord, fc_indice, Int.toNat_of_nonneg (h0 _)]

theorem fc_coord_rango {c a n : ℕ} (z : (Fin c → Fin n × Fin n) × (Fin a → Fin n))
    (κ : (Fin c × Fin 2) ⊕ Fin a) : 0 ≤ fc_coord z κ ∧ fc_coord z κ ≤ (n : ℤ) - 1 := by
  rcases κ with ⟨α, e⟩ | t
  · have h1 := (z.1 α).1.isLt
    have h2 := (z.1 α).2.isLt
    fin_cases e <;> simp [fc_coord] <;> omega
  · have := (z.2 t).isLt
    simp only [fc_coord]
    omega

/-- La suma sobre los índices de la red es la suma sobre los puntos enteros de la base. -/
theorem fc_suma_indices (ρ : RedCasillas) {d' : ℕ} (b : Fin d' → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ)
    (M : ℕ) (hM : fc_CotaCaja b M)
    (hmem : ∀ y : Fin d' → ℤ, (fun κ => fc_B b y κ) ∈ fc_Gam ρ)
    (hspan : ∀ z ∈ fc_Gam ρ, ∃ y : Fin d' → ℤ, z = fun κ => fc_B b y κ)
    (huniq : ∀ y y' : Fin d' → ℤ, (fun κ => fc_B b y κ) = (fun κ => fc_B b y' κ) → y = y')
    (H : ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ) → ℝ) (n : ℕ) :
    ∑ z ∈ ρ.indices n, H (fc_coord z) = ∑ y ∈ fc_Y b M n, H (fun κ => fc_B b y κ) := by
  classical
  have hz : ∀ z ∈ ρ.indices n, fc_coord z ∈ fc_Gam ρ := fun z hz => (fc_mem_indices ρ n z).mp hz
  have hbd : ∀ y ∈ fc_Y b M n, ∀ κ, (fc_B b y κ).toNat < n := by
    intro y hy κ
    have := (mem_filter.mp hy).2 κ
    omega
  have hnn : ∀ y ∈ fc_Y b M n, ∀ κ, 0 ≤ fc_B b y κ := fun y hy κ => ((mem_filter.mp hy).2 κ).1
  refine sum_bij' (fun z hz' => Classical.choose (hspan _ (hz z hz')))
    (fun y hy => fc_indice (fun κ => fc_B b y κ) (hbd y hy)) ?_ ?_ ?_ ?_ ?_
  · intro z hz'
    have hc := Classical.choose_spec (hspan _ (hz z hz'))
    have hCm : fc_Cm b n (Classical.choose (hspan _ (hz z hz'))) := by
      intro κ
      rw [← congrFun hc κ]
      exact fc_coord_rango z κ
    refine mem_filter.mpr ⟨?_, hCm⟩
    unfold fc_caja
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_Icc, ← abs_le]
    exact hM n _ hCm i
  · intro y hy
    rw [fc_mem_indices, fc_coord_indice _ _ (hnn y hy)]
    exact hmem y
  · intro z hz'
    apply fc_coord_inj
    rw [fc_coord_indice _ _ (fun κ => by
      rw [← congrFun (Classical.choose_spec (hspan _ (hz z hz'))) κ]; exact (fc_coord_rango z κ).1)]
    exact (Classical.choose_spec (hspan _ (hz z hz'))).symm
  · intro y hy
    apply huniq
    have hc := Classical.choose_spec (hspan _ (hz _
      ((fc_mem_indices ρ n (fc_indice (fun κ => fc_B b y κ) (hbd y hy))).mpr
        (by rw [fc_coord_indice _ _ (hnn y hy)]; exact hmem y))))
    rw [← hc, fc_coord_indice _ _ (hnn y hy)]
  · intro z hz'
    rw [← Classical.choose_spec (hspan _ (hz z hz'))]

/-! ## 9. El límite de una red de casillas -/

/-- |∏ f| ≤ B^{|s|} si |f| ≤ B. -/
theorem fc_abs_prod_le {α : Type*} (s : Finset α) (f : α → ℝ) (B : ℝ) (hf : ∀ k ∈ s, |f k| ≤ B) :
    |∏ k ∈ s, f k| ≤ B ^ s.card := by
  rw [abs_prod]
  calc ∏ k ∈ s, |f k| ≤ ∏ _k ∈ s, B := prod_le_prod (fun _ _ => abs_nonneg _) hf
    _ = B ^ s.card := prod_const _

/-- Diferencia de dos productos acotados. -/
theorem fc_prod_dif {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hf : ∀ k ∈ s, |f k| ≤ B) (hg : ∀ k ∈ s, |g k| ≤ B) :
    |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ B ^ s.card * ∑ k ∈ s, |f k - g k| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, card_insert_of_not_mem ha]
    have hfs : ∀ k ∈ s, |f k| ≤ B := fun k hk => hf k (mem_insert_of_mem hk)
    have hgs : ∀ k ∈ s, |g k| ≤ B := fun k hk => hg k (mem_insert_of_mem hk)
    have ih' := ih hfs hgs
    have hPf := fc_abs_prod_le s f B hfs
    have hga := hg a (mem_insert_self a s)
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hS : 0 ≤ ∑ k ∈ s, |f k - g k| := sum_nonneg fun _ _ => abs_nonneg _
    have hBs : 0 ≤ B ^ s.card := pow_nonneg hB0 _
    calc |f a * ∏ k ∈ s, f k - g a * ∏ k ∈ s, g k|
        = |(f a - g a) * ∏ k ∈ s, f k + g a * (∏ k ∈ s, f k - ∏ k ∈ s, g k)| := by
          congr 1
          ring
      _ ≤ |f a - g a| * B ^ s.card + B * (B ^ s.card * ∑ k ∈ s, |f k - g k|) := by
          refine (abs_add _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hPf (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul hga ih' (abs_nonneg _) hB0
      _ ≤ B ^ (s.card + 1) * (|f a - g a| + ∑ k ∈ s, |f k - g k|) := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hB) hBs) (abs_nonneg (f a - g a))]

/-- El producto de las lecturas del perfil en un punto. -/
noncomputable def fc_G (ρ : RedCasillas) (p : ℝ → ℝ → ℝ) (x : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℝ) : ℝ :=
  ∏ k : Fin ρ.r, p (x (.inl (ρ.lee k, 0))) (x (.inl (ρ.lee k, 1)))

/-- Cotas del perfil y del producto de sus lecturas en el cubo. -/
theorem fc_G_cotas (ρ : RedCasillas) (p : ℝ → ℝ → ℝ) (Lp : ℝ)
    (hLp : ∀ x y x' y' : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x' ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 → |p x y - p x' y'| ≤ Lp * (|x - x'| + |y - y'|)) :
    ∃ Bp : ℝ, 1 ≤ Bp ∧ (∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |p x y| + 1 ≤ Bp) ∧
      (∀ x, fc_cubo x → |fc_G ρ p x| ≤ Bp ^ ρ.r) ∧
      ∀ x x', fc_cubo x → fc_cubo x' →
        |fc_G ρ p x - fc_G ρ p x'| ≤ Bp ^ ρ.r * (max Lp 0 * (2 * ρ.r)) * ∑ κ, |x κ - x' κ| := by
  classical
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp : ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |p x y| + 1 ≤ |p 0 0| + 2 * max Lp 0 + 1 := by
    intro x y hx hy
    have h1 := hLp x y 0 0 hx hy h0 h0
    have hx1 : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
    have hy1 : |y - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2
    have h2 : Lp * (|x - 0| + |y - 0|) ≤ max Lp 0 * 2 := by
      calc Lp * (|x - 0| + |y - 0|) ≤ max Lp 0 * (|x - 0| + |y - 0|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max Lp 0 * 2 := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    have h3 : |p x y| ≤ |p 0 0| + |p x y - p 0 0| := by
      have := abs_add (p 0 0) (p x y - p 0 0)
      rwa [add_sub_cancel] at this
    linarith
  set Bp := |p 0 0| + 2 * max Lp 0 + 1 with hBp
  have hBp1 : 1 ≤ Bp := by
    have := le_max_right Lp 0
    have := abs_nonneg (p 0 0)
    linarith
  have hcub : ∀ x : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℝ, fc_cubo x → ∀ v, x v ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx v => ⟨(hx v).1, (hx v).2⟩
  have hpB : ∀ x : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℝ, fc_cubo x → ∀ k : Fin ρ.r,
      |p (x (.inl (ρ.lee k, 0))) (x (.inl (ρ.lee k, 1)))| ≤ Bp := by
    intro x hx k
    have := hp _ _ (hcub x hx (.inl (ρ.lee k, 0))) (hcub x hx (.inl (ρ.lee k, 1)))
    linarith
  refine ⟨Bp, hBp1, hp, fun x hx => ?_, fun x x' hx hx' => ?_⟩
  · have := fc_abs_prod_le (univ : Finset (Fin ρ.r)) _ Bp (fun k _ => hpB x hx k)
    rwa [card_univ, Fintype.card_fin] at this
  · have h1 := fc_prod_dif (univ : Finset (Fin ρ.r)) _ _ Bp hBp1 (fun k _ => hpB x hx k)
      (fun k _ => hpB x' hx' k)
    rw [card_univ, Fintype.card_fin] at h1
    unfold fc_G
    refine h1.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_trans zero_le_one hBp1) _)
    have hsing : ∀ v, |x v - x' v| ≤ ∑ κ, |x κ - x' κ| :=
      fun v => single_le_sum (f := fun κ => |x κ - x' κ|) (fun κ _ => abs_nonneg _) (mem_univ v)
    calc ∑ k : Fin ρ.r, |p (x (.inl (ρ.lee k, 0))) (x (.inl (ρ.lee k, 1))) -
          p (x' (.inl (ρ.lee k, 0))) (x' (.inl (ρ.lee k, 1)))|
        ≤ ∑ _k : Fin ρ.r, max Lp 0 * (2 * ∑ κ, |x κ - x' κ|) := by
          refine sum_le_sum fun k _ => ?_
          refine (hLp _ _ _ _ (hcub x hx _) (hcub x hx _) (hcub x' hx' _) (hcub x' hx' _)).trans ?_
          calc Lp * (|x (.inl (ρ.lee k, 0)) - x' (.inl (ρ.lee k, 0))| +
                |x (.inl (ρ.lee k, 1)) - x' (.inl (ρ.lee k, 1))|)
              ≤ max Lp 0 * (|x (.inl (ρ.lee k, 0)) - x' (.inl (ρ.lee k, 0))| +
                |x (.inl (ρ.lee k, 1)) - x' (.inl (ρ.lee k, 1))|) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ ≤ max Lp 0 * (2 * ∑ κ, |x κ - x' κ|) := by
                apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
                linarith [hsing (.inl (ρ.lee k, 0)), hsing (.inl (ρ.lee k, 1))]
      _ = max Lp 0 * (2 * ρ.r) * ∑ κ, |x κ - x' κ| := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Límite de n^{d'}/n^d con d' ≤ d. -/
theorem fc_cociente (d' d : ℕ) (h : d' ≤ d) :
    ∃ ℓ : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ d' / (n : ℝ) ^ d) atTop (𝓝 ℓ) := by
  rcases Nat.lt_or_ge d' d with hlt | hge
  · refine ⟨0, ?_⟩
    have hk : d - d' ≠ 0 := by omega
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (d - d'))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have e : (n : ℝ) ^ d = (n : ℝ) ^ (d - d') * (n : ℝ) ^ d' := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    field_simp
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have : d' = d := le_antisymm h hge
    rw [this, div_self (pow_ne_zero _ hnr)]

/-- lem:centered-mesh con límite ordinario: cada red de casillas bien formada converge. -/
theorem limiteCasillas : LeyLimiteCasillas := by
  intro ρ hρ p P hP
  classical
  obtain ⟨d', bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a)) (fc_Gam ρ)
  set b : Fin d' → (Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℤ := fun i => ((bas i : fc_Gam ρ) : _ → ℤ) with hbdef
  have hbmem : ∀ i, b i ∈ fc_Gam ρ := fun i => (bas i).2
  have hbind : LinearIndependent ℤ b :=
    bas.linearIndependent.map' (fc_Gam ρ).subtype (Submodule.ker_subtype _)
  have hBsum : ∀ y : Fin d' → ℤ, (fun κ => fc_B b y κ) = ∑ i, y i • b i := by
    intro y
    funext κ
    simp [fc_B, Finset.sum_apply, smul_eq_mul]
  have hmem : ∀ y : Fin d' → ℤ, (fun κ => fc_B b y κ) ∈ fc_Gam ρ := by
    intro y
    rw [hBsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbmem i)
  have hspan : ∀ z ∈ fc_Gam ρ, ∃ y : Fin d' → ℤ, z = fun κ => fc_B b y κ := by
    intro z hz
    refine ⟨fun i => bas.repr ⟨z, hz⟩ i, ?_⟩
    rw [hBsum]
    have := congrArg Subtype.val (bas.sum_repr ⟨z, hz⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  have huniq : ∀ y y' : Fin d' → ℤ, (fun κ => fc_B b y κ) = (fun κ => fc_B b y' κ) → y = y' := by
    intro y y' h
    rw [hBsum, hBsum] at h
    have h2 : ∑ i, (y - y') i • b i = 0 := by
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self]
    funext i
    have := Fintype.linearIndependent_iff.mp hbind (y - y') h2 i
    rwa [Pi.sub_apply, sub_eq_zero] at this
  have hd' : d' ≤ ρ.d := fc_dim ρ hρ b hbind hbmem
  have hrow : ∀ κ, ∃ i, b i κ ≠ 0 := by
    obtain ⟨y₁, hy₁⟩ := hspan _ (fc_uno_mem ρ hρ)
    intro κ
    by_contra hc
    push_neg at hc
    have := congrFun hy₁ κ
    simp [fc_B, hc] at this
  obtain ⟨M, hM1, hM⟩ := fc_caja_cota b (fc_indep_real b hbind)
  obtain ⟨⟨Lp, hLp⟩, hPp⟩ := hP
  obtain ⟨Bp, hBp1, hpB, hGA, hGL⟩ := fc_G_cotas ρ p Lp hLp
  have hBp0 : 0 ≤ Bp := le_trans zero_le_one hBp1
  obtain ⟨w, hw⟩ := fc_nucleo b (fc_G ρ p) (Bp ^ ρ.r) (Bp ^ ρ.r * (max Lp 0 * (2 * ρ.r)))
    (pow_nonneg hBp0 _) (mul_nonneg (pow_nonneg hBp0 _)
      (mul_nonneg (le_max_right _ _) (by positivity))) hGA hGL M hM1 hM hrow
  obtain ⟨ℓ, hℓ⟩ := fc_cociente d' ρ.d hd'
  -- la red con las lecturas de la tabla
  have hval : ∀ n : ℕ, ρ.valorRC P n = ρ.peso * (∑ z ∈ ρ.indices n, ∏ k : Fin ρ.r,
      P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2) / (n : ℝ) ^ ρ.d := by
    intro n
    simp only [RedCasillas.valorRC, ReinasExistencia.normalizada, ReinasOperador.red, mul_sum]
  -- la red con las lecturas del perfil en los centros
  have hW : ∀ n : ℕ, fc_W b (fc_G ρ p) M n = ∑ z ∈ ρ.indices n, ∏ k : Fin ρ.r,
      p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n) (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n) := by
    intro n
    have := fc_suma_indices ρ b M hM hmem hspan huniq
      (fun x => fc_G ρ p (fun κ => ((x κ : ℝ) + 1 / 2) / n)) n
    rw [fc_W]
    refine (this.symm.trans (sum_congr rfl fun z _ => ?_))
    simp [fc_G, fc_coord]
  -- número de índices
  have hcard : ∀ n : ℕ, 1 ≤ n → ((ρ.indices n).card : ℝ) ≤ (3 * M : ℝ) ^ d' * (n : ℝ) ^ ρ.d := by
    intro n hn
    have h1 := fc_suma_indices ρ b M hM hmem hspan huniq (fun _ => (1 : ℝ)) n
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    calc ((fc_Y b M n).card : ℝ) ≤ (fc_caja d' ((M * n : ℕ) : ℤ)).card := by
          exact_mod_cast card_filter_le _ _
      _ = (2 * ((M : ℝ) * n) + 1) ^ d' := by rw [fc_card_caja]; push_cast; ring
      _ ≤ (3 * M * n : ℝ) ^ d' := by
          gcongr
          nlinarith
      _ = (3 * M : ℝ) ^ d' * (n : ℝ) ^ d' := by rw [mul_pow]
      _ ≤ (3 * M : ℝ) ^ d' * (n : ℝ) ^ ρ.d := by
          gcongr
          exact hn1
  -- el error de las lecturas
  have herr : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∀ i j : Fin n, (n : ℝ) * |P n i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| ≤
        δ) →
      |ρ.valorRC P n - ρ.peso * (fc_W b (fc_G ρ p) M n / (n : ℝ) ^ ρ.d)| ≤
        |ρ.peso| * ((3 * M : ℝ) ^ d' * (Bp ^ ρ.r * (ρ.r * δ))) := by
    intro n hn δ hδ0 hδ1 hPd
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnd : (0 : ℝ) < (n : ℝ) ^ ρ.d := by positivity
    have hcen : ∀ i : Fin n, ((((i : ℕ) : ℝ) + 1 / 2) / n) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      constructor
      · positivity
      · rw [div_le_one hnr]
        linarith
    have hdif : ∀ i j : Fin n,
        |P n i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| ≤ δ := by
      intro i j
      have h1 := hPd i j
      have h2 : 0 ≤ |P n i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| :=
        abs_nonneg _
      nlinarith
    have hterm : ∀ z ∈ ρ.indices n, |∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
        ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
          (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)| ≤ Bp ^ ρ.r * (ρ.r * δ) := by
      intro z _
      have h1 := fc_prod_dif (univ : Finset (Fin ρ.r))
        (fun k => P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2)
        (fun k => p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
          (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)) Bp hBp1
        (fun k _ => by
          have e1 := hdif (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2
          have e2 := hpB _ _ (hcen (z.1 (ρ.lee k)).1) (hcen (z.1 (ρ.lee k)).2)
          have e3 := abs_sub_abs_le_abs_sub (P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2)
            (p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n) (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))
          dsimp only
          linarith)
        (fun k _ => by
          have e2 := hpB _ _ (hcen (z.1 (ρ.lee k)).1) (hcen (z.1 (ρ.lee k)).2)
          dsimp only
          linarith)
      rw [card_univ, Fintype.card_fin] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hBp0 _))
      calc ∑ k : Fin ρ.r, |P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
            p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n) (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n)|
          ≤ ∑ _k : Fin ρ.r, δ := sum_le_sum fun k _ => hdif _ _
        _ = ρ.r * δ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hval n, hW n, mul_div_assoc, ← mul_sub, ← sub_div, ← sum_sub_distrib, abs_mul, abs_div,
      abs_of_pos hnd]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [div_le_iff₀ hnd]
    calc |∑ z ∈ ρ.indices n, (∏ k : Fin ρ.r, P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2 -
          ∏ k : Fin ρ.r, p (((((z.1 (ρ.lee k)).1 : ℕ) : ℝ) + 1 / 2) / n)
            (((((z.1 (ρ.lee k)).2 : ℕ) : ℝ) + 1 / 2) / n))|
        ≤ ∑ _z ∈ ρ.indices n, Bp ^ ρ.r * (ρ.r * δ) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      _ = ((ρ.indices n).card : ℝ) * (Bp ^ ρ.r * (ρ.r * δ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (3 * M : ℝ) ^ d' * (n : ℝ) ^ ρ.d * (Bp ^ ρ.r * (ρ.r * δ)) :=
          mul_le_mul_of_nonneg_right (hcard n hn) (by positivity)
      _ = (3 * M : ℝ) ^ d' * (Bp ^ ρ.r * (ρ.r * δ)) * (n : ℝ) ^ ρ.d := by ring
  refine ⟨ρ.peso * w * ℓ, ?_⟩
  have hmain : Tendsto (fun n : ℕ => ρ.peso * (fc_W b (fc_G ρ p) M n / (n : ℝ) ^ d') *
      ((n : ℝ) ^ d' / (n : ℝ) ^ ρ.d)) atTop (𝓝 (ρ.peso * w * ℓ)) :=
    (tendsto_const_nhds.mul hw).mul hℓ
  have hE : Tendsto (fun n : ℕ => ρ.valorRC P n - ρ.peso * (fc_W b (fc_G ρ p) M n / (n : ℝ) ^ ρ.d))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := |ρ.peso| * ((3 * M : ℝ) ^ d' * (Bp ^ ρ.r * ρ.r)) + 1 with hC
    have hC0 : 0 < C := by positivity
    set δ : ℝ := min 1 (ε / (2 * C)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨N, hN⟩ := hPp δ hδ0
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have h := herr n hn1 δ hδ0.le (min_le_left _ _) (fun i j => hN n (le_trans (le_max_left _ _) hn) i j)
    rw [Real.dist_eq, sub_zero]
    have hδε : δ ≤ ε / (2 * C) := min_le_right _ _
    have hCδ : C * δ ≤ ε / 2 := by
      calc C * δ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hδε hC0.le
        _ = ε / 2 := by field_simp; ring
    calc _ ≤ |ρ.peso| * ((3 * M : ℝ) ^ d' * (Bp ^ ρ.r * (ρ.r * δ))) := h
      _ = (C - 1) * δ := by rw [hC]; ring
      _ ≤ C * δ := by nlinarith
      _ < ε := lt_of_le_of_lt hCδ (half_lt_self hε)
  have hsum := hmain.add hE
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-! ## 10. Cotas del tablero físico -/

/-- Suma sobre las líneas físicas, familia a familia. -/
theorem fc_suma_lineas (n : ℕ) (f : Fam × ℤ → ℝ) :
    ∑ a : LinFis n, f a.1 = ∑ F : Fam, ∑ i ∈ lineasFis n F, f (F, i) := by
  classical
  rw [Finset.sum_coe_sort (todasFis n) f]
  unfold todasFis
  rw [sum_biUnion]
  · exact sum_congr rfl fun F _ => sum_image fun i _ j _ h => (Prod.ext_iff.mp h).2
  · intro F _ G _ hFG
    simp only [Function.onFun]
    rw [disjoint_left]
    intro l hl hl'
    rw [mem_image] at hl hl'
    obtain ⟨i, _, rfl⟩ := hl
    obtain ⟨j, _, hj⟩ := hl'
    exact hFG (Prod.ext_iff.mp hj).1.symm

theorem fc_delta_linea (n : ℕ) (F : Fam) (b : ℤ) (e : Fin n × Fin n) :
    delta (F, b) (lineaC n F e) = if idx F (e.1 : ℤ) (e.2 : ℤ) = b then 1 else 0 := by
  unfold delta lineaC
  simp only [Prod.mk.injEq, true_and, eq_comm]

/-- A lo sumo un índice de [0, n) tiene un valor entero dado. -/
theorem fc_uno_le (n : ℕ) (b : ℤ) :
    ∑ i : Fin n, (if ((i : ℕ) : ℤ) = b then (1 : ℝ) else 0) ≤ 1 := by
  classical
  rw [sum_boole]
  have : ((univ : Finset (Fin n)).filter fun i : Fin n => ((i : ℕ) : ℤ) = b).card ≤ 1 := by
    rw [card_le_one]
    intro i hi i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi hi'
    exact Fin.ext (by omega)
  exact_mod_cast this

/-- La masa de una línea del tablero físico es a lo sumo uno. -/
theorem fc_masa {c K : ℝ} {n : ℕ} {P : Fin n → Fin n → ℝ} (hT : TablaFis c K n P) (l : Fam × ℤ) :
    ∑ e : Fin n × Fin n, P e.1 e.2 / n * delta l (lineaC n l.1 e) ≤ 1 := by
  classical
  obtain ⟨hc, hPK, hrow, hcol, hobl⟩ := hT
  rcases l with ⟨F, b⟩
  simp only [fc_delta_linea, mul_ite, mul_one, mul_zero]
  cases F with
  | R =>
    simp only [idx]
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin n, ∑ j : Fin n, (if (i : ℤ) = b then P i j / n else 0)
        = ∑ i : Fin n, (if (i : ℤ) = b then (1 : ℝ) else 0) * ∑ j, P i j / n := by
          refine sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
      _ = ∑ i : Fin n, (if (i : ℤ) = b then (1 : ℝ) else 0) := by simp only [hrow, mul_one]
      _ ≤ 1 := fc_uno_le n b
  | C =>
    simp only [idx]
    rw [Fintype.sum_prod_type, sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (if (j : ℤ) = b then P i j / n else 0)
        = ∑ j : Fin n, (if (j : ℤ) = b then (1 : ℝ) else 0) * ∑ i, P i j / n := by
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ j : Fin n, (if (j : ℤ) = b then (1 : ℝ) else 0) := by simp only [hcol, mul_one]
      _ ≤ 1 := fc_uno_le n b
  | D =>
    have h := hobl .D b (Or.inl rfl)
    rw [sum_filter] at h
    linarith
  | A =>
    have h := hobl .A b (Or.inr rfl)
    rw [sum_filter] at h
    linarith

/-- Dos líneas de familias distintas se cortan en a lo sumo una casilla. -/
theorem fc_cruce_unico (n : ℕ) (F G : Fam) (hFG : F ≠ G) (u v : ℤ) :
    ((univ : Finset (Fin n × Fin n)).filter
      fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = u ∧ idx G (e.1 : ℤ) (e.2 : ℤ) = v).card ≤ 1 := by
  rw [card_le_one]
  intro e he e' he'
  simp only [mem_filter, mem_univ, true_and] at he he'
  have h1 : ((e.1 : ℕ) : ℤ) = (e'.1 : ℕ) ∧ ((e.2 : ℕ) : ℤ) = (e'.2 : ℕ) := by
    cases F <;> cases G <;> simp only [idx] at he he' <;>
      first | exact absurd rfl hFG | (constructor <;> omega)
  exact Prod.ext (Fin.ext (by exact_mod_cast h1.1)) (Fin.ext (by exact_mod_cast h1.2))

/-- Las filas y las entradas de H_n en el tablero físico: filas ≤ K + 5 y entradas ≤ (K + 5)/n. -/
theorem fc_H_cotas {c K : ℝ} {n : ℕ} (hn : 0 < n) {P : Fin n → Fin n → ℝ} (hT : TablaFis c K n P) :
    (∀ a, ∑ b, |matH n (fun i j => P i j / n) a b| ≤ K + 5) ∧
      ∀ a b, |matH n (fun i j => P i j / n) a b| ≤ (K + 5) / n := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : ∀ e : Fin n × Fin n, 0 ≤ P e.1 e.2 / n :=
    fun e => div_nonneg (le_trans hT.1.le (hT.2.1 _ _).1) hnr.le
  have hxK : ∀ e : Fin n × Fin n, P e.1 e.2 / n ≤ K / n :=
    fun e => div_le_div_of_nonneg_right (hT.2.1 _ _).2 hnr.le
  have hK0 : 0 ≤ K := le_trans (le_trans hT.1.le (hT.2.1 ⟨0, hn⟩ ⟨0, hn⟩).1) (hT.2.1 ⟨0, hn⟩ ⟨0, hn⟩).2
  have hdel : ∀ l l' : Fam × ℤ, 0 ≤ delta l l' := fun l l' => by unfold delta; split_ifs <;> norm_num
  -- el cruce es no negativo y está acotado por la suma sin condición de familia
  have hcr0 : ∀ l l', 0 ≤ cruceFis n (fun i j => P i j / n) l l' := by
    intro l l'
    unfold cruceFis
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hx0 e) (hdel _ _)) (hdel _ _)
  have hcr1 : ∀ l l', cruceFis n (fun i j => P i j / n) l l' ≤
      ∑ e : Fin n × Fin n, P e.1 e.2 / n * delta l (lineaC n l.1 e) * delta l' (lineaC n l'.1 e) := by
    intro l l'
    unfold cruceFis
    split_ifs
    · exact sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hx0 e) (hdel _ _)) (hdel _ _)
    · exact le_rfl
  have hproy : ∀ l l' : Fam × ℤ, |proyFis n l l'| ≤ |signoAx l'.1| / (2 * n) := by
    intro l l'
    unfold proyFis
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : |signoAx l.1| ≤ 1 := by cases l.1 <;> simp [signoAx]
    nlinarith [abs_nonneg (signoAx l'.1)]
  constructor
  · intro a
    have h1 : ∑ b : LinFis n, |matH n (fun i j => P i j / n) a b| ≤
        ∑ b : LinFis n, (cruceFis n (fun i j => P i j / n) a.1 b.1 + |signoAx b.1.1| / (2 * n)) := by
      refine sum_le_sum fun b _ => ?_
      simp only [matH, Matrix.of_apply, HFis]
      refine (abs_add _ _).trans (add_le_add ?_ (hproy _ _))
      rw [abs_of_nonneg (hcr0 _ _)]
    have h2 : ∑ b : LinFis n, cruceFis n (fun i j => P i j / n) a.1 b.1 ≤ 4 := by
      calc ∑ b : LinFis n, cruceFis n (fun i j => P i j / n) a.1 b.1
          ≤ ∑ b : LinFis n, ∑ e : Fin n × Fin n,
              P e.1 e.2 / n * delta a.1 (lineaC n a.1.1 e) * delta b.1 (lineaC n b.1.1 e) :=
            sum_le_sum fun b _ => hcr1 _ _
        _ = ∑ e : Fin n × Fin n, P e.1 e.2 / n * delta a.1 (lineaC n a.1.1 e) *
              ∑ b : LinFis n, delta b.1 (lineaC n b.1.1 e) := by
            rw [sum_comm]
            exact sum_congr rfl fun e _ => by rw [mul_sum]
        _ ≤ ∑ e : Fin n × Fin n, P e.1 e.2 / n * delta a.1 (lineaC n a.1.1 e) * 4 := by
            refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx0 e) (hdel _ _))
            rw [fc_suma_lineas n (fun l => delta l (lineaC n l.1 e))]
            calc ∑ F : Fam, ∑ i ∈ lineasFis n F, delta (F, i) (lineaC n (F, i).1 e)
                ≤ ∑ _F : Fam, (1 : ℝ) := by
                  refine sum_le_sum fun F _ => ?_
                  simp only [delta, lineaC, Prod.mk.injEq, true_and]
                  rw [sum_ite_eq']
                  split_ifs <;> norm_num
              _ = 4 := by simp; rfl
        _ = 4 * ∑ e : Fin n × Fin n, P e.1 e.2 / n * delta a.1 (lineaC n a.1.1 e) := by
            rw [mul_sum]
            exact sum_congr rfl fun e _ => by ring
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (fc_masa hT a.1) (by norm_num)
        _ = 4 := by norm_num
    have h3 : ∑ b : LinFis n, |signoAx b.1.1| / (2 * n) ≤ 1 := by
      rw [fc_suma_lineas n (fun l => |signoAx l.1| / (2 * n))]
      have hR : (lineasFis n .R).card = n := by simp [lineasFis]
      have hC : (lineasFis n .C).card = n := by simp [lineasFis]
      have e4 : ∑ F : Fam, ∑ i ∈ lineasFis n F, |signoAx (F, i).1| / (2 * n) =
          (lineasFis n .R).card * (1 / (2 * n)) + (lineasFis n .C).card * (1 / (2 * n)) := by
        have hu : (univ : Finset Fam) = {.R, .C, .D, .A} := rfl
        rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
        simp [signoAx]
      rw [e4, hR, hC]
      have : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp; ring
      linarith
    rw [sum_add_distrib] at h1
    linarith
  · intro a b
    obtain ⟨⟨F, u⟩, ha⟩ := a
    obtain ⟨⟨G, v⟩, hb⟩ := b
    simp only [matH, Matrix.of_apply, HFis]
    refine (abs_add _ _).trans ?_
    have hc : |cruceFis n (fun i j => P i j / n) (F, u) (G, v)| ≤ K / n := by
      rw [abs_of_nonneg (hcr0 _ _)]
      by_cases hF : F = G
      · unfold cruceFis
        rw [if_pos hF]
        exact div_nonneg hK0 hnr.le
      · unfold cruceFis
        rw [if_neg hF]
        dsimp only
        simp only [fc_delta_linea]
        have e1 : ∑ e : Fin n × Fin n, P e.1 e.2 / n * (if idx F (e.1 : ℤ) (e.2 : ℤ) = u then (1 : ℝ) else 0) *
            (if idx G (e.1 : ℤ) (e.2 : ℤ) = v then (1 : ℝ) else 0) =
            ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter
              (fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = u ∧ idx G (e.1 : ℤ) (e.2 : ℤ) = v), P e.1 e.2 / n := by
          rw [sum_filter]
          refine sum_congr rfl fun e _ => ?_
          by_cases h1 : idx F (e.1 : ℤ) (e.2 : ℤ) = u <;> by_cases h2 : idx G (e.1 : ℤ) (e.2 : ℤ) = v <;>
            simp [h1, h2]
        rw [e1]
        calc ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter
              (fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = u ∧ idx G (e.1 : ℤ) (e.2 : ℤ) = v), P e.1 e.2 / n
            ≤ ∑ _e ∈ (univ : Finset (Fin n × Fin n)).filter
              (fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = u ∧ idx G (e.1 : ℤ) (e.2 : ℤ) = v), K / n :=
              sum_le_sum fun e _ => hxK e
          _ = ((univ : Finset (Fin n × Fin n)).filter
              (fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = u ∧ idx G (e.1 : ℤ) (e.2 : ℤ) = v)).card * (K / n) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 * (K / n) := mul_le_mul_of_nonneg_right (by exact_mod_cast fc_cruce_unico n F G hF u v)
              (div_nonneg hK0 hnr.le)
          _ = K / n := one_mul _
    have hp : |proyFis n (F, u) (G, v)| ≤ 5 / n := by
      refine (hproy _ _).trans ?_
      have : |signoAx G| ≤ 1 := by cases G <;> simp [signoAx]
      rw [div_le_div_iff₀ (by positivity) hnr]
      nlinarith
    calc _ ≤ K / n + 5 / n := add_le_add hc hp
      _ = (K + 5) / n := by ring

/-! ## 11. El campo truncado y la diferencia de valores -/

theorem fc_nucleoDe_cota {n : ℕ} (M : Matrix (LinFis n) (LinFis n) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ a b, |M a b| ≤ C) (l l' : Fam × ℤ) : |nucleoDe M l l'| ≤ C := by
  unfold nucleoDe
  split_ifs
  · exact h _ _
  · simpa using hC

/-- Una capa del campo truncado: el término θ H R^S H. -/
theorem fc_campoTrunc_succ (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) (S : ℕ) (l l' : Fam × ℤ) :
    campoTrunc n x θ (S + 1) l l' - campoTrunc n x θ S l l' =
      nucleoDe (-(θ • (matH n x * matR n x θ ^ S * matH n x))) l l' := by
  unfold campoTrunc nucleoDe
  split_ifs
  · rw [sum_range_succ]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · simp

/-- Diferencia de productos con una cota por factor. -/
theorem fc_prod_dif' {α : Type*} [DecidableEq α] (s : Finset α) (f g B : α → ℝ)
    (hB : ∀ k ∈ s, 0 ≤ B k) (hf : ∀ k ∈ s, |f k| ≤ B k) (hg : ∀ k ∈ s, |g k| ≤ B k) :
    |∏ k ∈ s, f k - ∏ k ∈ s, g k| ≤ ∑ k ∈ s, |f k - g k| * ∏ j ∈ s.erase k, B j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih' := ih (fun k hk => hB k (mem_insert_of_mem hk)) (fun k hk => hf k (mem_insert_of_mem hk))
      (fun k hk => hg k (mem_insert_of_mem hk))
    have e : ∀ k ∈ s, ∏ j ∈ (insert a s).erase k, B j = B a * ∏ j ∈ s.erase k, B j := by
      intro k hk
      have hak : a ≠ k := fun h => ha (h ▸ hk)
      rw [erase_insert_of_ne hak, prod_insert (fun h => ha (mem_of_mem_erase h))]
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha,
      sum_congr rfl fun k hk => by rw [e k hk]]
    have hPf : |∏ k ∈ s, f k| ≤ ∏ k ∈ s, B k := by
      rw [abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun k hk => hf k (mem_insert_of_mem hk))
    have hga := hg a (mem_insert_self a s)
    have hBa := hB a (mem_insert_self a s)
    calc |f a * ∏ k ∈ s, f k - g a * ∏ k ∈ s, g k|
        = |(f a - g a) * ∏ k ∈ s, f k + g a * (∏ k ∈ s, f k - ∏ k ∈ s, g k)| := by
          congr 1
          ring
      _ ≤ |f a - g a| * ∏ k ∈ s, B k + B a * ∑ k ∈ s, |f k - g k| * ∏ j ∈ s.erase k, B j := by
          refine (abs_add _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hPf (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul hga ih' (abs_nonneg _) hBa
      _ = |f a - g a| * ∏ k ∈ s, B k + ∑ k ∈ s, |f k - g k| * (B a * ∏ j ∈ s.erase k, B j) := by
          rw [mul_sum]
          congr 1
          exact sum_congr rfl fun k _ => by ring

section Dif

variable (D : Diagrama) (n : ℕ) (L : Fam → Finset ℤ) (x : Fin n → Fin n → ℝ)
  (d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ) (s : ℝ)

/-- Las entradas de identidad no dependen del campo. -/
theorem fc_entrada_id (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) {pp : Puerto}
    (ht : D.tipo pp = .identidad) :
    D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp = D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp := by
  unfold Diagrama.entrada
  rw [ht]
  cases pp.esNudo <;> cases (D.par pp).esNudo <;> rfl

/-- Las entradas del campo difieren a lo sumo en la diferencia de los campos. -/
theorem fc_entrada_campo (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) (pp : Puerto)
    (η : ℝ) (hd : ∀ l l', |d₁ l l' - d₂ l l'| ≤ η) :
    |D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp - D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp| ≤
      if D.tipo pp = .campo then η else 0 := by
  have hl : ∀ q, D.lineaP ⟨n, L, x, d₁, s⟩ pos lam mu q = D.lineaP ⟨n, L, x, d₂, s⟩ pos lam mu q :=
    fun q => rfl
  unfold Diagrama.entrada
  simp only [hl]
  cases D.tipo pp <;> cases pp.esNudo <;> cases (D.par pp).esNudo <;>
    simp only [sub_self, abs_zero, le_refl, reduceCtorEq, if_false, if_true, neg_sub_neg] <;>
    first
    | exact hd _ _
    | (rw [abs_sub_comm]; exact hd _ _)

end Dif

/-- Los productos de las entradas con dos campos difieren a lo sumo en k (η/K) (K/s)^k. -/
theorem fc_prod_entradas_dif (D : Diagrama) (n : ℕ) (L : Fam → Finset ℤ) (x : Fin n → Fin n → ℝ)
    (d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ) (s K η : ℝ) (hK : 0 < K) (hs : 0 < s)
    (hd1 : ∀ l l', |d₁ l l'| ≤ K / s) (hd2 : ∀ l l', |d₂ l l'| ≤ K / s)
    (hd : ∀ l l', |d₁ l l' - d₂ l l'| ≤ η / s) (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ)
    (mu : ℤ) :
    |∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp -
        ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp| ≤ D.k * (η / K) * (K / s) ^ D.k := by
  classical
  set B : Puerto → ℝ := fun pp => if D.tipo pp = .campo then K / s else 1 with hBdef
  have hKs : 0 < K / s := div_pos hK hs
  have hB0 : ∀ pp ∈ D.primeros, 0 ≤ B pp := fun pp _ => by
    simp only [hBdef]
    split_ifs
    · exact hKs.le
    · exact zero_le_one
  have h1 := fc_prod_dif' D.primeros _ _ B hB0
    (fun pp _ => ct_entrada_cota D ⟨n, L, x, d₁, s⟩ pos lam mu hd1 pp)
    (fun pp _ => ct_entrada_cota D ⟨n, L, x, d₂, s⟩ pos lam mu hd2 pp)
  refine h1.trans ?_
  have hcard : (D.primeros.filter fun p => D.tipo p = .campo).card = D.k := by
    unfold Diagrama.k Diagrama.primeros
    rw [filter_filter]
    exact congrArg card (filter_congr fun p _ => and_comm)
  have hprodB : ∏ pp ∈ D.primeros, B pp = (K / s) ^ D.k := by
    simp only [hBdef]
    rw [prod_ite, prod_const, prod_const_one, mul_one, hcard]
  calc ∑ pp ∈ D.primeros, |D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp -
        D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp| * ∏ j ∈ D.primeros.erase pp, B j
      ≤ ∑ pp ∈ D.primeros, (if D.tipo pp = .campo then (η / K) * (K / s) ^ D.k else 0) := by
        refine sum_le_sum fun pp hpp => ?_
        have he := fc_entrada_campo D n L x d₁ d₂ s pos lam mu pp (η / s) hd
        have hmul := mul_prod_erase D.primeros B hpp
        have hE0 : 0 ≤ ∏ j ∈ D.primeros.erase pp, B j :=
          prod_nonneg fun j hj => hB0 j (mem_of_mem_erase hj)
        by_cases hc : D.tipo pp = .campo
        · rw [if_pos hc] at he ⊢
          have hBpp : B pp = K / s := by simp only [hBdef, if_pos hc]
          rw [hprodB, hBpp] at hmul
          have hE : ∏ j ∈ D.primeros.erase pp, B j = (K / s) ^ D.k / (K / s) := by
            rw [← hmul]
            field_simp
          calc |D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp - D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp| *
                ∏ j ∈ D.primeros.erase pp, B j
              ≤ (η / s) * ∏ j ∈ D.primeros.erase pp, B j := mul_le_mul_of_nonneg_right he hE0
            _ = (η / K) * (K / s) ^ D.k := by
                rw [hE]
                field_simp
                ring
        · rw [if_neg hc] at he ⊢
          have : |D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp - D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp| = 0 :=
            le_antisymm he (abs_nonneg _)
          rw [this, zero_mul]
    _ = (D.primeros.filter fun p => D.tipo p = .campo).card * ((η / K) * (K / s) ^ D.k) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    _ = D.k * (η / K) * (K / s) ^ D.k := by rw [hcard]; ring

open Classical in
/-- Cota de un término de la diferencia de valores con dos campos. -/
theorem fc_termino_dif {D : Diagrama} (hv : D.Valido) {K : ℝ} (n : ℕ) (L : Fam → Finset ℤ)
    (x : Fin n → Fin n → ℝ) (d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ) (s η : ℝ)
    (hT1 : Acotado K ⟨n, L, x, d₁, s⟩) (hT2 : Acotado K ⟨n, L, x, d₂, s⟩) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (hd : ∀ l l', |d₁ l l' - d₂ l l'| ≤ η / s)
    (pos : Fin D.q → Fin n × Fin n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    |(∏ i, x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
        D.pesoMarca ⟨n, L, x, d₁, s⟩ *
        (∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp -
          ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp)| ≤
      ((K / s) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * (D.k * (η / K) * (K / s) ^ D.k)) *
        (if ct_S D pos then 1 else 0) * (∏ κ, if ct_N D pos κ (lam κ) then (1 : ℝ) else 0) *
        (|D.pesoMarca ⟨n, L, x, d₁, s⟩| * if ct_M D ⟨n, L, x, d₁, s⟩ pos lam mu then 1 else 0) := by
  have hs : 0 < s := lt_of_lt_of_le one_pos hT1.1
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hKs : 0 ≤ K / s := div_nonneg hK0.le hs.le
  have hi : ∀ P : Prop, 0 ≤ (if P then (1 : ℝ) else 0) := fun P => by split_ifs <;> norm_num
  have hdk : 0 ≤ (D.k : ℝ) * (η / K) * (K / s) ^ D.k := by positivity
  by_cases h : ct_S D pos ∧ (∀ κ, ct_N D pos κ (lam κ)) ∧ ct_M D ⟨n, L, x, d₁, s⟩ pos lam mu
  · obtain ⟨h1, h2, h3⟩ := h
    rw [if_pos h1, if_pos h3, prod_eq_one (fun κ _ => if_pos (h2 κ))]
    rw [abs_mul, abs_mul, abs_mul]
    have hx := ct_prod_x ⟨n, L, x, d₁, s⟩ pos hT1.2.2.2.1
    have he := fc_prod_entradas_dif D n L x d₁ d₂ s K η hK0 hs hT1.2.2.2.2 hT2.2.2.2.2 hd pos lam mu
    calc |∏ i, x (pos i).1 (pos i).2| * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| *
          |D.pesoMarca ⟨n, L, x, d₁, s⟩| *
          |∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp -
            ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp|
        ≤ (K / s) ^ D.q * |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| * |D.pesoMarca ⟨n, L, x, d₁, s⟩| *
          (D.k * (η / K) * (K / s) ^ D.k) := by
          apply mul_le_mul _ he (abs_nonneg _)
          · exact mul_nonneg (mul_nonneg (pow_nonneg hKs _) (abs_nonneg _)) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  · have h0 : ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp = 0 := by
      simp only [not_and_or, not_forall] at h
      rcases h with h | ⟨κ, h⟩ | h
      · exact ct_cero_S hv ⟨n, L, x, d₁, s⟩ pos lam mu h
      · exact ct_cero_N hv ⟨n, L, x, d₁, s⟩ pos lam mu κ h
      · exact ct_cero_M hv ⟨n, L, x, d₁, s⟩ pos lam mu h
    have h0' : ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp = 0 := by
      simp only [not_and_or, not_forall] at h
      rcases h with h | ⟨κ, h⟩ | h
      · exact ct_cero_S hv ⟨n, L, x, d₂, s⟩ pos lam mu h
      · exact ct_cero_N hv ⟨n, L, x, d₂, s⟩ pos lam mu κ h
      · exact ct_cero_M hv ⟨n, L, x, d₂, s⟩ pos lam mu h
    rw [h0, h0', sub_zero, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hKs _) (abs_nonneg _))
      hdk) (hi _)) (prod_nonneg fun _ _ => hi _)) (mul_nonneg (abs_nonneg _) (hi _))

open Classical in
/-- El valor de un diagrama es lipschitziano en el campo con la escala de lem:cost: si dos campos difieren
en η/s, los valores difieren en C η s^{−j}. -/
theorem fc_valor_dif {D : Diagrama} (hv : D.Valido) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, ∀ (n : ℕ) (L : Fam → Finset ℤ) (x : Fin n → Fin n → ℝ) (d₁ d₂ : Fam × ℤ → Fam × ℤ → ℝ)
      (s η : ℝ), Acotado K ⟨n, L, x, d₁, s⟩ → Acotado K ⟨n, L, x, d₂, s⟩ → 0 ≤ η →
      (∀ l l', |d₁ l l' - d₂ l l'| ≤ η / s) →
      |valor ⟨n, L, x, d₁, s⟩ D - valor ⟨n, L, x, d₂, s⟩ D| ≤ C * η * s ^ (-D.coste) := by
  set PN := |∏ κ : Fin D.m, pesoNudo (D.puertos κ)| with hPN
  refine ⟨1 / ((D.q.factorial : ℝ) * D.m.factorial) * PN * K ^ D.q * K ^ D.k * K * K ^ D.f *
    K ^ (2 * D.q - D.rango) * (D.k / K), fun n L x d₁ d₂ s η hT1 hT2 hη hd => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le one_pos hT1.1
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hKs : 0 ≤ K / s := div_nonneg hK0 hs.le
  have hKs' : 0 ≤ K * s := mul_nonneg hK0 hs.le
  have hfac : 0 < 1 / ((D.q.factorial : ℝ) * D.m.factorial) := by positivity
  have hi : ∀ {P : Prop} {d : Decidable P}, 0 ≤ @ite ℝ P d 1 0 := fun {P d} => by
    split_ifs <;> norm_num
  have key := ct_triple (univ : Finset (Fin D.q → Fin n × Fin n))
    (fun _ => Fintype.piFinset (fun κ : Fin D.m => L (D.fam κ)))
    (fun _ _ => D.lineasMarca ⟨n, L, x, d₁, s⟩)
    (fun pos lam mu => (∏ i, x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
      D.pesoMarca ⟨n, L, x, d₁, s⟩ *
      (∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp -
        ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp))
    (fun pos => if ct_S D pos then 1 else 0)
    (fun pos lam => ∏ κ, if ct_N D pos κ (lam κ) then (1 : ℝ) else 0)
    (fun pos lam mu => |D.pesoMarca ⟨n, L, x, d₁, s⟩| *
      if ct_M D ⟨n, L, x, d₁, s⟩ pos lam mu then 1 else 0)
    ((K / s) ^ D.q * PN * (D.k * (η / K) * (K / s) ^ D.k)) ((K * s) ^ (2 * D.q - D.rango))
    ((K * s) ^ D.f) (K * s ^ (-(D.xb : ℤ)))
    (by positivity) (fun _ => hi) (fun _ _ => prod_nonneg fun _ _ => hi)
    (fun pos lam mu => fc_termino_dif hv n L x d₁ d₂ s η hT1 hT2 hK hη hd pos lam mu)
    (fun pos lam => ct_suma_mu hv hK ⟨n, L, x, d₁, s⟩ hT1 pos lam)
    (fun pos => ct_suma_lam D ⟨n, L, x, d₁, s⟩ hT1 pos)
    (ct_suma_pos D ⟨n, L, x, d₁, s⟩ hT1) (mul_nonneg hK0 (zpow_nonneg hs.le _)) (pow_nonneg hKs' _)
  have hLM : D.lineasMarca ⟨n, L, x, d₂, s⟩ = D.lineasMarca ⟨n, L, x, d₁, s⟩ := rfl
  have hPM : D.pesoMarca ⟨n, L, x, d₂, s⟩ = D.pesoMarca ⟨n, L, x, d₁, s⟩ := rfl
  have hdiff : valor ⟨n, L, x, d₁, s⟩ D - valor ⟨n, L, x, d₂, s⟩ D =
      1 / ((D.q.factorial : ℝ) * D.m.factorial) *
        ∑ pos : Fin D.q → Fin n × Fin n, ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => L (D.fam κ)),
          ∑ mu ∈ D.lineasMarca ⟨n, L, x, d₁, s⟩,
            ((∏ i, x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
              D.pesoMarca ⟨n, L, x, d₁, s⟩ *
              (∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₁, s⟩ pos lam mu pp -
                ∏ pp ∈ D.primeros, D.entrada ⟨n, L, x, d₂, s⟩ pos lam mu pp)) := by
    unfold valor
    rw [hLM, hPM, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun pos _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun lam _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun mu _ => ?_
    ring
  rw [hdiff, abs_mul, abs_of_pos hfac]
  refine le_trans (mul_le_mul_of_nonneg_left key hfac.le) (le_of_eq ?_)
  have e1 : (K / s) ^ D.q = K ^ D.q * s ^ (-(D.q : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e2 : (K / s) ^ D.k = K ^ D.k * s ^ (-(D.k : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have e3 : (K * s) ^ D.f = K ^ D.f * s ^ (D.f : ℤ) := by rw [mul_pow, zpow_natCast]
  have e4 : (K * s) ^ (2 * D.q - D.rango) =
      K ^ (2 * D.q - D.rango) * s ^ (2 * (D.q : ℤ) - D.rango) := by
    rw [mul_pow, ← zpow_natCast s]
    congr 2
    have := ct_rango_le D
    push_cast [this]
    ring
  rw [e1, e2, e3, e4, ← escala D s hs.ne']
  ring

/-- Cada entrada es continua en el campo. -/
theorem fc_entrada_tendsto (D : Diagrama) (n : ℕ) (L : Fam → Finset ℤ) (x : Fin n → Fin n → ℝ) (s : ℝ)
    (dS : ℕ → Fam × ℤ → Fam × ℤ → ℝ) (d : Fam × ℤ → Fam × ℤ → ℝ)
    (h : ∀ l l', Tendsto (fun S => dS S l l') atTop (𝓝 (d l l'))) (pos : Fin D.q → Fin n × Fin n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (pp : Puerto) :
    Tendsto (fun S => D.entrada ⟨n, L, x, dS S, s⟩ pos lam mu pp) atTop
      (𝓝 (D.entrada ⟨n, L, x, d, s⟩ pos lam mu pp)) := by
  have hl : ∀ S q, D.lineaP ⟨n, L, x, dS S, s⟩ pos lam mu q = D.lineaP ⟨n, L, x, d, s⟩ pos lam mu q :=
    fun S q => rfl
  unfold Diagrama.entrada
  simp only [hl]
  cases D.tipo pp <;> cases pp.esNudo <;> cases (D.par pp).esNudo <;>
    first
    | exact tendsto_const_nhds
    | exact h _ _
    | exact (h _ _).neg

/-- El valor es continuo en el campo: basta la convergencia en cada par de líneas. -/
theorem fc_valor_continuo (D : Diagrama) (n : ℕ) (L : Fam → Finset ℤ) (x : Fin n → Fin n → ℝ) (s : ℝ)
    (dS : ℕ → Fam × ℤ → Fam × ℤ → ℝ) (d : Fam × ℤ → Fam × ℤ → ℝ)
    (h : ∀ l l', Tendsto (fun S => dS S l l') atTop (𝓝 (d l l'))) :
    Tendsto (fun S => valor ⟨n, L, x, dS S, s⟩ D) atTop (𝓝 (valor ⟨n, L, x, d, s⟩ D)) := by
  have hLM : ∀ S, D.lineasMarca ⟨n, L, x, dS S, s⟩ = D.lineasMarca ⟨n, L, x, d, s⟩ := fun S => rfl
  have hPM : ∀ S, D.pesoMarca ⟨n, L, x, dS S, s⟩ = D.pesoMarca ⟨n, L, x, d, s⟩ := fun S => rfl
  unfold valor
  dsimp only
  simp only [hLM, hPM]
  exact Tendsto.const_mul _ (tendsto_finset_sum _ fun pos _ => tendsto_finset_sum _ fun lam _ =>
    tendsto_finset_sum _ fun mu _ => Tendsto.const_mul _ (tendsto_finset_prod _ fun pp _ =>
      fc_entrada_tendsto D n L x s dS d h pos lam mu pp))

/-! ## 12. Las capas acotadas -/

/-- Cotas del campo truncado en el tablero físico: sus entradas valen a lo sumo K₁/n y cada capa a lo sumo
θ A² ρ^S/n. -/
theorem fc_campo_cotas {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n → ℝ) (θ A c₀ : ℝ) (hθ : 0 < θ)
    (hc₀ : 0 < c₀) (hρ0 : 0 ≤ 1 - θ * c₀) (hA : 0 ≤ A) (hH : ∀ a b, |matH n x a b| ≤ A / n)
    (hs : ∀ (s : ℕ) (a b : LinFis n),
      |(n : ℝ) * (matH n x * matR n x θ ^ s * matH n x) a b| ≤ A ^ 2 * (1 - θ * c₀) ^ s) :
    (∀ S l l', |campoTrunc n x θ S l l'| ≤ (1 / 2 + A + A ^ 2 / c₀) / n) ∧
      ∀ S l l', |campoTrunc n x θ (S + 1) l l' - campoTrunc n x θ S l l'| ≤
        θ * A ^ 2 * (1 - θ * c₀) ^ S / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ1 : 1 - θ * c₀ < 1 := by nlinarith
  have hs' : ∀ (s : ℕ) (a b : LinFis n),
      |(matH n x * matR n x θ ^ s * matH n x) a b| ≤ A ^ 2 * (1 - θ * c₀) ^ s / n := by
    intro s a b
    have := hs s a b
    rw [abs_mul, abs_of_pos hnr] at this
    rw [le_div_iff₀ hnr, mul_comm]
    exact this
  have hE : ∀ a b : LinFis n, |matE n a b| ≤ (1 / 2) / n := by
    intro a b
    simp only [matE, Matrix.of_apply, proyFis]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    have h1 : |signoAx a.1.1| ≤ 1 := by cases a.1.1 <;> simp [signoAx]
    have h2 : |signoAx b.1.1| ≤ 1 := by cases b.1.1 <;> simp [signoAx]
    rw [div_le_div_iff₀ (by positivity) hnr]
    have h3 : |signoAx a.1.1| * |signoAx b.1.1| ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  have hgeo : ∀ S : ℕ, ∑ s ∈ range S, (1 - θ * c₀) ^ s ≤ 1 / (θ * c₀) := by
    intro S
    have h := (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (range S) (fun s _ => pow_nonneg hρ0 s)
    rw [tsum_geometric_of_lt_one hρ0 hρ1] at h
    rwa [show (1 : ℝ) - (1 - θ * c₀) = θ * c₀ by ring, ← one_div] at h
  constructor
  · intro S l l'
    apply fc_nucleoDe_cota _ _ (by positivity)
    intro a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum : |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) a b| ≤ A ^ 2 / (θ * c₀) / n := by
      calc |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) a b|
          ≤ ∑ s ∈ range S, A ^ 2 * (1 - θ * c₀) ^ s / n :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => hs' s a b)
        _ = A ^ 2 / n * ∑ s ∈ range S, (1 - θ * c₀) ^ s := by
            rw [mul_sum]
            exact sum_congr rfl fun s _ => by ring
        _ ≤ A ^ 2 / n * (1 / (θ * c₀)) := mul_le_mul_of_nonneg_left (hgeo S) (by positivity)
        _ = A ^ 2 / (θ * c₀) / n := by ring
    calc |matE n a b + matH n x a b - θ * ∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) a b|
        ≤ |matE n a b| + |matH n x a b| + θ * |∑ s ∈ range S, (matH n x * matR n x θ ^ s * matH n x) a b| := by
          refine (abs_sub _ _).trans (add_le_add (abs_add _ _) ?_)
          rw [abs_mul, abs_of_pos hθ]
      _ ≤ (1 / 2) / n + A / n + θ * (A ^ 2 / (θ * c₀) / n) :=
          add_le_add (add_le_add (hE a b) (hH a b)) (mul_le_mul_of_nonneg_left hsum hθ.le)
      _ = (1 / 2 + A + A ^ 2 / c₀) / n := by field_simp; ring
  · intro S l l'
    rw [fc_campoTrunc_succ]
    apply fc_nucleoDe_cota _ _ (by positivity)
    intro a b
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, abs_neg, abs_mul, abs_of_pos hθ]
    calc θ * |(matH n x * matR n x θ ^ S * matH n x) a b| ≤ θ * (A ^ 2 * (1 - θ * c₀) ^ S / n) :=
          mul_le_mul_of_nonneg_left (hs' S a b) hθ.le
      _ = θ * A ^ 2 * (1 - θ * c₀) ^ S / n := by ring

/-- `LeyCapasAcotadas` desde la brecha (B.4) y las cotas discretas de B.6. -/
theorem capasAcotadas (hBr : LeyBrechaFis) (hB6 : LeyB6Cotas) : LeyCapasAcotadas := by
  intro c K P hT
  obtain ⟨c₀, hc₀, hbr⟩ := hBr c K
  refine ⟨1 / 5, by norm_num, fun θ hθ hθ5 D hv hc => ?_⟩
  have hθC : θ * 5 ≤ 1 := by linarith
  have hT1 := hT 1 one_pos
  have hc₀5 : c₀ ≤ 5 := (hbr 1 (P 1) one_pos hT1).2.1
  have hK0 : 0 ≤ K := le_trans (le_trans hT1.1.le (hT1.2.1 0 0).1) (hT1.2.1 0 0).2
  set A : ℝ := K + 5 with hA
  have hA0 : 0 ≤ A := by positivity
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith
  have hρ1 : 1 - θ * c₀ < 1 := by nlinarith
  set K₁ : ℝ := max 2 (K + 6 + A ^ 2 / c₀) with hK₁
  have hK₁1 : 1 ≤ K₁ := le_trans (by norm_num) (le_max_left _ _)
  have hK₁2 : 2 ≤ K₁ := le_max_left _ _
  have hK₁3 : 1 / 2 + A + A ^ 2 / c₀ ≤ K₁ := by
    refine le_trans ?_ (le_max_right _ _)
    rw [hA]
    linarith
  have hK₁K : K ≤ K₁ := by
    refine le_trans ?_ (le_max_right _ _)
    have : 0 ≤ A ^ 2 / c₀ := by positivity
    linarith
  -- datos de B.6 en cada n
  have hdat : ∀ n : ℕ, 0 < n → _ := fun n hn =>
    hB6 n (fun i j => P n i j / n) c₀ 5 θ A hn (hbr n (P n) hn (hT n hn)) hθ hθC
      (fc_H_cotas hn (hT n hn)).1 (fc_H_cotas hn (hT n hn)).2
  -- cotas del campo truncado
  have hcampo : ∀ n : ℕ, 0 < n →
      (∀ S l l', |campoTrunc n (fun i j => P n i j / n) θ S l l'| ≤ (1 / 2 + A + A ^ 2 / c₀) / n) ∧
      ∀ S l l', |campoTrunc n (fun i j => P n i j / n) θ (S + 1) l l' -
        campoTrunc n (fun i j => P n i j / n) θ S l l'| ≤ θ * A ^ 2 * (1 - θ * c₀) ^ S / n :=
    fun n hn => fc_campo_cotas hn _ θ A c₀ hθ hc₀ hρ0 hA0 (fc_H_cotas hn (hT n hn)).2 (hdat n hn).2.1
  -- el tablero truncado está acotado con K₁
  have hacot : ∀ n : ℕ, 0 < n → ∀ S : ℕ,
      Acotado K₁ ⟨n, lineasFis n, fun i j => P n i j / n, campoTrunc n (fun i j => P n i j / n) θ S, n⟩ := by
    intro n hn S
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨hn1, ?_, ?_, ?_, ?_⟩
    · show (n : ℝ) ≤ K₁ * n
      nlinarith
    · intro F
      show ((lineasFis n F).card : ℝ) ≤ K₁ * n
      have h : (lineasFis n F).card ≤ 2 * n := by cases F <;> simp [lineasFis] <;> omega
      have h' : ((lineasFis n F).card : ℝ) ≤ 2 * n := by exact_mod_cast h
      nlinarith
    · intro i j
      show |P n i j / n| ≤ K₁ / n
      have hP := (hT n hn).2.1 i j
      rw [abs_div, abs_of_pos hnr, abs_of_nonneg (le_trans (hT n hn).1.le hP.1)]
      exact div_le_div_of_nonneg_right (le_trans hP.2 hK₁K) hnr.le
    · intro l l'
      exact ((hcampo n hn).1 S l l').trans (div_le_div_of_nonneg_right hK₁3 hnr.le)
  obtain ⟨C, hC⟩ := fc_valor_dif hv hK₁1
  have hcoste : 0 ≤ D.coste := (costeCeroFinal D hv hc).1
  refine ⟨fun S => |C| * (θ * A ^ 2) * (1 - θ * c₀) ^ S, 1,
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _, fun S n _ hn => ?_, fun n _ hn => ?_⟩
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hη : 0 ≤ θ * A ^ 2 * (1 - θ * c₀) ^ S := by positivity
    have hd := hC n (lineasFis n) (fun i j => P n i j / n) (campoTrunc n (fun i j => P n i j / n) θ (S + 1))
      (campoTrunc n (fun i j => P n i j / n) θ S) n (θ * A ^ 2 * (1 - θ * c₀) ^ S)
      (hacot n hn (S + 1)) (hacot n hn S) hη (fun l l' => (hcampo n hn).2 S l l')
    have hj : (n : ℝ) ^ D.coste.toNat * (n : ℝ) ^ (-D.coste) = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hcoste, ← zpow_add₀ hnr.ne', add_neg_cancel, zpow_zero]
    show |(n : ℝ) ^ D.coste.toNat * (valor ⟨n, lineasFis n, fun i j => P n i j / n,
      campoTrunc n (fun i j => P n i j / n) θ (S + 1), n⟩ D - valor ⟨n, lineasFis n,
      fun i j => P n i j / n, campoTrunc n (fun i j => P n i j / n) θ S, n⟩ D)| ≤
      |C| * (θ * A ^ 2) * (1 - θ * c₀) ^ S
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ D.coste.toNat)]
    have hpos : 0 ≤ (n : ℝ) ^ (-D.coste) := zpow_nonneg hnr.le _
    calc (n : ℝ) ^ D.coste.toNat * |valor ⟨n, lineasFis n, fun i j => P n i j / n,
          campoTrunc n (fun i j => P n i j / n) θ (S + 1), n⟩ D - valor ⟨n, lineasFis n,
          fun i j => P n i j / n, campoTrunc n (fun i j => P n i j / n) θ S, n⟩ D|
        ≤ (n : ℝ) ^ D.coste.toNat * (C * (θ * A ^ 2 * (1 - θ * c₀) ^ S) * (n : ℝ) ^ (-D.coste)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = C * (θ * A ^ 2 * (1 - θ * c₀) ^ S) * ((n : ℝ) ^ D.coste.toNat * (n : ℝ) ^ (-D.coste)) := by
          ring
      _ = C * (θ * A ^ 2 * (1 - θ * c₀) ^ S) := by rw [hj, mul_one]
      _ ≤ |C| * (θ * A ^ 2 * (1 - θ * c₀) ^ S) := mul_le_mul_of_nonneg_right (le_abs_self C) hη
      _ = |C| * (θ * A ^ 2) * (1 - θ * c₀) ^ S := by ring
  · exact fc_valor_continuo D n (lineasFis n) (fun i j => P n i j / n) n
      (fun S => campoTrunc n (fun i j => P n i j / n) θ S) (campoFis n fun i j => P n i j / n)
      (hdat n hn).2.2.2

end ReinasCoste
