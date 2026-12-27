import ReinasContinuacion.B3Meta
import ReinasContinuacion.FisicoMalla
import ReinasContinuacion.FisicoPuntos
import ReinasTrayecto.Soporte
import ReinasTrayecto.Ejes
import ReinasMascara.Gap
import ReinasMascara.Puente

/-!
# Brecha rectangular y brecha completa

Pruebas de G2 (`LeySumasNucleo`), G5 (`LeyValorPatron`), G6 (`LeyBrechaRectangular`) y G10
(`LeyBrechaMascara`), enunciadas en `B3Meta`. Las leyes de otras partes (R3, R5, R6, R7, R7′ de la
referencia; G1, G3, G4, G8 y G9 de las matrices) entran como hipótesis explícitas de los teoremas `…Cond`.

* Parte 1. Constantes del perfil de masa uno (con P1): cotas, Lipschitz y vacancias.
* Parte 2. Regularidad: cota y oscilación, estables por productos, inversos y composición.
* Parte 3. Regularidad de ν₁ en el cuadrado unidad.
* Parte 4. G2: sumas de Riemann de ν₁ por centros, con la discrepancia marginal.
* Parte 5. G5: valor de un patrón. Las cuaternas no ordinarias pesan O(1/n) (G4); las ordinarias con
  los vértices del patrón disponibles son las de `cuadros`, con peso s⁻⁴ Φ_T(centros) e^{Σθ}, y
  Φ_T · x⁴ ∏_T U_D U_A = x⁴ ∏ ν₁ cierra con la discrepancia de cajas (R6), la referencia (R5) y la
  cuadratura por cajas (R7′).
* Parte 6. G6: `PorPatrones` con γ₀ = mín(b₀c⁴, 1)/2, desde G1, G2, G3 y G5.
* Parte 7. G10: `gapCompleto` aproximado (G9) con `gapVacantes` y la brecha axial aproximada (G8),
  en la traducción de `padreReal` y `puente`.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## Parte 1. Constantes del perfil -/

/-- Con P1, el perfil elegido cumple sus ecuaciones. -/
theorem fb_esPerfil (hP : LeyPerfilUno) : EsPerfilUno perfilFisico := by
  have h : ∃ f, EsPerfilUno f := hP
  unfold perfilFisico
  rw [dif_pos h]
  exact h.choose_spec

/-- Constantes del perfil: cota inferior c, cota superior A en [0,1] y constante de Lipschitz K. -/
structure fb_Cte (c A K : ℝ) : Prop where
  c0 : 0 < c
  c1 : c ≤ 1
  A1 : 1 ≤ A
  K0 : 0 ≤ K
  b0 : 0 < perfilFisico.b₀
  bA : perfilFisico.b₀ ≤ A
  filaC : ∀ y, c ≤ perfilFisico.fila y
  colC : ∀ y, c ≤ perfilFisico.columna y
  restaC : ∀ y, c ≤ perfilFisico.resta y ∧ perfilFisico.resta y ≤ 1
  sumaC : ∀ y, c ≤ perfilFisico.suma y ∧ perfilFisico.suma y ≤ 1
  filaA : ∀ y ∈ Set.Icc (0:ℝ) 1, perfilFisico.fila y ≤ A
  colA : ∀ y ∈ Set.Icc (0:ℝ) 1, perfilFisico.columna y ≤ A
  lipF : ∀ y y', |perfilFisico.fila y - perfilFisico.fila y'| ≤ K * |y - y'|
  lipC : ∀ y y', |perfilFisico.columna y - perfilFisico.columna y'| ≤ K * |y - y'|
  lipR : ∀ y y', |perfilFisico.resta y - perfilFisico.resta y'| ≤ K * |y - y'|
  lipS : ∀ y y', |perfilFisico.suma y - perfilFisico.suma y'| ≤ K * |y - y'|
  dif : ∀ y, vacDif y = perfilFisico.resta y
  sum : ∀ y, vacSum y = perfilFisico.suma y
  contF : Continuous perfilFisico.fila
  contC : Continuous perfilFisico.columna
  contR : Continuous perfilFisico.resta
  contS : Continuous perfilFisico.suma
  filas : ∀ r ∈ Set.Icc (0:ℝ) 1, ∫ c in (0:ℝ)..1, nuUno r c = 1
  columnas : ∀ c ∈ Set.Icc (0:ℝ) 1, ∫ r in (0:ℝ)..1, nuUno r c = 1

theorem fb_lip {f : ℝ → ℝ} {K : NNReal} (h : LipschitzWith K f) (y y' : ℝ) :
    |f y - f y'| ≤ (K:ℝ) * |y - y'| := by
  have := h.dist_le_mul y y'
  rwa [Real.dist_eq, Real.dist_eq] at this

theorem fb_recorteId {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : recorteUnidad y = y := by
  unfold recorteUnidad
  rw [min_eq_right h1, max_eq_right h0]

theorem fb_cte (hP : LeyPerfilUno) : ∃ c A K : ℝ, fb_Cte c A K := by
  have hf := fb_esPerfil hP
  obtain ⟨hb, c, hc, hcota⟩ := hf.positivo
  obtain ⟨K, hF, hC, hR, hS⟩ := hf.lipschitz
  have hR1 := fun y => (hf.vacUno y).1
  have hS1 := fun y => (hf.vacUno y).2
  have hK : (0:ℝ) ≤ K := K.2
  set A : ℝ := 1 + perfilFisico.b₀ + |perfilFisico.fila 0| + |perfilFisico.columna 0| + K with hA
  have hcol : ∀ y ∈ Set.Icc (0:ℝ) 1, perfilFisico.columna y ≤ A := by
    intro y hy
    have h1 := fb_lip hC y 0
    have h2 := le_abs_self (perfilFisico.columna y - perfilFisico.columna 0)
    have h3 := le_abs_self (perfilFisico.columna 0)
    have h4 : (K:ℝ) * |y - 0| ≤ K := by
      rw [sub_zero, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right hK hy.2
    have h5 := abs_nonneg (perfilFisico.fila 0)
    linarith
  have hfil : ∀ y ∈ Set.Icc (0:ℝ) 1, perfilFisico.fila y ≤ A := by
    intro y hy
    have h1 := fb_lip hF y 0
    have h2 := le_abs_self (perfilFisico.fila y - perfilFisico.fila 0)
    have h3 := le_abs_self (perfilFisico.fila 0)
    have h4 : (K:ℝ) * |y - 0| ≤ K := by
      rw [sub_zero, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right hK hy.2
    have h5 := abs_nonneg (perfilFisico.columna 0)
    linarith
  refine ⟨c, A, K, ⟨hc, (hcota 0).2.2.1.trans (hR1 0), ?_, hK, hb, ?_, fun y => (hcota y).1,
    fun y => (hcota y).2.1, fun y => ⟨(hcota y).2.2.1, hR1 y⟩, fun y => ⟨(hcota y).2.2.2, hS1 y⟩,
    hfil, hcol, fb_lip hF, fb_lip hC, fb_lip hR, fb_lip hS, ?_, ?_, hF.continuous, hC.continuous,
    hR.continuous, hS.continuous, hf.filas, hf.columnas⟩⟩
  · have := abs_nonneg (perfilFisico.fila 0)
    have := abs_nonneg (perfilFisico.columna 0)
    linarith
  · have := abs_nonneg (perfilFisico.fila 0)
    have := abs_nonneg (perfilFisico.columna 0)
    linarith
  · intro y
    exact fb_recorteId (hc.le.trans (hcota y).2.2.1) (hR1 y)
  · intro y
    exact fb_recorteId (hc.le.trans (hcota y).2.2.2) (hS1 y)

/-! ## Parte 2. Regularidad: cotas y oscilación -/

/-- f está acotada por M en S y oscila a lo sumo L·δ. -/
def fb_Reg {X : Type} (S : Set X) (δ : X → X → ℝ) (f : X → ℝ) (M L : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |f x| ≤ M ∧ |f x - f y| ≤ L * δ x y

theorem fb_regConst {X : Type} (S : Set X) (δ : X → X → ℝ) (a : ℝ) :
    fb_Reg S δ (fun _ => a) |a| 0 := fun _ _ _ _ => ⟨le_rfl, by simp⟩

theorem fb_regMono {X : Type} {S : Set X} {δ : X → X → ℝ} {f : X → ℝ} {M L M' L' : ℝ}
    (hf : fb_Reg S δ f M L) (hM : M ≤ M') (hL : L ≤ L') (hδ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ δ x y) :
    fb_Reg S δ f M' L' := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := hf x hx y hy
  exact ⟨h1.trans hM, h2.trans (mul_le_mul_of_nonneg_right hL (hδ x hx y hy))⟩

theorem fb_regMul {X : Type} {S : Set X} {δ : X → X → ℝ} {f g : X → ℝ} {M₁ L₁ M₂ L₂ : ℝ}
    (hf : fb_Reg S δ f M₁ L₁) (hg : fb_Reg S δ g M₂ L₂) :
    fb_Reg S δ (fun x => f x * g x) (M₁ * M₂) (M₁ * L₂ + M₂ * L₁) := by
  intro x hx y hy
  obtain ⟨hf1, hf2⟩ := hf x hx y hy
  obtain ⟨hg1, hg2⟩ := hg x hx y hy
  obtain ⟨hg1', -⟩ := hg y hy x hx
  have hM₁ := (abs_nonneg _).trans hf1
  have hM₂ := (abs_nonneg _).trans hg1'
  constructor
  · rw [abs_mul]; exact mul_le_mul hf1 hg1 (abs_nonneg _) hM₁
  · have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    calc |f x * (g x - g y) + g y * (f x - f y)|
        ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add _ _
      _ ≤ M₁ * (L₂ * δ x y) + M₂ * (L₁ * δ x y) :=
          add_le_add (mul_le_mul hf1 hg2 (abs_nonneg _) hM₁)
            (mul_le_mul hg1' hf2 (abs_nonneg _) hM₂)
      _ = (M₁ * L₂ + M₂ * L₁) * δ x y := by ring

theorem fb_regInv {X : Type} {S : Set X} {δ : X → X → ℝ} {f : X → ℝ} {M L c : ℝ} (hc : 0 < c)
    (hlow : ∀ x ∈ S, c ≤ f x) (hf : fb_Reg S δ f M L) :
    fb_Reg S δ (fun x => 1 / f x) (1 / c) (L / c^2) := by
  intro x hx y hy
  have hx0 := hc.trans_le (hlow x hx)
  have hy0 := hc.trans_le (hlow y hy)
  obtain ⟨-, h2⟩ := hf x hx y hy
  constructor
  · rw [abs_of_pos (one_div_pos.mpr hx0)]
    exact one_div_le_one_div_of_le hc (hlow x hx)
  · have e : 1 / f x - 1 / f y = (f y - f x) / (f x * f y) := by field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
    have hcc : c^2 ≤ f x * f y := by
      rw [sq]; exact mul_le_mul (hlow x hx) (hlow y hy) hc.le hx0.le
    have hL : 0 ≤ L * δ x y := (abs_nonneg _).trans h2
    calc |f x - f y| / (f x * f y) ≤ L * δ x y / (f x * f y) :=
          div_le_div_of_nonneg_right h2 (mul_pos hx0 hy0).le
      _ ≤ L * δ x y / c^2 := div_le_div_of_nonneg_left hL (by positivity) hcc
      _ = L / c^2 * δ x y := by ring

theorem fb_regComp {X Y : Type} {S : Set X} {S' : Set Y} {δ : X → X → ℝ} {δ' : Y → Y → ℝ}
    {f : X → ℝ} {M L κ : ℝ} (φ : Y → X) (hφ : ∀ y ∈ S', φ y ∈ S) (hL : 0 ≤ L)
    (hd : ∀ y ∈ S', ∀ y' ∈ S', δ (φ y) (φ y') ≤ κ * δ' y y') (hf : fb_Reg S δ f M L) :
    fb_Reg S' δ' (fun y => f (φ y)) M (L * κ) := by
  intro y hy y' hy'
  obtain ⟨h1, h2⟩ := hf (φ y) (hφ y hy) (φ y') (hφ y' hy')
  refine ⟨h1, h2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd y hy y' hy') hL

theorem fb_regProd {X ι : Type} {S : Set X} {δ : X → X → ℝ} (s : Finset ι) (f : ι → X → ℝ)
    {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) (hδ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ δ x y)
    (hf : ∀ i ∈ s, fb_Reg S δ (f i) M L) :
    fb_Reg S δ (fun x => ∏ i ∈ s, f i x) (M ^ s.card) (s.card * M ^ s.card * L) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x _ y _
    simp
  | insert a s ha ih =>
    have h1 := hf a (mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have h3 := fb_regMul h1 h2
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpow : M ^ s.card ≤ M ^ (s.card + 1) := pow_le_pow_right₀ hM (Nat.le_succ _)
    have e : (fun x => ∏ i ∈ insert a s, f i x) = (fun x => f a x * ∏ i ∈ s, f i x) := by
      funext x; rw [prod_insert ha]
    rw [e, card_insert_of_not_mem ha]
    refine fb_regMono h3 (by rw [pow_succ']) ?_ hδ
    have hk : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
    push_cast
    have h4 := mul_le_mul_of_nonneg_right hpow hL
    rw [pow_succ'] at h4 ⊢
    have e2 : M * ((s.card:ℝ) * M ^ s.card * L) = (s.card:ℝ) * (M * M ^ s.card) * L := by ring
    rw [e2]
    linarith

/-! ## Parte 3. Regularidad de ν₁ en el cuadrado -/

/-- Cuadrado unidad y distancia ℓ¹ del plano. -/
def fb_C2 : Set (ℝ × ℝ) := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
def fb_d2 (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|

theorem fb_d2Pos : ∀ p ∈ fb_C2, ∀ q ∈ fb_C2, 0 ≤ fb_d2 p q :=
  fun _ _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Factores de ν₁: b₀, r_R, r_C, u_D y u_A. -/
def fb_factor (i : Fin 5) (p : ℝ × ℝ) : ℝ :=
  ![perfilFisico.b₀, perfilFisico.fila p.1, perfilFisico.columna p.2,
    perfilFisico.resta (p.1 - p.2), perfilFisico.suma (p.1 + p.2)] i

theorem fb_nuProd (p : ℝ × ℝ) : nuUno p.1 p.2 = ∏ i, fb_factor i p := by
  simp [Fin.prod_univ_five, fb_factor, nuUno, densidadUno]

theorem fb_nuReg {c A K : ℝ} (hk : fb_Cte c A K) :
    fb_Reg fb_C2 fb_d2 (fun p => nuUno p.1 p.2) (A^5) (5 * A^5 * K) := by
  have hc := hk.c0
  have h5 : ∀ i ∈ (univ : Finset (Fin 5)), fb_Reg fb_C2 fb_d2 (fb_factor i) A K := by
    intro i _
    intro p hp q hq
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
    have hd1 : |p.1 - q.1| ≤ fb_d2 p q := le_add_of_nonneg_right (abs_nonneg _)
    have hd2 : |p.2 - q.2| ≤ fb_d2 p q := le_add_of_nonneg_left (abs_nonneg _)
    have hd3 : |(p.1 - p.2) - (q.1 - q.2)| ≤ fb_d2 p q := by
      unfold fb_d2
      calc |(p.1 - p.2) - (q.1 - q.2)| = |(p.1 - q.1) - (p.2 - q.2)| := by ring_nf
        _ ≤ |p.1 - q.1| + |p.2 - q.2| := abs_sub _ _
    have hd4 : |(p.1 + p.2) - (q.1 + q.2)| ≤ fb_d2 p q := by
      unfold fb_d2
      calc |(p.1 + p.2) - (q.1 + q.2)| = |(p.1 - q.1) + (p.2 - q.2)| := by ring_nf
        _ ≤ |p.1 - q.1| + |p.2 - q.2| := abs_add _ _
    have hK := hk.K0
    fin_cases i <;> simp only [fb_factor, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons, Fin.reduceFinMk, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four]
    · refine ⟨?_, by simp only [sub_self, abs_zero]; exact mul_nonneg hK (fb_d2Pos p ⟨⟨hp1, hp2⟩,
        hp3, hp4⟩ q hq)⟩
      rw [abs_of_pos hk.b0]; exact hk.bA
    · refine ⟨?_, (hk.lipF _ _).trans (mul_le_mul_of_nonneg_left hd1 hK)⟩
      rw [abs_of_pos (hc.trans_le (hk.filaC _))]; exact hk.filaA _ ⟨hp1, hp2⟩
    · refine ⟨?_, (hk.lipC _ _).trans (mul_le_mul_of_nonneg_left hd2 hK)⟩
      rw [abs_of_pos (hc.trans_le (hk.colC _))]; exact hk.colA _ ⟨hp3, hp4⟩
    · refine ⟨?_, (hk.lipR _ _).trans (mul_le_mul_of_nonneg_left hd3 hK)⟩
      rw [abs_of_pos (hc.trans_le (hk.restaC _).1)]; exact (hk.restaC _).2.trans hk.A1
    · refine ⟨?_, (hk.lipS _ _).trans (mul_le_mul_of_nonneg_left hd4 hK)⟩
      rw [abs_of_pos (hc.trans_le (hk.sumaC _).1)]; exact (hk.sumaC _).2.trans hk.A1
  have h := fb_regProd univ fb_factor hk.A1 hk.K0 fb_d2Pos h5
  simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  intro p hp q hq
  show |nuUno p.1 p.2| ≤ _ ∧ |nuUno p.1 p.2 - nuUno q.1 q.2| ≤ _
  rw [fb_nuProd p, fb_nuProd q]
  exact h p hp q hq

/-- ν₁ es positiva en todo el plano: b₀c⁴ ≤ ν₁. -/
theorem fb_nuBaja {c A K : ℝ} (hk : fb_Cte c A K) (r s : ℝ) :
    perfilFisico.b₀ * c^4 ≤ nuUno r s := by
  have hc := hk.c0.le
  have h1 := hk.filaC r
  have h2 := hk.colC s
  have h3 := (hk.restaC (r - s)).1
  have h4 := (hk.sumaC (r + s)).1
  have hb := hk.b0.le
  unfold nuUno densidadUno
  have e : perfilFisico.b₀ * c^4 = perfilFisico.b₀ * c * c * c * c := by ring
  rw [e]
  have s1 := mul_le_mul_of_nonneg_left h1 hb
  have s2 := mul_le_mul s1 h2 hc (mul_nonneg hb (hc.trans h1))
  have s3 := mul_le_mul s2 h3 hc (mul_nonneg (mul_nonneg hb (hc.trans h1)) (hc.trans h2))
  exact mul_le_mul s3 h4 hc
    (mul_nonneg (mul_nonneg (mul_nonneg hb (hc.trans h1)) (hc.trans h2)) (hc.trans h3))

theorem fb_nuCont {c A K : ℝ} (hk : fb_Cte c A K) : Continuous (fun p : ℝ × ℝ => nuUno p.1 p.2) := by
  unfold nuUno densidadUno
  exact ((((continuous_const.mul (hk.contF.comp continuous_fst)).mul
    (hk.contC.comp continuous_snd)).mul (hk.contR.comp (continuous_fst.sub continuous_snd))).mul
    (hk.contS.comp (continuous_fst.add continuous_snd)))

/-! ## Parte 4. G2: sumas del núcleo de comparación -/

theorem fb_extremo01 {m k : ℕ} (hk : k ≤ m + 1) : extremo m k ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨fm_extremoPos m k, ?_⟩
  unfold extremo
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

theorem fb_centro01 {n i : ℕ} (hi : i < n) : centroCasilla n i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(fm_centro hi).1.le, (fm_centro hi).2.le⟩

/-- El centro de una casilla dista menos de 1/(m+1) del extremo izquierdo de su intervalo. -/
theorem fb_centroTramo {m n i : ℕ} (hi : i < n) :
    |centroCasilla n i - extremo m (tramoDe m (centroCasilla n i)).val| ≤ 1 / ((m:ℝ) + 1) := by
  have h := fm_centro hi
  have h2 := (fm_tramoDe (m := m) h.1.le h.2 (tramoDe m (centroCasilla n i))).mp rfl
  rw [fm_extremoPaso] at h2
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Suma por centros sobre un conjunto de filas o columnas (R6) y suma por intervalos frente a la
integral (R7), para una función regular de [0,1]. -/
theorem fb_linea (h6 : LeyRiemannDiscrepancia) (h7 : LeyTramoIntegral) {m n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n)) (φ : ℝ → ℝ) {A L x : ℝ} (hφc : Continuous φ)
    (hA : ∀ y ∈ Set.Icc (0:ℝ) 1, |φ y| ≤ A)
    (hL : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ y' ∈ Set.Icc (0:ℝ) 1, |φ y - φ y'| ≤ L * |y - y'|)
    (hL0 : 0 ≤ L) :
    |∑ c ∈ S, φ (centroCasilla n c.val) -
        (n:ℝ) * ∑ k : Fin (m+1), φ (extremo m k.val) * (x / ((m:ℝ) + 1))| ≤
      (n:ℝ) * A * errorPart S (fun c => tramoDe m (centroCasilla n c.val)) n
          (fun _ => x / ((m:ℝ) + 1)) + L / ((m:ℝ) + 1) * S.card ∧
    |∑ k : Fin (m+1), φ (extremo m k.val) * (1 / ((m:ℝ) + 1)) - ∫ y in (0:ℝ)..1, φ y| ≤
      L / ((m:ℝ) + 1) := by
  have hm := fm_unoPos m
  constructor
  · refine h6 S (fun c => tramoDe m (centroCasilla n c.val)) n (fun c => φ (centroCasilla n c.val))
      (fun k => φ (extremo m k.val)) (fun _ => x / ((m:ℝ) + 1)) A (L / ((m:ℝ) + 1)) hn
      (fun k => hA _ (fb_extremo01 (by omega))) ?_
    intro c _
    have h1 := hL _ (fb_centro01 c.isLt) _ (fb_extremo01 (m := m)
      (k := (tramoDe m (centroCasilla n c.val)).val) (by omega))
    refine h1.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (fb_centroTramo c.isLt) hL0
  · have h := h7 m φ (fun _ => 1) (fun k => φ (extremo m k.val)) (L / ((m:ℝ) + 1)) hφc
      intervalIntegrable_const ?_
    · have e1 : ∀ k : Fin (m+1), ∫ _ in extremo m k.val..extremo m (k.val+1), (1:ℝ) =
          1 / ((m:ℝ) + 1) := by
        intro k
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, fm_extremoPaso]
        ring
      simp only [e1, mul_one, abs_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      exact h
    · intro k y hy
      have hy01 : y ∈ Set.Icc (0:ℝ) 1 :=
        ⟨(fm_extremoPos m k.val).trans hy.1, hy.2.trans (fb_extremo01 (by omega)).2⟩
      refine (hL _ hy01 _ (fb_extremo01 (by omega))).trans ?_
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hL0
      have h2 := fm_extremoPaso m k.val
      rw [abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]

/-- n·x = n − t. -/
theorem fb_nx {n t : ℕ} (hn : 0 < n) : (n:ℝ) * fraccion n t = ((n - t : ℕ) : ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold fraccion
  field_simp

/-- Antes del corte: t < n y b·n ≤ n − t. -/
theorem fb_tam {n t : ℕ} {b : ℝ} (hn : 0 < n) (hb : 0 < b) (hb1 : b < 1) (ht : t ≤ parada b n) :
    t < n ∧ b * n ≤ ((n - t : ℕ) : ℝ) := by
  unfold parada at ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < ⌈b * (n:ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hb hn')
  have h2 : ⌈b * (n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  refine ⟨by omega, ?_⟩
  have h3 : ⌈b * (n:ℝ)⌉₊ ≤ n - t := by omega
  calc b * n ≤ (⌈b * (n:ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((n - t : ℕ) : ℝ) := by exact_mod_cast h3

/-- La referencia marginal de `Dfis` es x/(m+1) (guardas de A1′). -/
theorem fb_refMargen (m n : ℕ) (x : ℝ) (k : Bool × Fin (m+1)) :
    referencia (Dfis m n).N x k = x / ((m:ℝ) + 1) := by
  show referencia (margenFis m) x k = _
  unfold referencia
  rw [(guardasFisicas m n).1]
  simp [Fin.sum_univ_two, pesoMargen]
  ring

/-- Recuento de las columnas libres por intervalos: es el de la mitad de columnas de `ejes`. -/
theorem fb_cuentaCol {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (hRG : numerados π t z R G) (k : Fin (m+1)) :
    ((univ.image G).filter (fun c => tramoDe m (centroCasilla n c.val) = k)).card =
      ((ejes n (vivas π t z)).filter (fun l => ejeFis m n l = (true, k))).card := by
  refine card_bij (fun c _ => n + c.val) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hk⟩ := hc
    have h1 := (dosFamilias hRG (n + (G j).val)).mpr (.inr ⟨j, rfl⟩)
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · unfold ejes; rw [mem_filter]; exact h1
    · show ejeFis m n (n + (G j).val) = (true, k)
      unfold ejeFis
      rw [if_neg (by omega), show n + (G j).val - n = (G j).val by omega, hk]
  · intro c _ c' _ h
    have h' : n + c.val = n + c'.val := h
    exact Fin.ext (by omega)
  · intro l hl
    rw [mem_filter] at hl
    obtain ⟨hl1, hl2⟩ := hl
    unfold ejes at hl1
    rw [mem_filter] at hl1
    have hnl : ¬ l < n := by
      intro h; unfold ejeFis at hl2; rw [if_pos h] at hl2; simp at hl2
    rcases (dosFamilias hRG l).mp hl1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact absurd (hi ▸ (R i).isLt) hnl
    · refine ⟨G j, ?_, hj⟩
      rw [mem_filter, mem_image]
      refine ⟨⟨j, mem_univ _, rfl⟩, ?_⟩
      unfold ejeFis at hl2
      rw [if_neg hnl] at hl2
      have h3 := (Prod.mk.inj hl2).2
      rwa [← hj, show n + (G j).val - n = (G j).val by omega] at h3

/-- Lo mismo con las filas libres. -/
theorem fb_cuentaFila {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (hRG : numerados π t z R G) (k : Fin (m+1)) :
    ((univ.image R).filter (fun c => tramoDe m (centroCasilla n c.val) = k)).card =
      ((ejes n (vivas π t z)).filter (fun l => ejeFis m n l = (false, k))).card := by
  refine card_bij (fun c _ => c.val) ?_ ?_ ?_
  · intro c hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨i, -, rfl⟩, hk⟩ := hc
    have h1 := (dosFamilias hRG (R i).val).mpr (.inl ⟨i, rfl⟩)
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · unfold ejes; rw [mem_filter]; exact h1
    · unfold ejeFis; rw [if_pos (R i).isLt, hk]
  · intro c _ c' _ h
    exact Fin.ext h
  · intro l hl
    rw [mem_filter] at hl
    obtain ⟨hl1, hl2⟩ := hl
    unfold ejes at hl1
    rw [mem_filter] at hl1
    have hl : l < n := by
      by_contra h; unfold ejeFis at hl2; rw [if_neg h] at hl2; simp at hl2
    rcases (dosFamilias hRG l).mp hl1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨R i, ?_, hi⟩
      rw [mem_filter, mem_image]
      refine ⟨⟨i, mem_univ _, rfl⟩, ?_⟩
      unfold ejeFis at hl2
      rw [if_pos hl] at hl2
      have h3 := (Prod.mk.inj hl2).2
      rwa [← hi] at h3
    · omega

/-- La discrepancia de un conjunto de filas (o columnas) libres no pasa de la marginal. -/
theorem fb_margenMitad {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} (S : Finset (Fin n)) (e : Bool)
    (hc : ∀ k : Fin (m+1), (S.filter (fun c => tramoDe m (centroCasilla n c.val) = k)).card =
      ((ejes n (vivas π t z)).filter (fun l => ejeFis m n l = (e, k))).card) :
    errorPart S (fun c => tramoDe m (centroCasilla n c.val)) n (fun _ => fraccion n t / ((m:ℝ) + 1)) ≤
      marginal (Dfis m n) π t z := by
  unfold marginal errorPart
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases e
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
    refine sum_congr rfl fun k _ => ?_
    unfold observaOblicua
    rw [hc k, fb_refMargen]
    rfl
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
    refine sum_congr rfl fun k _ => ?_
    unfold observaOblicua
    rw [hc k, fb_refMargen]
    rfl

/-- Cuenta final de una línea: |Σ/s − 1| desde la comparación con s·T y |T − 1|. -/
theorem fb_cuentaFinal {S0 T s n A E μ b : ℝ} (hs : 0 < s) (hb : 0 < b) (hbn : b * n ≤ s)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hμ : 0 ≤ μ)
    (h1 : |S0 - s * T| ≤ n * A * E + μ * n) (h2 : |T - 1| ≤ μ) :
    |S0 / s - 1| ≤ A / b * E + (1 / b + 1) * μ := by
  have e : S0 / s - 1 = (S0 - s * T) / s + (T - 1) := by field_simp; ring
  rw [e]
  have hns : n / s ≤ 1 / b := by rw [div_le_div_iff₀ hs hb]; linarith
  have h3 : |(S0 - s * T) / s| ≤ n / s * (A * E + μ) := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc _ ≤ n * A * E + μ * n := h1
      _ = n / s * (A * E + μ) * s := by field_simp; ring
  have h4 : n / s * (A * E + μ) ≤ 1 / b * (A * E + μ) :=
    mul_le_mul_of_nonneg_right hns (by positivity)
  calc |(S0 - s * T) / s + (T - 1)| ≤ |(S0 - s * T) / s| + |T - 1| := abs_add _ _
    _ ≤ 1 / b * (A * E + μ) + μ := by linarith
    _ = A / b * E + (1 / b + 1) * μ := by ring

/-- G2. Sumas del núcleo de comparación, con R6 y R7. -/
theorem sumasNucleoCond (h6 : LeyRiemannDiscrepancia) (h7 : LeyTramoIntegral) : LeySumasNucleo := by
  intro hP b hb hb1
  obtain ⟨c, A, K, hk⟩ := fb_cte hP
  have hreg := fb_nuReg hk
  have hA5 : 0 ≤ A^5 := pow_nonneg (zero_le_one.trans hk.A1) 5
  have hL5 : 0 ≤ 5 * A^5 * K := mul_nonneg (mul_nonneg (by norm_num) hA5) hk.K0
  refine ⟨A^5 / b, 5 * A^5 * K / b + 5 * A^5 * K, by positivity, by positivity, ?_⟩
  intro m n t π z R G hn ht hz hRG
  obtain ⟨htn, hbn⟩ := fb_tam hn hb hb1 ht
  have hs : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
  have hm := fm_unoPos m
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hM : 0 ≤ marginal (Dfis m n) π t z := by
    unfold marginal errorPart; exact sum_nonneg fun _ _ => abs_nonneg _
  have key : ∀ (S : Finset (Fin n)) (φ : ℝ → ℝ), Continuous φ → ∫ y in (0:ℝ)..1, φ y = 1 →
      (∀ y ∈ Set.Icc (0:ℝ) 1, |φ y| ≤ A^5) →
      (∀ y ∈ Set.Icc (0:ℝ) 1, ∀ y' ∈ Set.Icc (0:ℝ) 1, |φ y - φ y'| ≤ 5 * A^5 * K * |y - y'|) →
      errorPart S (fun c => tramoDe m (centroCasilla n c.val)) n
        (fun _ => fraccion n t / ((m:ℝ) + 1)) ≤ marginal (Dfis m n) π t z →
      |(∑ c ∈ S, φ (centroCasilla n c.val)) / ((n - t : ℕ) : ℝ) - 1| ≤
        A^5 / b * marginal (Dfis m n) π t z +
          (5 * A^5 * K / b + 5 * A^5 * K) * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) := by
    intro S φ hφc hφ1 hφA hφL hE
    obtain ⟨h1, h2⟩ := fb_linea h6 h7 (m := m) (x := fraccion n t) hn S φ hφc hφA hφL hL5
    rw [hφ1] at h2
    have hE0 : 0 ≤ errorPart S (fun c => tramoDe m (centroCasilla n c.val)) n
        (fun _ => fraccion n t / ((m:ℝ) + 1)) := sum_nonneg fun _ _ => abs_nonneg _
    have hcard : (S.card : ℝ) ≤ n := by
      exact_mod_cast (card_le_univ S).trans (Fintype.card_fin n).le
    have e1 : (n:ℝ) * ∑ k : Fin (m+1), φ (extremo m k.val) * (fraccion n t / ((m:ℝ) + 1)) =
        ((n-t:ℕ):ℝ) * ∑ k : Fin (m+1), φ (extremo m k.val) * (1 / ((m:ℝ) + 1)) := by
      rw [← fb_nx hn]
      simp only [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e1] at h1
    have h1' := h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hcard
      (div_nonneg hL5 (by positivity))) _)
    have h3 := fb_cuentaFinal hs hb hbn hA5 hE0 (div_nonneg hL5 (by positivity)) h1' h2
    refine h3.trans ?_
    have h4 : A^5 / b * errorPart S (fun c => tramoDe m (centroCasilla n c.val)) n
        (fun _ => fraccion n t / ((m:ℝ) + 1)) ≤ A^5 / b * marginal (Dfis m n) π t z :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h5 : (1 / b + 1) * (5 * A^5 * K / ((m:ℝ) + 1)) ≤
        (5 * A^5 * K / b + 5 * A^5 * K) * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) := by
      have e2 : (1 / b + 1) * (5 * A^5 * K / ((m:ℝ) + 1)) =
          (5 * A^5 * K / b + 5 * A^5 * K) * (1 / ((m:ℝ) + 1)) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    linarith
  have hφc : ∀ r : ℝ, Continuous (fun y => nuUno r y) := fun r =>
    (fb_nuCont hk).comp (continuous_const.prodMk continuous_id)
  have hφc' : ∀ y : ℝ, Continuous (fun r => nuUno r y) := fun y =>
    (fb_nuCont hk).comp (continuous_id.prodMk continuous_const)
  constructor
  · intro i
    have hr := fb_centro01 (R i).isLt
    have e : ∑ j, nucleoRef n t R G i j = (∑ c ∈ univ.image G,
        nuUno (centroCasilla n (R i).val) (centroCasilla n c.val)) / ((n - t : ℕ) : ℝ) := by
      rw [sum_image (fun x _ y _ h => hRG.2.1 h), sum_div]
      rfl
    rw [e]
    refine key _ _ (hφc _) (hk.filas _ hr) (fun y hy => (hreg (_, y) ⟨hr, hy⟩ (_, y) ⟨hr, hy⟩).1)
      (fun y hy y' hy' => ?_) (fb_margenMitad _ true (fb_cuentaCol hRG))
    have h := (hreg (_, y) ⟨hr, hy⟩ (_, y') ⟨hr, hy'⟩).2
    simp only [fb_d2, sub_self, abs_zero, zero_add] at h
    exact h
  · intro j
    have hr := fb_centro01 (G j).isLt
    have e : ∑ i, nucleoRef n t R G i j = (∑ c ∈ univ.image R,
        nuUno (centroCasilla n c.val) (centroCasilla n (G j).val)) / ((n - t : ℕ) : ℝ) := by
      rw [sum_image (fun x _ y _ h => hRG.1 h), sum_div]
      rfl
    rw [e]
    refine key _ _ (hφc' _) (hk.columnas _ hr) (fun y hy => (hreg (y, _) ⟨hy, hr⟩ (y, _) ⟨hy, hr⟩).1)
      (fun y hy y' hy' => ?_) (fb_margenMitad _ false (fb_cuentaFila hRG))
    have h := (hreg (y, _) ⟨hy, hr⟩ (y', _) ⟨hy', hr⟩).2
    simp only [fb_d2, sub_self, abs_zero, add_zero] at h
    exact h

/-! ## Parte 5. G5: el valor de un patrón -/

/-- Coordenadas de fila y de columna del vértice p = (a, b) en y = (r₀, r₁, c₀, c₁). -/
def fb_fi (p : Esquina) : Fin 4 := if p.1 then 1 else 0
def fb_co (p : Esquina) : Fin 4 := if p.2 then 3 else 2

/-- Vacancia escalada U = u + x(1 − u) del factor v en y. -/
def fb_U (x : ℝ) (y : Fin 4 → ℝ) (v : Esquina × Bool) : ℝ :=
  vacVertice y v + x * (1 - vacVertice y v)

/-- Factor 1/(U_D U_A) de los vértices del patrón; 1 en los demás. -/
def fb_if (x : ℝ) (T : Patron) (p : Esquina) (y : Fin 4 → ℝ) : ℝ :=
  if p ∈ T then 1 / fb_U x y (p, false) * (1 / fb_U x y (p, true)) else 1

/-- Factor del vértice p: ν₁ por el factor anterior. -/
def fb_h (x : ℝ) (T : Patron) (p : Esquina) (y : Fin 4 → ℝ) : ℝ :=
  nuUno (y (fb_fi p)) (y (fb_co p)) * fb_if x T p y

/-- Φ_T = ∏ ν₁ · ∏_{v ∈ T} 1/(U_D U_A). -/
def fb_Phi (x : ℝ) (T : Patron) (y : Fin 4 → ℝ) : ℝ := ∏ p : Esquina, fb_h x T p y

/-- Integrando de la referencia de R5: x⁴ ∏_T U_D U_A. -/
def fb_g (x : ℝ) (T : Patron) (y : Fin 4 → ℝ) : ℝ := x^4 * ∏ v ∈ factoresVertice T, fb_U x y v

/-- Cubo unidad y distancia ℓ¹ en (r₀, r₁, c₀, c₁). -/
def fb_C4 : Set (Fin 4 → ℝ) := Set.Icc 0 1
def fb_d4 (y y' : Fin 4 → ℝ) : ℝ := ∑ i, |y i - y' i|

/-- Cotas de las constantes de los factores. -/
def fb_Mh (c A : ℝ) : ℝ := A^5 * (1 / c^2)
def fb_Lh (c A K : ℝ) : ℝ := A^5 * (2 * K / c^3) + 1 / c^2 * (5 * A^5 * K)

theorem fb_vacV (y : Fin 4 → ℝ) (p : Esquina) :
    vacVertice y (p, false) = vacDif (y (fb_fi p) - y (fb_co p)) ∧
      vacVertice y (p, true) = vacSum (y (fb_fi p) + y (fb_co p)) := ⟨rfl, rfl⟩

theorem fb_C4mem {y : Fin 4 → ℝ} (hy : y ∈ fb_C4) (i : Fin 4) : y i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hy.1 i, hy.2 i⟩

theorem fb_d4Pos : ∀ y ∈ fb_C4, ∀ y' ∈ fb_C4, 0 ≤ fb_d4 y y' :=
  fun _ _ _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem fb_d4Par (y y' : Fin 4 → ℝ) (p : Esquina) :
    |y (fb_fi p) - y' (fb_fi p)| + |y (fb_co p) - y' (fb_co p)| ≤ fb_d4 y y' := by
  unfold fb_d4
  rw [Fin.sum_univ_four]
  have h0 := abs_nonneg (y 0 - y' 0)
  have h1 := abs_nonneg (y 1 - y' 1)
  have h2 := abs_nonneg (y 2 - y' 2)
  have h3 := abs_nonneg (y 3 - y' 3)
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp only [fb_fi, fb_co, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem fb_regNuV {c A K : ℝ} (hk : fb_Cte c A K) (p : Esquina) :
    fb_Reg fb_C4 fb_d4 (fun y => nuUno (y (fb_fi p)) (y (fb_co p))) (A^5) (5 * A^5 * K * 1) := by
  have hL : 0 ≤ 5 * A^5 * K :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hk.A1) 5)) hk.K0
  exact fb_regComp (S := fb_C2) (δ := fb_d2) (f := fun q : ℝ × ℝ => nuUno q.1 q.2)
    (fun y : Fin 4 → ℝ => (y (fb_fi p), y (fb_co p)))
    (fun y hy => ⟨fb_C4mem hy _, fb_C4mem hy _⟩) hL
    (fun y _ y' _ => by rw [one_mul]; exact fb_d4Par y y' p) (fb_nuReg hk)

theorem fb_regU {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (v : Esquina × Bool) :
    (∀ y, c ≤ fb_U x y v) ∧ fb_Reg fb_C4 fb_d4 (fun y => fb_U x y v) 1 K := by
  obtain ⟨p, e⟩ := v
  have hu : ∀ y, (c ≤ vacVertice y (p, e) ∧ vacVertice y (p, e) ≤ 1) ∧
      ∀ y', |vacVertice y (p, e) - vacVertice y' (p, e)| ≤ K * fb_d4 y y' := by
    intro y
    have hd := fb_d4Par y
    cases e
    · rw [(fb_vacV y p).1, hk.dif]
      refine ⟨hk.restaC _, fun y' => ?_⟩
      rw [(fb_vacV y' p).1, hk.dif]
      refine (hk.lipR _ _).trans (mul_le_mul_of_nonneg_left ?_ hk.K0)
      calc |(y (fb_fi p) - y (fb_co p)) - (y' (fb_fi p) - y' (fb_co p))|
          = |(y (fb_fi p) - y' (fb_fi p)) - (y (fb_co p) - y' (fb_co p))| := by ring_nf
        _ ≤ |y (fb_fi p) - y' (fb_fi p)| + |y (fb_co p) - y' (fb_co p)| := abs_sub _ _
        _ ≤ fb_d4 y y' := hd y' p
    · rw [(fb_vacV y p).2, hk.sum]
      refine ⟨hk.sumaC _, fun y' => ?_⟩
      rw [(fb_vacV y' p).2, hk.sum]
      refine (hk.lipS _ _).trans (mul_le_mul_of_nonneg_left ?_ hk.K0)
      calc |(y (fb_fi p) + y (fb_co p)) - (y' (fb_fi p) + y' (fb_co p))|
          = |(y (fb_fi p) - y' (fb_fi p)) + (y (fb_co p) - y' (fb_co p))| := by ring_nf
        _ ≤ |y (fb_fi p) - y' (fb_fi p)| + |y (fb_co p) - y' (fb_co p)| := abs_add _ _
        _ ≤ fb_d4 y y' := hd y' p
  refine ⟨fun y => ?_, fun y _ y' _ => ?_⟩
  · have h := (hu y).1
    unfold fb_U
    nlinarith
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hu y
    have h4 := (hu y').1
    show |fb_U x y (p, e)| ≤ 1 ∧ |fb_U x y (p, e) - fb_U x y' (p, e)| ≤ K * fb_d4 y y'
    unfold fb_U
    constructor
    · rw [abs_le]; constructor <;> nlinarith [hk.c0]
    · have he : vacVertice y (p, e) + x * (1 - vacVertice y (p, e)) -
          (vacVertice y' (p, e) + x * (1 - vacVertice y' (p, e))) =
          (1 - x) * (vacVertice y (p, e) - vacVertice y' (p, e)) := by ring
      rw [he, abs_mul, abs_of_nonneg (by linarith)]
      calc (1 - x) * |vacVertice y (p, e) - vacVertice y' (p, e)|
          ≤ 1 * |vacVertice y (p, e) - vacVertice y' (p, e)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ K * fb_d4 y y' := by rw [one_mul]; exact h3 y'

theorem fb_regIf {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron)
    (p : Esquina) : fb_Reg fb_C4 fb_d4 (fb_if x T p) (1 / c^2) (2 * K / c^3) := by
  have hc := hk.c0
  have hc1 : 1 ≤ 1 / c^2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith [hk.c1]
  have hK3 : 0 ≤ 2 * K / c^3 := div_nonneg (mul_nonneg (by norm_num) hk.K0) (by positivity)
  by_cases hp : p ∈ T
  · have e : fb_if x T p = fun y => 1 / fb_U x y (p, false) * (1 / fb_U x y (p, true)) := by
      funext y; simp only [fb_if, hp, if_true]
    rw [e]
    obtain ⟨hF0, hF⟩ := fb_regU hk hx0 hx1 (p, false)
    obtain ⟨hT0, hT⟩ := fb_regU hk hx0 hx1 (p, true)
    have h := fb_regMul (fb_regInv hc (fun y _ => hF0 y) hF) (fb_regInv hc (fun y _ => hT0 y) hT)
    refine fb_regMono h (le_of_eq (by field_simp; ring)) (le_of_eq (by field_simp; ring)) fb_d4Pos
  · have e : fb_if x T p = fun _ => 1 := by
      funext y; simp only [fb_if, hp, if_false]
    rw [e]
    have h := fb_regConst fb_C4 fb_d4 (1:ℝ)
    rw [abs_one] at h
    exact fb_regMono h hc1 hK3 fb_d4Pos

theorem fb_regH {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron)
    (p : Esquina) : fb_Reg fb_C4 fb_d4 (fb_h x T p) (fb_Mh c A) (fb_Lh c A K) := by
  have h := fb_regMul (fb_regNuV hk p) (fb_regIf hk hx0 hx1 T p)
  refine fb_regMono h le_rfl (le_of_eq ?_) fb_d4Pos
  unfold fb_Lh
  ring

theorem fb_MhUno {c A K : ℝ} (hk : fb_Cte c A K) : 1 ≤ fb_Mh c A := by
  have hc := hk.c0
  have hc1 : 1 ≤ 1 / c^2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith [hk.c1]
  unfold fb_Mh
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk.A1) hc1

theorem fb_LhPos {c A K : ℝ} (hk : fb_Cte c A K) : 0 ≤ fb_Lh c A K := by
  have hc := hk.c0
  have hA := pow_nonneg (zero_le_one.trans hk.A1) 5
  unfold fb_Lh
  have := hk.K0
  have h1 : 0 ≤ 2 * K / c^3 := div_nonneg (by linarith) (by positivity)
  positivity

/-- Regularidad de Φ_T en el cubo: cota Mh⁴ y oscilación 4·Mh⁴·Lh·δ. -/
theorem fb_regPhi {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron) :
    fb_Reg fb_C4 fb_d4 (fb_Phi x T) (fb_Mh c A ^ 4) (4 * fb_Mh c A ^ 4 * fb_Lh c A K) := by
  have h := fb_regProd (univ : Finset Esquina) (fun p => fb_h x T p) (fb_MhUno hk) (fb_LhPos hk)
    fb_d4Pos (fun p _ => fb_regH hk hx0 hx1 T p)
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool] at h
  exact h

theorem fb_contU (x : ℝ) (v : Esquina × Bool) :
    Continuous (fun y => fb_U x y v) := by
  unfold fb_U
  exact (fm_contVertice v).add (continuous_const.mul (continuous_const.sub (fm_contVertice v)))

theorem fb_contPhi {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron) :
    Continuous (fb_Phi x T) := by
  unfold fb_Phi
  refine continuous_finset_prod _ fun p _ => ?_
  unfold fb_h
  have hc1 : Continuous (fun y : Fin 4 → ℝ => (y (fb_fi p), y (fb_co p))) :=
    (continuous_apply (fb_fi p)).prodMk (continuous_apply (fb_co p))
  refine ((fb_nuCont hk).comp hc1).mul ?_
  unfold fb_if
  split_ifs
  · have h0 : ∀ v y, fb_U x y v ≠ 0 := fun v y => (hk.c0.trans_le ((fb_regU hk hx0 hx1 v).1 y)).ne'
    exact (continuous_const.div (fb_contU x _) (h0 _)).mul
      (continuous_const.div (fb_contU x _) (h0 _))
  · exact continuous_const

/-- Producto de las cuatro densidades de los vértices. -/
theorem fb_prodNu (y : Fin 4 → ℝ) :
    ∏ p : Esquina, nuUno (y (fb_fi p)) (y (fb_co p)) =
      nuUno (y 0) (y 2) * nuUno (y 0) (y 3) * nuUno (y 1) (y 2) * nuUno (y 1) (y 3) := by
  rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  simp only [fb_fi, fb_co, if_true, Bool.false_eq_true, if_false]
  ring

/-- Φ_T · x⁴ ∏_T U_D U_A = x⁴ ∏ ν₁: el producto no depende del patrón. -/
theorem fb_PhiG {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron)
    (y : Fin 4 → ℝ) :
    fb_Phi x T y * fb_g x T y = x^4 * ∏ p : Esquina, nuUno (y (fb_fi p)) (y (fb_co p)) := by
  have h0 : ∀ v, fb_U x y v ≠ 0 := fun v => (hk.c0.trans_le ((fb_regU hk hx0 hx1 v).1 y)).ne'
  unfold fb_Phi fb_g fb_h
  rw [prod_mul_distrib]
  have e1 : ∏ p : Esquina, fb_if x T p y =
      ∏ p ∈ T, (1 / fb_U x y (p, false) * (1 / fb_U x y (p, true))) := by
    unfold fb_if
    rw [prod_ite_mem, univ_inter]
  have e2 : ∏ v ∈ factoresVertice T, fb_U x y v =
      ∏ p ∈ T, (fb_U x y (p, true) * fb_U x y (p, false)) := by
    unfold factoresVertice
    rw [prod_product]
    exact prod_congr rfl fun p _ => Fintype.prod_bool _
  rw [e1, e2]
  have e3 : (∏ p ∈ T, (1 / fb_U x y (p, false) * (1 / fb_U x y (p, true)))) *
      ∏ p ∈ T, (fb_U x y (p, true) * fb_U x y (p, false)) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p _ => ?_
    field_simp [h0 (p, false), h0 (p, true)]
    ring
  calc (∏ p : Esquina, nuUno (y (fb_fi p)) (y (fb_co p))) *
        (∏ p ∈ T, (1 / fb_U x y (p, false) * (1 / fb_U x y (p, true)))) *
        (x^4 * ∏ p ∈ T, (fb_U x y (p, true) * fb_U x y (p, false)))
      = x^4 * (∏ p : Esquina, nuUno (y (fb_fi p)) (y (fb_co p))) *
        ((∏ p ∈ T, (1 / fb_U x y (p, false) * (1 / fb_U x y (p, true)))) *
          ∏ p ∈ T, (fb_U x y (p, true) * fb_U x y (p, false))) := by ring
    _ = _ := by rw [e3, mul_one]

/-- Centros (r₀, r₁, c₀, c₁) de una cuaterna del tablero. -/
def fb_cen {n : ℕ} (y : Cuadro n) : Fin 4 → ℝ :=
  ![centroCasilla n (y.1 false).val, centroCasilla n (y.1 true).val,
    centroCasilla n (y.2 false).val, centroCasilla n (y.2 true).val]

theorem fb_cenFi {n : ℕ} (y : Cuadro n) (p : Esquina) :
    fb_cen y (fb_fi p) = centroCasilla n (y.1 p.1).val ∧
      fb_cen y (fb_co p) = centroCasilla n (y.2 p.2).val := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem fb_cenC4 {n : ℕ} (y : Cuadro n) : fb_cen y ∈ fb_C4 := by
  have h : ∀ i, 0 ≤ fb_cen y i ∧ fb_cen y i ≤ 1 := by
    intro i
    fin_cases i
    · exact fb_centro01 (y.1 false).isLt
    · exact fb_centro01 (y.1 true).isLt
    · exact fb_centro01 (y.2 false).isLt
    · exact fb_centro01 (y.2 true).isLt
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- Cada coordenada de una caja es un intervalo [k/(m+1), (k+1)/(m+1)] con k ≤ m. -/
theorem fb_cajaCoord (m : ℕ) (u : Caja (m+1)) (i : Fin 4) :
    ∃ k : ℕ, k ≤ m ∧ cajaInf m u i = extremo m k ∧ cajaSup m u i = extremo m (k+1) := by
  fin_cases i
  · exact ⟨_, Nat.lt_succ_iff.mp (u.1 false).isLt, rfl, rfl⟩
  · exact ⟨_, Nat.lt_succ_iff.mp (u.1 true).isLt, rfl, rfl⟩
  · exact ⟨_, Nat.lt_succ_iff.mp (u.2 false).isLt, rfl, rfl⟩
  · exact ⟨_, Nat.lt_succ_iff.mp (u.2 true).isLt, rfl, rfl⟩

theorem fb_infC4 (m : ℕ) (u : Caja (m+1)) : cajaInf m u ∈ fb_C4 := by
  have h : ∀ i, cajaInf m u i ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    obtain ⟨k, hk, e, -⟩ := fb_cajaCoord m u i
    rw [e]
    exact fb_extremo01 (by omega)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem fb_cajaC4 (m : ℕ) (u : Caja (m+1)) (y : Fin 4 → ℝ)
    (hy : y ∈ Set.Icc (cajaInf m u) (cajaSup m u)) :
    y ∈ fb_C4 ∧ fb_d4 y (cajaInf m u) ≤ 4 / ((m:ℝ) + 1) := by
  have h : ∀ i, y i ∈ Set.Icc (0:ℝ) 1 ∧ |y i - cajaInf m u i| ≤ 1 / ((m:ℝ) + 1) := by
    intro i
    obtain ⟨k, hk, e1, e2⟩ := fb_cajaCoord m u i
    have h1 := hy.1 i
    have h2 := hy.2 i
    rw [e1] at h1 ⊢
    rw [e2] at h2
    have h3 := fm_extremoPaso m k
    have h4 := fb_extremo01 (m := m) (k := k+1) (by omega)
    refine ⟨⟨(fm_extremoPos m k).trans h1, h2.trans h4.2⟩, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨⟨fun i => (h i).1.1, fun i => (h i).1.2⟩, ?_⟩
  unfold fb_d4
  calc ∑ i, |y i - cajaInf m u i| ≤ ∑ _i : Fin 4, 1 / ((m:ℝ) + 1) := sum_le_sum fun i _ => (h i).2
    _ = 4 / ((m:ℝ) + 1) := by simp; ring

/-- El centro de una casilla está en el intervalo de su esquina. -/
theorem fb_centroEnTramo {m n : ℕ} (i : Fin n) :
    extremo m (tramoDe m (centroCasilla n i.val)).val ≤ centroCasilla n i.val ∧
      centroCasilla n i.val ≤ extremo m ((tramoDe m (centroCasilla n i.val)).val + 1) := by
  have h := fm_centro i.isLt
  have h2 := (fm_tramoDe (m := m) h.1.le h.2 (tramoDe m (centroCasilla n i.val))).mp rfl
  exact ⟨h2.1, h2.2.le⟩

/-- Los centros de una cuaterna están en la caja de `Dfis` que le corresponde. -/
theorem fb_cenCaja {m n : ℕ} (y : Cuadro n) :
    fb_cen y ∈ Set.Icc (cajaInf m (caja (Dfis m n) y)) (cajaSup m (caja (Dfis m n) y)) := by
  have h : ∀ i, cajaInf m (caja (Dfis m n) y) i ≤ fb_cen y i ∧
      fb_cen y i ≤ cajaSup m (caja (Dfis m n) y) i := by
    intro i
    fin_cases i
    · exact fb_centroEnTramo (y.1 false)
    · exact fb_centroEnTramo (y.1 true)
    · exact fb_centroEnTramo (y.2 false)
    · exact fb_centroEnTramo (y.2 true)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem fb_gAcot {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron) (y : Fin 4 → ℝ) :
    0 ≤ fb_g x T y ∧ fb_g x T y ≤ 1 := by
  have hU : ∀ v, 0 ≤ fb_U x y v ∧ fb_U x y v ≤ 1 := by
    intro v
    have h := fm_vertice y v
    unfold fb_U
    constructor <;> nlinarith
  unfold fb_g
  constructor
  · exact mul_nonneg (pow_nonneg hx0 4) (prod_nonneg fun v _ => (hU v).1)
  · exact mul_le_one₀ (pow_le_one₀ hx0 hx1) (prod_nonneg fun v _ => (hU v).1)
      (prod_le_one (fun v _ => (hU v).1) (fun v _ => (hU v).2))

theorem fb_contG (x : ℝ) (T : Patron) : Continuous (fb_g x T) := by
  unfold fb_g
  exact continuous_const.mul (continuous_finset_prod _ fun v _ => fb_contU x v)

theorem fb_intG {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron) :
    ∫ y in Set.Icc (0 : Fin 4 → ℝ) 1, |fb_g x T y| ≤ 1 := by
  have hv : MeasureTheory.volume.real (Set.Icc (0 : Fin 4 → ℝ) 1) = 1 := by
    rw [MeasureTheory.Measure.real_def, Real.volume_Icc_pi_toReal (fun i => by simp)]
    simp
  have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := Set.Icc (0 : Fin 4 → ℝ) 1) (f := fun y => |fb_g x T y|) (C := 1)
    isCompact_Icc.measure_lt_top (fun y _ => by
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (fb_gAcot hx0 hx1 T y).1]
      exact (fb_gAcot hx0 hx1 T y).2)
  rw [hv, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem fb_intPhiG {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (T : Patron) :
    ∫ y in Set.Icc (0 : Fin 4 → ℝ) 1, fb_Phi x T y * fb_g x T y = x^4 * centroPatrones := by
  have e : (fun y => fb_Phi x T y * fb_g x T y) = fun y => x^4 *
      (nuUno (y 0) (y 2) * nuUno (y 0) (y 3) * nuUno (y 1) (y 2) * nuUno (y 1) (y 3)) := by
    funext y; rw [fb_PhiG hk hx0 hx1 T y, fb_prodNu]
  rw [e, MeasureTheory.integral_const_mul]
  rfl

theorem fb_x01 {n t : ℕ} (hn : 0 < n) (htn : t < n) : 0 < fraccion n t ∧ fraccion n t ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold fraccion
  constructor
  · exact div_pos (by exact_mod_cast (show 0 < n - t by omega)) hn'
  · rw [div_le_one hn']
    exact_mod_cast Nat.sub_le n t

/-- Suma de Φ_T en los centros de las cuaternas disponibles frente a n⁴x⁴·∫∏ν₁: discrepancia de
cajas (R6), referencia integral (R5) y cuadratura por cajas (R7′). -/
theorem fb_riemannCuadros (h5 : LeyReferenciaIntegral) (h6 : LeyRiemannDiscrepancia)
    (h7' : LeyCajaIntegral) {c A K : ℝ} (hk : fb_Cte c A K) {m n t : ℕ} {π : OrdenFila n}
    {z : Posicion n} (T : Patron) (hn : 0 < n) (htn : t < n) :
    |∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y) -
        (n:ℝ)^4 * ((fraccion n t)^4 * centroPatrones)| ≤
      (n:ℝ)^4 * (fb_Mh c A ^ 4 * parcela (Dfis m n) π t z T +
        2 * (4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)))) := by
  obtain ⟨hx0, hx1⟩ := fb_x01 hn htn
  have hreg := fb_regPhi hk hx0.le hx1 T
  have hLφ : 0 ≤ 4 * fb_Mh c A ^ 4 * fb_Lh c A K :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans (fb_MhUno hk)) 4))
      (fb_LhPos hk)
  have hω : 0 ≤ 4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)) :=
    mul_nonneg hLφ (by positivity)
  have hbox : ∀ u (y : Fin 4 → ℝ), y ∈ Set.Icc (cajaInf m u) (cajaSup m u) →
      |fb_Phi (fraccion n t) T y - fb_Phi (fraccion n t) T (cajaInf m u)| ≤
        4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)) := by
    intro u y hy
    obtain ⟨hyC, hyd⟩ := fb_cajaC4 m u y hy
    exact (hreg y hyC (cajaInf m u) (fb_infC4 m u)).2.trans (mul_le_mul_of_nonneg_left hyd hLφ)
  have hR6 := h6 (κ := Caja (m+1)) (cuadros n (vivas π t z) T) (caja (Dfis m n)) (n^4)
    (fun y => fb_Phi (fraccion n t) T (fb_cen y)) (fun u => fb_Phi (fraccion n t) T (cajaInf m u))
    (referencia ((Dfis m n).R T) (fraccion n t)) (fb_Mh c A ^ 4)
    (4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1))) (by positivity)
    (fun u => (hreg _ (fb_infC4 m u) _ (fb_infC4 m u)).1)
    (fun y _ => hbox _ _ (fb_cenCaja y))
  have hR7 := h7' m (fb_Phi (fraccion n t) T) (fb_g (fraccion n t) T)
    (fun u => fb_Phi (fraccion n t) T (cajaInf m u))
    (4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)))
    (fb_contPhi hk hx0.le hx1 T) (fb_contG _ T).integrableOn_Icc (fun u y hy => hbox u y hy)
  have hR5 := (h5 m n (fraccion n t)).2.2.1 T
  beta_reduce at hR6 hR7
  have e1 : ∑ u, fb_Phi (fraccion n t) T (cajaInf m u) * referencia ((Dfis m n).R T) (fraccion n t) u =
      ∑ u, fb_Phi (fraccion n t) T (cajaInf m u) *
        ∫ y in Set.Icc (cajaInf m u) (cajaSup m u), fb_g (fraccion n t) T y := by
    refine sum_congr rfl fun u _ => ?_
    rw [show (Dfis m n).R T = cajaFis m T from rfl, hR5 u]
    rfl
  rw [e1] at hR6
  rw [fb_intPhiG hk hx0.le hx1 T] at hR7
  have hint := fb_intG hx0.le hx1 T
  have hcard : ((cuadros n (vivas π t z) T).card : ℝ) ≤ (n:ℝ)^4 := by
    have h1 := card_le_univ (cuadros n (vivas π t z) T)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    have h2 : ((cuadros n (vivas π t z) T).card : ℝ) ≤ ((n^2 * n^2 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [show ((n^2 * n^2 : ℕ) : ℝ) = (n:ℝ)^4 by push_cast; ring] at h2
    exact h2
  have hpar : errorPart (cuadros n (vivas π t z) T) (caja (Dfis m n)) (n^4)
      (referencia ((Dfis m n).R T) (fraccion n t)) = parcela (Dfis m n) π t z T := rfl
  rw [hpar] at hR6
  push_cast at hR6
  have hR7' : |∑ u, fb_Phi (fraccion n t) T (cajaInf m u) *
      (∫ y in Set.Icc (cajaInf m u) (cajaSup m u), fb_g (fraccion n t) T y) -
        (fraccion n t)^4 * centroPatrones| ≤ 4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)) :=
    hR7.trans (mul_le_of_le_one_right hω hint)
  have hn4 : (0:ℝ) ≤ (n:ℝ)^4 := by positivity
  set S2 := ∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)
  set S1 := ∑ u, fb_Phi (fraccion n t) T (cajaInf m u) *
      (∫ y in Set.Icc (cajaInf m u) (cajaSup m u), fb_g (fraccion n t) T y)
  set ω := 4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1))
  calc |S2 - (n:ℝ)^4 * ((fraccion n t)^4 * centroPatrones)|
      = |(S2 - (n:ℝ)^4 * S1) + (n:ℝ)^4 * (S1 - (fraccion n t)^4 * centroPatrones)| := by ring_nf
    _ ≤ |S2 - (n:ℝ)^4 * S1| + (n:ℝ)^4 * |S1 - (fraccion n t)^4 * centroPatrones| := by
        refine (abs_add _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg hn4]
    _ ≤ ((n:ℝ)^4 * fb_Mh c A ^ 4 * parcela (Dfis m n) π t z T + ω * (n:ℝ)^4) + (n:ℝ)^4 * ω :=
        add_le_add (hR6.trans (add_le_add_left (mul_le_mul_of_nonneg_left hcard hω) _))
          (mul_le_mul_of_nonneg_left hR7' hn4)
    _ = (n:ℝ)^4 * (fb_Mh c A ^ 4 * parcela (Dfis m n) π t z T + 2 * ω) := by ring

/-! ### Semillas de las casillas -/

/-- Núcleo de una casilla: ν₁/(U_D U_A) en (r, c). -/
def fb_k (x r c : ℝ) : ℝ :=
  nuUno r c * (1 / (vacDif (r - c) + x * (1 - vacDif (r - c))) *
    (1 / (vacSum (r + c) + x * (1 - vacSum (r + c)))))

theorem fb_hK (x : ℝ) (T : Patron) (p : Esquina) (y : Fin 4 → ℝ) :
    fb_h x T p y = if p ∈ T then fb_k x (y (fb_fi p)) (y (fb_co p))
      else nuUno (y (fb_fi p)) (y (fb_co p)) := by
  unfold fb_h fb_if fb_k fb_U
  split_ifs
  · rw [(fb_vacV y p).1, (fb_vacV y p).2]
  · rw [mul_one]

theorem fb_kAcot {c A K x : ℝ} (hk : fb_Cte c A K) (hx0 : 0 ≤ x) (r s : ℝ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < fb_k x r s ∧ fb_k x r s ≤ fb_Mh c A := by
  have hc := hk.c0
  have hD := (hk.restaC (r - s))
  have hA := (hk.sumaC (r + s))
  rw [← hk.dif] at hD
  rw [← hk.sum] at hA
  have hUD : c ≤ vacDif (r - s) + x * (1 - vacDif (r - s)) := by nlinarith
  have hUA : c ≤ vacSum (r + s) + x * (1 - vacSum (r + s)) := by nlinarith
  have hν0 : 0 < nuUno r s := (mul_pos hk.b0 (pow_pos hc 4)).trans_le (fb_nuBaja hk r s)
  have hν1 : nuUno r s ≤ A^5 := by
    have h := ((fb_nuReg hk) (r, s) ⟨hr, hs⟩ (r, s) ⟨hr, hs⟩).1
    exact (le_abs_self _).trans h
  have i1 : 1 / (vacDif (r - s) + x * (1 - vacDif (r - s))) ≤ 1 / c :=
    one_div_le_one_div_of_le hc hUD
  have i2 : 1 / (vacSum (r + s) + x * (1 - vacSum (r + s))) ≤ 1 / c :=
    one_div_le_one_div_of_le hc hUA
  have p1 : 0 < 1 / (vacDif (r - s) + x * (1 - vacDif (r - s))) := one_div_pos.mpr (hc.trans_le hUD)
  have p2 : 0 < 1 / (vacSum (r + s) + x * (1 - vacSum (r + s))) := one_div_pos.mpr (hc.trans_le hUA)
  unfold fb_k fb_Mh
  refine ⟨mul_pos hν0 (mul_pos p1 p2), ?_⟩
  have e : (1:ℝ) / c^2 = 1 / c * (1 / c) := by rw [one_div_mul_one_div, sq]
  rw [e]
  exact mul_le_mul hν1 (mul_le_mul i1 i2 p2.le (by positivity)) (mul_pos p1 p2).le
    (pow_nonneg (zero_le_one.trans hk.A1) 5)

theorem fb_coordD {n : ℕ} (i c : Fin n) :
    2*n + (ReinasEnergia.idD i c).val < 4*n ∧
      coordOblicua n (2*n + (ReinasEnergia.idD i c).val) =
        centroCasilla n i.val - centroCasilla n c.val := by
  have hi := i.isLt
  have hc := c.isLt
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (ReinasEnergia.idD i c).val = n + i.val - c.val := rfl
  refine ⟨by omega, ?_⟩
  unfold coordOblicua centroCasilla
  rw [if_pos (by omega), h1]
  have h2 : ((2*n + (n + i.val - c.val) : ℕ) : ℝ) = 3 * (n:ℝ) + i.val - c.val := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h2]
  field_simp
  ring

theorem fb_coordA {n : ℕ} (i c : Fin n) :
    ¬ (4*n + (ReinasEnergia.idA i c).val < 4*n) ∧
      coordOblicua n (4*n + (ReinasEnergia.idA i c).val) =
        centroCasilla n i.val + centroCasilla n c.val := by
  have hi := i.isLt
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (ReinasEnergia.idA i c).val = i.val + c.val + 1 := rfl
  refine ⟨by omega, ?_⟩
  unfold coordOblicua centroCasilla
  rw [if_neg (by omega), h1]
  push_cast
  field_simp
  ring

/-- La semilla de la casilla (i, c) es ν₁/(s U_D U_A) en sus centros (R3 y P1). -/
theorem fb_semillaK {c A K : ℝ} (hk : fb_Cte c A K) (hP : LeyPerfilUno) (h3 : LeySemillaProducto)
    {n t : ℕ} {L : Finset ℕ} (hn : 0 < n) (htn : t < n) (i c' : Fin n) (hL : cuatro i c' ⊆ L) :
    semillaPeso n L (fraccion n t) (cuatro i c') =
      fb_k (fraccion n t) (centroCasilla n i.val) (centroCasilla n c'.val) /
        ((n - t : ℕ) : ℝ) := by
  obtain ⟨hx0, hx1⟩ := fb_x01 hn htn
  have hc := hk.c0
  rw [(h3 hP hn hx0).1 i c' hL]
  obtain ⟨hD1, hD2⟩ := fb_coordD i c'
  obtain ⟨hA1, hA2⟩ := fb_coordA i c'
  unfold semillaCasilla fb_k vacRef vacLinea
  rw [if_pos hD1, if_neg hA1, hD2, hA2, ← fb_nx hn]
  set r := centroCasilla n i.val
  set s := centroCasilla n c'.val
  set x := fraccion n t
  have hD := hk.restaC (r - s)
  have hA := hk.sumaC (r + s)
  rw [← hk.dif] at hD
  rw [← hk.sum] at hA
  have hUD : vacDif (r - s) + x * (1 - vacDif (r - s)) ≠ 0 := by nlinarith
  have hUA : vacSum (r + s) + x * (1 - vacSum (r + s)) ≠ 0 := by nlinarith
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx' : x ≠ 0 := hx0.ne'
  unfold nuUno densidadUno
  rw [← hk.dif, ← hk.sum]
  ring

/-- |eᵘ − 1| ≤ |u| e^|u|. -/
theorem fb_expUno (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_lt 0 u with hu | hu
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hu]
    have h2 := Real.add_one_le_exp (-u)
    have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos u]
  · have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu.le
    rw [abs_of_nonpos (by linarith), abs_of_neg hu]
    have h2 := Real.add_one_le_exp u
    have h3 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    nlinarith

/-- Peso de una cuaterna disponible frente a Φ_T(centros)/s⁴: desvío ε de las masas. -/
theorem fb_pesoCerca {c A K : ℝ} (hk : fb_Cte c A K) (hP : LeyPerfilUno)
    (h3 : LeySemillaProducto) {n t : ℕ} {L : Finset ℕ} {q : ReinasTrayecto.Peso} {ε : ℝ}
    (hn : 0 < n) (htn : t < n) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq : CercaSemilla n L (fraccion n t) q ε) (T : Patron) (y : Cuadro n)
    (hy : ∀ p ∈ T, visto y p ⊆ L) :
    |∏ p : Esquina, (if p ∈ T then q (visto y p) else
        nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) /
          ((n - t : ℕ) : ℝ)) -
      fb_Phi (fraccion n t) T (fb_cen y) / ((n - t : ℕ) : ℝ)^4| ≤
      fb_Mh c A ^ 4 / ((n - t : ℕ) : ℝ)^4 * (4 * ε * Real.exp 4) := by
  obtain ⟨hx0, hx1⟩ := fb_x01 hn htn
  have hs : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
  let θ : Esquina → ℝ := fun p => if p ∈ T then
    Real.log (q (visto y p) / semillaPeso n L (fraccion n t) (visto y p)) else 0
  have hfac : ∀ p : Esquina, (if p ∈ T then q (visto y p) else
      nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) / ((n - t : ℕ) : ℝ)) =
      fb_h (fraccion n t) T p (fb_cen y) / ((n - t : ℕ) : ℝ) * Real.exp (θ p) := by
    intro p
    rw [fb_hK, (fb_cenFi y p).1, (fb_cenFi y p).2]
    by_cases hp : p ∈ T
    · simp only [hp, if_true, θ]
      have hsem := fb_semillaK hk hP h3 (L := L) hn htn (y.1 p.1) (y.2 p.2) (hy p hp)
      have hk0 := (fb_kAcot hk hx0.le _ _ (fb_centro01 (y.1 p.1).isLt)
        (fb_centro01 (y.2 p.2).isLt)).1
      have hq0 := (hq (y.1 p.1) (y.2 p.2) (hy p hp)).1
      change 0 < q (visto y p) at hq0
      change semillaPeso n L (fraccion n t) (visto y p) = _ at hsem
      rw [Real.exp_log (div_pos hq0 (by rw [hsem]; exact div_pos hk0 hs)), hsem]
      field_simp
      ring
    · simp only [hp, if_false, θ, Real.exp_zero, mul_one]
  have hprod : ∏ p : Esquina, (if p ∈ T then q (visto y p) else
      nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) / ((n - t : ℕ) : ℝ)) =
      fb_Phi (fraccion n t) T (fb_cen y) / ((n - t : ℕ) : ℝ)^4 * Real.exp (∑ p, θ p) := by
    rw [prod_congr rfl fun p _ => hfac p, prod_mul_distrib, prod_div_distrib, Real.exp_sum]
    simp only [prod_const, card_univ, Fintype.card_prod, Fintype.card_bool]
    rfl
  have hθ : ∀ p, |θ p| ≤ ε := by
    intro p
    by_cases hp : p ∈ T
    · simp only [hp, if_true, θ]
      exact (hq (y.1 p.1) (y.2 p.2) (hy p hp)).2
    · simp only [hp, if_false, θ, abs_zero]
      exact hε0
  have hsum : |∑ p, θ p| ≤ 4 * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p, |θ p| ≤ ∑ _p : Esquina, ε := sum_le_sum fun p _ => hθ p
      _ = 4 * ε := by simp
  have hexp : |Real.exp (∑ p, θ p) - 1| ≤ 4 * ε * Real.exp 4 := by
    refine (fb_expUno _).trans ?_
    exact mul_le_mul hsum (Real.exp_le_exp.mpr (hsum.trans (by linarith))) (Real.exp_pos _).le
      (by linarith)
  have hΦ : |fb_Phi (fraccion n t) T (fb_cen y)| ≤ fb_Mh c A ^ 4 :=
    ((fb_regPhi hk hx0.le hx1 T) _ (fb_cenC4 y) _ (fb_cenC4 y)).1
  rw [hprod]
  have e : fb_Phi (fraccion n t) T (fb_cen y) / ((n - t : ℕ) : ℝ)^4 * Real.exp (∑ p, θ p) -
      fb_Phi (fraccion n t) T (fb_cen y) / ((n - t : ℕ) : ℝ)^4 =
      fb_Phi (fraccion n t) T (fb_cen y) / ((n - t : ℕ) : ℝ)^4 * (Real.exp (∑ p, θ p) - 1) := by
    ring
  rw [e, abs_mul, abs_div, abs_of_pos (pow_pos hs 4)]
  exact mul_le_mul (div_le_div_of_nonneg_right hΦ (pow_pos hs 4).le) hexp (abs_nonneg _)
    (div_nonneg (pow_nonneg (zero_le_one.trans (fb_MhUno hk)) 4) (pow_pos hs 4).le)

/-! ### Cuaternas ordinarias y `cuadros` -/

theorem fb_inyCuadro {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (hRG : numerados π t z R G) :
    Function.Injective (fun x : Cuadro (n-t) => ((R ∘ x.1, G ∘ x.2) : Cuadro n)) := by
  intro x x' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (funext fun a => hRG.1 (congrFun h1 a)) (funext fun b => hRG.2.1 (congrFun h2 b))

/-- Las cuaternas ordinarias con los vértices del patrón disponibles son, por R y G, las de
`cuadros`. -/
theorem fb_biyeccion {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (hRG : numerados π t z R G) (T : Patron) :
    ((univ : Finset (Cuadro (n-t))).filter (fun x => ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n) ∧
        ∀ p ∈ T, cuatro (R (x.1 p.1)) (G (x.2 p.2)) ⊆ vivas π t z)).image
      (fun x => ((R ∘ x.1, G ∘ x.2) : Cuadro n)) = cuadros n (vivas π t z) T := by
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, cuadros]
  constructor
  · rintro ⟨x, ⟨hord, hT⟩, rfl⟩
    refine ⟨hord, fun a => ?_, fun b => ?_, fun p hp => hT p hp⟩
    · exact ((dosFamilias hRG _).mpr (.inl ⟨x.1 a, rfl⟩)).1
    · exact ((dosFamilias hRG _).mpr (.inr ⟨x.2 b, rfl⟩)).1
  · rintro ⟨hord, hr, hc, hT⟩
    have hR : ∀ a, ∃ i, R i = y.1 a := by
      intro a
      rcases (dosFamilias hRG (y.1 a).val).mp ⟨hr a, by omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact ⟨i, Fin.ext hi⟩
      · omega
    have hG : ∀ b, ∃ j, G j = y.2 b := by
      intro b
      rcases (dosFamilias hRG (n + (y.2 b).val)).mp ⟨hc b, by omega⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · have := (R i).isLt; omega
      · exact ⟨j, Fin.ext (by omega)⟩
    choose f hf using hR
    choose g hg using hG
    have hy : ((R ∘ f, G ∘ g) : Cuadro n) = y :=
      Prod.ext (funext fun a => hf a) (funext fun b => hg b)
    refine ⟨(f, g), ⟨?_, fun p hp => ?_⟩, hy⟩
    · rw [hy]; exact hord
    · have h := hT p hp
      rw [← hy] at h
      exact h

/-- La parte ordinaria del valor de un patrón es la suma sobre `cuadros` de los pesos de P y V. -/
theorem fb_parteOrd {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (hRG : numerados π t z R G) (q : ReinasTrayecto.Peso) (T : Patron) :
    ∑ x ∈ (univ : Finset (Cuadro (n-t))).filter
        (fun x => ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n)),
        ∏ p : Esquina, (if p ∈ T then axialReal (vivas π t z) q R G (x.1 p.1) (x.2 p.2)
          else nucleoRef n t R G (x.1 p.1) (x.2 p.2)) =
      ∑ y ∈ cuadros n (vivas π t z) T, ∏ p : Esquina, (if p ∈ T then q (visto y p) else
          nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) /
            ((n - t : ℕ) : ℝ)) := by
  rw [← fb_biyeccion hRG T, sum_image (fun x _ x' _ h => fb_inyCuadro hRG h)]
  rw [← sum_filter_of_ne (p := fun x : Cuadro (n-t) =>
    ∀ p ∈ T, cuatro (R (x.1 p.1)) (G (x.2 p.2)) ⊆ vivas π t z)]
  · rw [filter_filter]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    refine prod_congr rfl fun p _ => ?_
    split_ifs with hp
    · unfold axialReal
      rw [if_pos (hx.2.2 p hp)]
      rfl
    · rfl
  · intro x _ hW
    by_contra hav
    push_neg at hav
    obtain ⟨p, hpT, hp⟩ := hav
    apply hW
    apply prod_eq_zero (mem_univ p)
    rw [if_pos hpT]
    unfold axialReal
    rw [if_neg hp]

/-! ### Ensamblaje de G5 -/

/-- Masa de una casilla viva cercana a su semilla: positiva y ≤ e·Mh/s. -/
theorem fb_qCota {c A K : ℝ} (hk : fb_Cte c A K) (hP : LeyPerfilUno) (h3 : LeySemillaProducto)
    {n t : ℕ} {L : Finset ℕ} {q : ReinasTrayecto.Peso} {ε : ℝ} (hn : 0 < n) (htn : t < n)
    (hε1 : ε ≤ 1) (hq : CercaSemilla n L (fraccion n t) q ε) (i c' : Fin n)
    (hL : cuatro i c' ⊆ L) :
    0 < q (cuatro i c') ∧ q (cuatro i c') ≤ Real.exp 1 * fb_Mh c A / ((n - t : ℕ) : ℝ) := by
  obtain ⟨hx0, hx1⟩ := fb_x01 hn htn
  have hs : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
  obtain ⟨hq0, hql⟩ := hq i c' hL
  have hsem := fb_semillaK hk hP h3 (L := L) hn htn i c' hL
  obtain ⟨hk0, hk1⟩ := fb_kAcot hk hx0.le _ _ (fb_centro01 i.isLt) (fb_centro01 c'.isLt)
  have hsem0 : 0 < semillaPeso n L (fraccion n t) (cuatro i c') := by rw [hsem]; exact div_pos hk0 hs
  refine ⟨hq0, ?_⟩
  have h1 : q (cuatro i c') / semillaPeso n L (fraccion n t) (cuatro i c') ≤ Real.exp 1 := by
    rw [← Real.exp_log (div_pos hq0 hsem0)]
    exact Real.exp_le_exp.mpr (((le_abs_self _).trans hql).trans hε1)
  rw [div_le_iff₀ hsem0, hsem] at h1
  calc q (cuatro i c') ≤ Real.exp 1 * (fb_k (fraccion n t) (centroCasilla n i.val)
        (centroCasilla n c'.val) / ((n - t : ℕ) : ℝ)) := h1
    _ ≤ Real.exp 1 * (fb_Mh c A / ((n - t : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk1 hs.le) (Real.exp_pos 1).le
    _ = Real.exp 1 * fb_Mh c A / ((n - t : ℕ) : ℝ) := by ring

/-- Suma de tres errores frente a w·parcela + K(ε + a + b). -/
theorem fb_tres {D E F w par K1 K2 K3 ε a b : ℝ} (h1 : 0 ≤ K1) (h2 : 0 ≤ K2) (h3 : 0 ≤ K3)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : |D| ≤ K1 * b) (hE : |E| ≤ K2 * ε)
    (hF : |F| ≤ w * par + K3 * a) :
    |D + E + F| ≤ w * par + (K1 + K2 + K3) * (ε + a + b) := by
  have e : (K1 + K2 + K3) * (ε + a + b) = K1 * b + K2 * ε + K3 * a +
      (K1 * ε + K1 * a + K2 * a + K2 * b + K3 * ε + K3 * b) := by ring
  have h4 : 0 ≤ K1 * ε + K1 * a + K2 * a + K2 * b + K3 * ε + K3 * b := by positivity
  calc |D + E + F| ≤ |D| + |E| + |F| := (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ _ := by rw [e]; linarith

/-- G5. Valor de cada patrón frente al centro común, con R3, R5, R6, R7′ y G4. -/
theorem leyValorPatronCond (h3 : LeySemillaProducto) (h5 : LeyReferenciaIntegral)
    (h6 : LeyRiemannDiscrepancia) (h7' : LeyCajaIntegral) (g4 : LeyDegenerados) :
    LeyValorPatron := by
  intro hP b hb hb1
  obtain ⟨c, A, K, hk⟩ := fb_cte hP
  have hMh := fb_MhUno hk
  have hLh := fb_LhPos hk
  have hM0 : 0 ≤ fb_Mh c A := zero_le_one.trans hMh
  have hτ0 : 0 ≤ Real.exp 1 * fb_Mh c A := mul_nonneg (Real.exp_pos 1).le hM0
  have hb4 : 0 < b^4 := pow_pos hb 4
  have hw : 0 ≤ fb_Mh c A ^ 4 / b^4 := div_nonneg (pow_nonneg hM0 4) hb4.le
  have hK1 : 0 ≤ 8 * (Real.exp 1 * fb_Mh c A)^4 / b := div_nonneg (by positivity) hb.le
  have hK2 : 0 ≤ 4 * Real.exp 4 * fb_Mh c A ^ 4 / b^4 := div_nonneg (by positivity) hb4.le
  have hLφ : 0 ≤ 4 * fb_Mh c A ^ 4 * fb_Lh c A K * 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM0 4)) hLh) (by norm_num)
  have hK3 : 0 ≤ 2 * (4 * fb_Mh c A ^ 4 * fb_Lh c A K * 4) / b^4 :=
    div_nonneg (mul_nonneg (by norm_num) hLφ) hb4.le
  refine ⟨fb_Mh c A ^ 4 / b^4, 8 * (Real.exp 1 * fb_Mh c A)^4 / b +
    4 * Real.exp 4 * fb_Mh c A ^ 4 / b^4 + 2 * (4 * fb_Mh c A ^ 4 * fb_Lh c A K * 4) / b^4, hw,
    by linarith, ?_⟩
  intro m n t π z R G q ε hn ht hz hRG hε0 hε1 hq T
  obtain ⟨htn, hbn⟩ := fb_tam hn hb hb1 ht
  obtain ⟨hx0, hx1⟩ := fb_x01 hn htn
  have hs0 : 0 < n - t := by omega
  have hs : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast hs0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm := fm_unoPos m
  have hr4 : (n:ℝ)^4 / ((n - t : ℕ) : ℝ)^4 ≤ 1 / b^4 := by
    rw [div_le_div_iff₀ (pow_pos hs 4) hb4, one_mul]
    calc (n:ℝ)^4 * b^4 = (b * n)^4 := by ring
      _ ≤ ((n - t : ℕ) : ℝ)^4 := pow_le_pow_left₀ (by positivity) hbn 4
  have hr4' : 0 ≤ (n:ℝ)^4 / ((n - t : ℕ) : ℝ)^4 := by positivity
  -- Partición de las cuaternas en ordinarias y no ordinarias.
  have hsplit := (sum_filter_add_sum_filter_not (univ : Finset (Cuadro (n-t)))
    (fun x => ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n))
    (fun x => ∏ p : Esquina, (if p ∈ T then axialReal (vivas π t z) q R G (x.1 p.1) (x.2 p.2)
      else nucleoRef n t R G (x.1 p.1) (x.2 p.2)))).symm
  have hval : valorPatron (axialReal (vivas π t z) q R G) (nucleoRef n t R G) T =
      ∑ x : Cuadro (n-t), ∏ p : Esquina, (if p ∈ T then
        axialReal (vivas π t z) q R G (x.1 p.1) (x.2 p.2)
        else nucleoRef n t R G (x.1 p.1) (x.2 p.2)) := rfl
  rw [hval, hsplit, fb_parteOrd hRG q T]
  -- Degeneradas (G4).
  have hW : ∀ p i j, |(fun p i j => if p ∈ T then axialReal (vivas π t z) q R G i j
      else nucleoRef n t R G i j) p i j| ≤ Real.exp 1 * fb_Mh c A / ((n - t : ℕ) : ℝ) := by
    intro p i j
    show |if p ∈ T then axialReal (vivas π t z) q R G i j else nucleoRef n t R G i j| ≤ _
    split_ifs with hp
    · unfold axialReal
      split_ifs with hL
      · obtain ⟨hq0, hq1⟩ := fb_qCota hk hP h3 hn htn hε1 hq (R i) (G j) hL
        rw [abs_of_pos hq0]
        exact hq1
      · rw [abs_zero]; positivity
    · unfold nucleoRef
      have hν := ((fb_nuReg hk) (_, _) ⟨fb_centro01 (R i).isLt, fb_centro01 (G j).isLt⟩
        (_, _) ⟨fb_centro01 (R i).isLt, fb_centro01 (G j).isLt⟩).1
      rw [abs_div, abs_of_pos hs]
      refine div_le_div_of_nonneg_right ?_ hs.le
      have hA5 : A^5 ≤ fb_Mh c A := by
        unfold fb_Mh
        have hc1 : 1 ≤ 1 / c^2 := by
          rw [le_div_iff₀ (pow_pos hk.c0 2), one_mul]; nlinarith [hk.c1, hk.c0]
        exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hk.A1) 5) hc1
      have he : fb_Mh c A ≤ Real.exp 1 * fb_Mh c A :=
        le_mul_of_one_le_left hM0 (Real.one_le_exp zero_le_one)
      exact hν.trans (hA5.trans he)
  have hD := g4 R G (fun p i j => if p ∈ T then axialReal (vivas π t z) q R G i j
      else nucleoRef n t R G i j) (Real.exp 1 * fb_Mh c A) hs0 hτ0 hRG.1 hRG.2.1 hW
  beta_reduce at hD
  have hD' : |∑ x ∈ (univ : Finset (Cuadro (n-t))).filter
      (fun x => ¬ ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n)),
      ∏ p : Esquina, (if p ∈ T then axialReal (vivas π t z) q R G (x.1 p.1) (x.2 p.2)
        else nucleoRef n t R G (x.1 p.1) (x.2 p.2))| ≤
      8 * (Real.exp 1 * fb_Mh c A)^4 / b * (1 / (n:ℝ)) := by
    refine hD.trans ?_
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hs (mul_pos hb hn')]
    exact mul_le_mul_of_nonneg_left hbn (by positivity)
  -- Desvío de las masas (B).
  have hB : |∑ y ∈ cuadros n (vivas π t z) T, ∏ p : Esquina, (if p ∈ T then q (visto y p) else
        nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) /
          ((n - t : ℕ) : ℝ)) -
      (∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)) /
        ((n - t : ℕ) : ℝ)^4| ≤ 4 * Real.exp 4 * fb_Mh c A ^ 4 / b^4 * ε := by
    rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hcard : ((cuadros n (vivas π t z) T).card : ℝ) ≤ (n:ℝ)^4 := by
      have h1 := card_le_univ (cuadros n (vivas π t z) T)
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
      have h2 : ((cuadros n (vivas π t z) T).card : ℝ) ≤ ((n^2 * n^2 : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [show ((n^2 * n^2 : ℕ) : ℝ) = (n:ℝ)^4 by push_cast; ring] at h2
      exact h2
    have hX : 0 ≤ fb_Mh c A ^ 4 / ((n - t : ℕ) : ℝ)^4 * (4 * ε * Real.exp 4) := by positivity
    calc ∑ y ∈ cuadros n (vivas π t z) T, |∏ p : Esquina, (if p ∈ T then q (visto y p) else
          nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) /
            ((n - t : ℕ) : ℝ)) - fb_Phi (fraccion n t) T (fb_cen y) / ((n - t : ℕ) : ℝ)^4|
        ≤ ∑ _y ∈ cuadros n (vivas π t z) T,
            fb_Mh c A ^ 4 / ((n - t : ℕ) : ℝ)^4 * (4 * ε * Real.exp 4) := by
          refine sum_le_sum fun y hy => ?_
          have hy' := (mem_filter.mp hy).2.2.2.2
          exact fb_pesoCerca hk hP h3 hn htn hε0 hε1 hq T y hy'
      _ = (cuadros n (vivas π t z) T).card *
            (fb_Mh c A ^ 4 / ((n - t : ℕ) : ℝ)^4 * (4 * ε * Real.exp 4)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (n:ℝ)^4 * (fb_Mh c A ^ 4 / ((n - t : ℕ) : ℝ)^4 * (4 * ε * Real.exp 4)) :=
          mul_le_mul_of_nonneg_right hcard hX
      _ = (n:ℝ)^4 / ((n - t : ℕ) : ℝ)^4 * (fb_Mh c A ^ 4 * (4 * ε * Real.exp 4)) := by ring
      _ ≤ 1 / b^4 * (fb_Mh c A ^ 4 * (4 * ε * Real.exp 4)) :=
          mul_le_mul_of_nonneg_right hr4 (by positivity)
      _ = 4 * Real.exp 4 * fb_Mh c A ^ 4 / b^4 * ε := by ring
  -- Cuadratura (C).
  have hC := fb_riemannCuadros h5 h6 h7' hk (m := m) (π := π) (z := z) T hn htn
  have hsx : ((n - t : ℕ) : ℝ)^4 = (n:ℝ)^4 * (fraccion n t)^4 := by
    rw [← fb_nx hn]; ring
  have hC' : |(∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)) /
        ((n - t : ℕ) : ℝ)^4 - centroPatrones| ≤
      fb_Mh c A ^ 4 / b^4 * parcela (Dfis m n) π t z T +
        2 * (4 * fb_Mh c A ^ 4 * fb_Lh c A K * 4) / b^4 * (1 / ((m:ℝ) + 1)) := by
    have e : (∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)) /
        ((n - t : ℕ) : ℝ)^4 - centroPatrones =
        ((∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)) -
          (n:ℝ)^4 * ((fraccion n t)^4 * centroPatrones)) / ((n - t : ℕ) : ℝ)^4 := by
      rw [sub_div, hsx]
      have : (n:ℝ)^4 * (fraccion n t)^4 ≠ 0 := by positivity
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (pow_pos hs 4), div_le_iff₀ (pow_pos hs 4)]
    have hpar : 0 ≤ parcela (Dfis m n) π t z T := by
      unfold parcela errorPart; exact sum_nonneg fun _ _ => abs_nonneg _
    have hY : 0 ≤ fb_Mh c A ^ 4 * parcela (Dfis m n) π t z T +
        2 * (4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1))) := by
      have : 0 ≤ 4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)) := by
        rw [show 4 * fb_Mh c A ^ 4 * fb_Lh c A K * (4 / ((m:ℝ) + 1)) =
          (4 * fb_Mh c A ^ 4 * fb_Lh c A K * 4) * (1 / ((m:ℝ) + 1)) by ring]
        exact mul_nonneg hLφ hm.le
      positivity
    refine hC.trans ?_
    have h4 := mul_le_mul_of_nonneg_right hr4 hY
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hs 4)] at h4
    refine h4.trans (le_of_eq ?_)
    ring
  -- Suma de los tres errores.
  have e3 : ∑ y ∈ cuadros n (vivas π t z) T, ∏ p : Esquina, (if p ∈ T then q (visto y p) else
        nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) /
          ((n - t : ℕ) : ℝ)) +
      ∑ x ∈ (univ : Finset (Cuadro (n-t))).filter
        (fun x => ¬ ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n)),
        ∏ p : Esquina, (if p ∈ T then axialReal (vivas π t z) q R G (x.1 p.1) (x.2 p.2)
          else nucleoRef n t R G (x.1 p.1) (x.2 p.2)) - centroPatrones =
      ∑ x ∈ (univ : Finset (Cuadro (n-t))).filter
        (fun x => ¬ ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n)),
        ∏ p : Esquina, (if p ∈ T then axialReal (vivas π t z) q R G (x.1 p.1) (x.2 p.2)
          else nucleoRef n t R G (x.1 p.1) (x.2 p.2)) +
      (∑ y ∈ cuadros n (vivas π t z) T, ∏ p : Esquina, (if p ∈ T then q (visto y p) else
        nuUno (centroCasilla n (y.1 p.1).val) (centroCasilla n (y.2 p.2).val) /
          ((n - t : ℕ) : ℝ)) -
      (∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)) /
        ((n - t : ℕ) : ℝ)^4) +
      ((∑ y ∈ cuadros n (vivas π t z) T, fb_Phi (fraccion n t) T (fb_cen y)) /
        ((n - t : ℕ) : ℝ)^4 - centroPatrones) := by ring
  rw [e3]
  exact fb_tres hK1 hK2 hK3 hε0 hm.le (by positivity) hD' hB hC'

/-! ## Parte 6. G6: brecha rectangular -/

theorem fb_margComun {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    0 ≤ marginal D π t z ∧ marginal D π t z ≤ comun D π t z ∧ comun D π t z ≤ totalTC D π t z := by
  have hp : 0 ≤ pico (lineas n) (congelada D π t z) := le_max' _ 0 (mem_insert_self _ _)
  have hm : 0 ≤ marginal D π t z := by
    unfold marginal errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ ∑ T, parcela D π t z T := by
    refine sum_nonneg fun _ _ => ?_
    unfold parcela errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hm, ?_, ?_⟩
  · unfold comun; linarith
  · unfold totalTC; linarith

/-- Una cota X ≤ m + 1 para m ≥ ⌈X⌉₊. -/
theorem fb_techo {X : ℝ} {m : ℕ} (hm : ⌈X⌉₊ ≤ m) : X ≤ (m:ℝ) + 1 := by
  have h1 := Nat.le_ceil X
  have h2 : (⌈X⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- Paso de una cota k·C/θ ≤ M a C·(1/M) ≤ θ/k. -/
theorem fb_inv {C θ M k : ℝ} (hθ : 0 < θ) (hM : 0 < M) (hk : 0 < k) (h : k * C / θ ≤ M) :
    C * (1 / M) ≤ θ / k := by
  rw [mul_one_div, div_le_div_iff₀ hM hk]
  rw [div_le_iff₀ hθ] at h
  linarith

/-- G6 desde G2 y G5, con G1 (Doeblin) y G3 (dieciséis patrones). γ₀ = a/2 con
a = mín(b₀c⁴, 1). -/
theorem fb_brechaDesde (hS : LeySumasNucleo) (hV : LeyValorPatron) (g1 : LeyDoeblin)
    (g3 : LeyDieciseis) : LeyBrechaRectangular := by
  intro hP
  obtain ⟨c, A, K, hk⟩ := fb_cte hP
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min (perfilFisico.b₀ * c^4) 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min (mul_pos hk.b0 (pow_pos hk.c0 4)) one_pos
  have ha1 : a ≤ 1 := by rw [ha]; exact min_le_right _ _
  have haν : ∀ r s, a ≤ nuUno r s := fun r s => by
    rw [ha]; exact (min_le_left _ _).trans (fb_nuBaja hk r s)
  refine ⟨a / 2, by positivity, by linarith, ?_⟩
  intro b hb hb1
  obtain ⟨K₁, K₂, hK₁, hK₂, hsum⟩ := hS hP b hb hb1
  obtain ⟨w, Kv, hw, hKv, hval⟩ := hV hP b hb hb1
  have hθ : 0 < (a/4)^4 := by positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (a/4)^4 := ⟨_, rfl⟩
  rw [← hθdef] at hθ
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = min (θ / (4 * (w + 1))) (a / (16 * (K₁ + 1))) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min 1 (θ / (64 * (Kv + 1))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ₀ := by rw [hρ₀]; exact lt_min (by positivity) (by positivity)
  have hε0 : 0 < ε₀ := by rw [hε₀]; exact lt_min one_pos (by positivity)
  have hρ1 : ρ₀ ≤ θ / (4 * (w + 1)) := by rw [hρ₀]; exact min_le_left _ _
  have hρ2 : ρ₀ ≤ a / (16 * (K₁ + 1)) := by rw [hρ₀]; exact min_le_right _ _
  have hε1 : ε₀ ≤ 1 := by rw [hε₀]; exact min_le_left _ _
  have hε2 : ε₀ ≤ θ / (64 * (Kv + 1)) := by rw [hε₀]; exact min_le_right _ _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 128 * Kv / θ + 16 * K₂ / a := ⟨_, rfl⟩
  have hX1 : 8 * (16 * Kv) / θ ≤ X := by
    rw [hX, show 8 * (16 * Kv) = 128 * Kv by ring]; exact le_add_of_nonneg_right (by positivity)
  have hX2 : 16 * K₂ / a ≤ X := by rw [hX]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨ρ₀, ε₀, hρ0, hε0, ⌈X⌉₊, fun m hm => ⟨⌈X⌉₊ + 1,
    fun n hn hn0 π t ht z hz hD q hq R G hRG => ?_⟩⟩
  obtain ⟨htn, hbn⟩ := fb_tam hn0 hb hb1 ht
  have hs0 : 0 < n - t := by omega
  have hs : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast hs0
  have hm1 : X ≤ (m:ℝ) + 1 := fb_techo hm
  have hn1 : X ≤ (n:ℝ) := by
    have := fb_techo (X := X) (m := n - 1) (by omega)
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have hmpos : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨hM0, hMc, hcT⟩ := fb_margComun (Dfis m n) π t z
  -- Cotas de los pasos.
  have c1 : 16 * Kv * (1 / ((m:ℝ) + 1)) ≤ θ / 8 := fb_inv hθ hmpos (by norm_num) (hX1.trans hm1)
  have c2 : 16 * Kv * (1 / (n:ℝ)) ≤ θ / 8 := fb_inv hθ hnpos (by norm_num) (hX1.trans hn1)
  have c3 : K₂ * (1 / ((m:ℝ) + 1)) ≤ a / 16 := fb_inv ha0 hmpos (by norm_num) (hX2.trans hm1)
  have c4 : K₂ * (1 / (n:ℝ)) ≤ a / 16 := fb_inv ha0 hnpos (by norm_num) (hX2.trans hn1)
  have c5 : K₁ * marginal (Dfis m n) π t z ≤ a / 8 := by
    have h1 : marginal (Dfis m n) π t z ≤ 2 * (a / (16 * (K₁ + 1))) := by
      have := (hMc.trans hcT).trans hD.le
      linarith
    calc K₁ * marginal (Dfis m n) π t z ≤ K₁ * (2 * (a / (16 * (K₁ + 1)))) :=
          mul_le_mul_of_nonneg_left h1 hK₁
      _ = a / 8 * (K₁ / (K₁ + 1)) := by field_simp; ring
      _ ≤ a / 8 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = a / 8 := mul_one _
  have c6 : w * comun (Dfis m n) π t z ≤ θ / 2 := by
    have h1 : comun (Dfis m n) π t z ≤ 2 * (θ / (4 * (w + 1))) := by
      have := hcT.trans hD.le
      linarith
    calc w * comun (Dfis m n) π t z ≤ w * (2 * (θ / (4 * (w + 1)))) :=
          mul_le_mul_of_nonneg_left h1 hw
      _ = θ / 2 * (w / (w + 1)) := by field_simp; ring
      _ ≤ θ / 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = θ / 2 := mul_one _
  have c7 : 16 * Kv * ε₀ ≤ θ / 4 := by
    calc 16 * Kv * ε₀ ≤ 16 * Kv * (θ / (64 * (Kv + 1))) :=
          mul_le_mul_of_nonneg_left hε2 (by positivity)
      _ = θ / 4 * (Kv / (Kv + 1)) := by field_simp; ring
      _ ≤ θ / 4 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = θ / 4 := mul_one _
  -- Doeblin para el núcleo de comparación.
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ,
      ε₁ = K₁ * marginal (Dfis m n) π t z + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) := ⟨_, rfl⟩
  have hε₁0 : 0 ≤ ε₁ := by rw [hε₁]; positivity
  have hε₁a : ε₁ ≤ a / 4 := by rw [hε₁, mul_add]; linarith

  obtain ⟨hfil, hcol⟩ := hsum m n t π z R G hn0 ht hz hRG
  rw [← hε₁] at hfil hcol
  have hseg := g1 (m := n - t) (V := nucleoRef n t R G) (a := a) (ε := ε₁) hs0 ha0.le
    (fun i j => div_le_div_of_nonneg_right (haν _ _) hs.le)
    (fun i => by linarith [(abs_le.mp (hfil i)).2]) (fun j => by linarith [(abs_le.mp (hcol j)).2])
    (by linarith)
  -- Testigos de `PorPatrones`.
  refine ⟨nucleoRef n t R G, fun i j => axialReal (vivas π t z) q R G i j - nucleoRef n t R G i j,
    valorPatron (axialReal (vivas π t z) q R G) (nucleoRef n t R G), centroPatrones, w,
    Kv * (ε₀ + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ)), 0, a / 2 - ε₁, a - ε₁, ?_, hseg, by ring,
    by linarith, by linarith, ?_, ?_, hw, ?_⟩
  · funext i j; ring
  · rw [g3, sub_self, abs_zero]
  · intro T
    exact hval m n t π z R G q ε₀ hn0 ht hz hRG hε0.le hε1 hq T
  · have h1 : θ ≤ (a / 2 - ε₁)^4 := by
      rw [hθdef]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h2 : 16 * (Kv * (ε₀ + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ))) =
        16 * Kv * ε₀ + 16 * Kv * (1 / ((m:ℝ) + 1)) + 16 * Kv * (1 / (n:ℝ)) := by ring
    rw [h2]
    linarith

/-- G6. Brecha rectangular: `PorPatrones` con γ₀ fijado por el perfil, con las leyes R3, R5,
R6, R7, R7′ (T4), G1, G3 y G4 (T2). -/
theorem brechaRectangularCond (h3 : LeySemillaProducto) (h5 : LeyReferenciaIntegral)
    (h6 : LeyRiemannDiscrepancia) (h7 : LeyTramoIntegral) (h7' : LeyCajaIntegral)
    (g1 : LeyDoeblin) (g3 : LeyDieciseis) (g4 : LeyDegenerados) : LeyBrechaRectangular :=
  fb_brechaDesde (sumasNucleoCond h6 h7) (leyValorPatronCond h3 h5 h6 h7' g4) g1 g3


/-! ## Parte 7. G10: brecha completa de la máscara -/

/-- Suma de una fila de la matriz axial nombrada: el margen de su línea (cuenta de
`margenesAxiales`, sin el equilibrio). -/
theorem fb_filaAxial {m r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
    {F G : Fin m → Fin r} {O : Finset (Fin r)} {π : Fin s → Option (Fin m × Fin m)}
    (hi : Function.Injective F) (hd : ∀ i j, F i ≠ G j) (hf : ∀ i, F i ∈ Oᶜ)
    (h0 : ∀ t, π t = none → a t ∩ Oᶜ = ∅)
    (h1 : ∀ t i j, π t = some (i,j) → a t ∩ Oᶜ = {F i,G j}) (i : Fin m) :
    (∑ j, axialDe q π i j) = ReinasMascara.margen a univ q (F i) := by
  rw [ReinasMascara.margen, sum_filter]
  unfold axialDe
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [show F i ∈ a t ↔ F i ∈ a t ∩ Oᶜ by simp [hf i]]
  cases hπ : π t with
  | none => simp [h0 t hπ]
  | some p =>
    rcases p with ⟨u,w⟩
    rw [h1 t u w hπ]
    simp [hd,hi.eq_iff,ite_and,show i = u ↔ u = i from eq_comm]

/-- Lo mismo en las columnas. -/
theorem fb_colAxial {m r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
    {F G : Fin m → Fin r} {O : Finset (Fin r)} {π : Fin s → Option (Fin m × Fin m)}
    (hj : Function.Injective G) (hd : ∀ i j, F i ≠ G j) (hg : ∀ j, G j ∈ Oᶜ)
    (h0 : ∀ t, π t = none → a t ∩ Oᶜ = ∅)
    (h1 : ∀ t i j, π t = some (i,j) → a t ∩ Oᶜ = {F i,G j}) (j : Fin m) :
    (∑ i, axialDe q π i j) = ReinasMascara.margen a univ q (G j) := by
  rw [ReinasMascara.margen, sum_filter]
  unfold axialDe
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [show G j ∈ a t ↔ G j ∈ a t ∩ Oᶜ by simp [hg j]]
  cases hπ : π t with
  | none => simp [h0 t hπ]
  | some p =>
    rcases p with ⟨u,w⟩
    rw [h1 t u w hπ]
    have hn := (hd u j).symm
    simp [hn,hj.eq_iff,show ∀ i, (u = i ∧ w = j) ↔ (w = j ∧ u = i) from fun i => and_comm,ite_and,
      show j = w ↔ w = j from eq_comm]

/-- G10. Brecha completa con márgenes a ε de uno: `gapCompleto` aproximado (G9) con las vacantes
(`gapVacantes`) y la brecha axial aproximada (G8), en la traducción de `padreReal` y `puente`. -/
theorem brechaMascaraCond (g8 : LeyGapAxialAprox) (g9 : LeyGapCompletoAprox) :
    LeyBrechaMascara := by
  intro n t π z p c γ ε ht hz hc hγ hγ1 hε hεγ hp hm hv hsig
  have hγ' : 0 < γ - 4*ε := by linarith
  refine g9 (O := oblicuas n (vivas π t z)) hc hγ' hε hp (fun i => ?_) (fun j => ?_) ?_ ?_
  · rcases (soporte n (vivas π t z) i).2.1 with h1 | h4 <;> omega
  · linarith [(abs_le.mp (hm j)).2]
  · apply gapVacantes hp
    intro j hj
    have hge := oblicua.mp hj
    have hj' := enum_mem (vivas π t z) j
    have hlt : enumera (vivas π t z) j < 6*n := mem_range.mp (caben π t z hj')
    obtain ⟨i,hi⟩ := enum_ex (show {enumera (vivas π t z) j} ∈ atomos n (vivas π t z) from
      memAtomo.mpr ⟨singleton_subset_iff.mpr hj',.inr ⟨_,hge,hlt,rfl⟩⟩)
    refine ⟨i,?_,?_⟩
    · apply igualPorImagen (enum_iny (vivas π t z))
      rw [original,hi,image_singleton]
    · have h := hv _ hj' hge
      rw [← hi, fp_pesoEnumera] at h
      exact h
  · intro v hv
    obtain ⟨R,G,hRG⟩ := dosEjes ht.le hz
    obtain ⟨F,H,hF,hH⟩ := formaEjes hRG
    obtain ⟨ρ,hρ,h0⟩ := nombra hRG
    change ∀ i, enumera (vivas π t z) (F i) = _ at hF
    change ∀ i, enumera (vivas π t z) (H i) = _ at hH
    have hFi : Function.Injective F := by
      intro i j e
      apply hRG.1
      apply Fin.ext
      rw [←hF,←hF,e]
    have hHi : Function.Injective H := by
      intro i j e
      apply hRG.2.1
      apply Fin.ext
      have hh := congrArg (enumera (vivas π t z)) e
      rw [hH,hH] at hh
      exact Nat.add_left_cancel hh
    have hfg : Disjoint (univ.image F) (univ.image H) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,he⟩ := mem_image.mp hy
      have hh := congrArg (enumera (vivas π t z)) he
      rw [hH,hF] at hh
      omega
    have hs : (oblicuas n (vivas π t z))ᶜ = univ.image F ∪ univ.image H := by
      ext j
      rw [soloEje,mem_union,mem_image,mem_image]
      have hj := dosFamilias hRG (enumera (vivas π t z) j)
      rw [and_iff_right (enum_mem (vivas π t z) j)] at hj
      rw [hj]
      exact or_congr
        ⟨fun ⟨i,e⟩ => ⟨i,mem_univ _,enum_iny (vivas π t z) ((hF i).trans e)⟩,
         fun ⟨i,_,e⟩ => ⟨i,by rw [←hF,e]⟩⟩
        ⟨fun ⟨i,e⟩ => ⟨i,mem_univ _,enum_iny (vivas π t z) ((hH i).trans e)⟩,
         fun ⟨i,_,e⟩ => ⟨i,by rw [←hH,e]⟩⟩
    have hpF : ∀ i, polar n (vivas π t z) (F i) = 1 := by
      intro i; rw [polar,hF,if_pos (R i).isLt]
    have hpH : ∀ i, polar n (vivas π t z) (H i) = -1 := by
      intro i; rw [polar,hH,if_neg (by omega),if_pos (by omega)]
    have hpO : ∀ j ∈ oblicuas n (vivas π t z), polar n (vivas π t z) j = 0 := by
      intro i hi
      have hi' := oblicua.mp hi
      rw [polar,if_neg (by omega),if_neg (by omega)]
    change ∀ u i j, ρ u = some (i,j) ↔ enumera (atomos n (vivas π t z)) u = _ at hρ
    change ∀ u, ρ u = none → ∃ k, 2*n ≤ k ∧ enumera (atomos n (vivas π t z)) u = {k} at h0
    have hρ0 : ∀ u, ρ u = none → inc n (vivas π t z) u ∩ (oblicuas n (vivas π t z))ᶜ = ∅ := by
      intro u he
      obtain ⟨k,hk,ek⟩ := h0 u he
      ext i
      rw [mem_inter,reduce_mem,soloEje,ek,mem_singleton]
      exact ⟨fun hbad => by have hm := hbad.1; have hn := hbad.2; omega,
        fun hbad => by simp at hbad⟩
    have hρ1 : ∀ u i j, ρ u = some (i,j) →
        inc n (vivas π t z) u ∩ (oblicuas n (vivas π t z))ᶜ = {F i,H j} := by
      intro u i j he
      have he' := (hρ u i j).mp he
      ext k
      rw [mem_inter,reduce_mem,soloEje,he',mem_insert,mem_singleton]
      have hf : k = F i ↔ enumera (vivas π t z) k = (R i).val := by
        rw [←hF,(enum_iny (vivas π t z)).eq_iff]
      have hg : k = H j ↔ enumera (vivas π t z) k = n+(G j).val := by
        rw [←hH,(enum_iny (vivas π t z)).eq_iff]
      rw [hf,hg]
      simp only [cuatro,mem_insert,mem_singleton]
      omega
    have hp' : etiquetaReal n (vivas π t z) (pesoAtomos n (vivas π t z) p) = p := by
      funext u
      simp only [etiquetaReal, Function.comp_apply, fp_pesoEnumera]
    have hax : axialDe p ρ = axialReal (vivas π t z) (pesoAtomos n (vivas π t z) p) R G := by
      rw [← axial hρ, hp']
    have hf' (i) : F i ∈ (oblicuas n (vivas π t z))ᶜ := by
      rw [hs]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have hg' (i) : H i ∈ (oblicuas n (vivas π t z))ᶜ := by
      rw [hs]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have hd (i j) : F i ≠ H j := fun e =>
      disjoint_left.mp hfg (mem_image_of_mem F (mem_univ i)) (e.symm ▸ mem_image_of_mem H (mem_univ j))
    have hv' := hv.2
    rw [agrupaEjes hFi hHi hfg hs (fun j => polar n (vivas π t z) j * v j)
      (fun j hjo => by simp [hpO j hjo])] at hv'
    simp only [hpF,hpH,one_mul,neg_mul,sum_neg_distrib] at hv'
    have hxy : (∑ i, v (F i)) = ∑ j, v (H j) := by linarith
    have hs0 : 0 < n - t := by omega
    have hP0 : ∀ i j, 0 ≤ axialDe p ρ i j :=
      fun i j => sum_nonneg (fun u _ => ite_nonneg (hp u) le_rfl)
    have hrow : ∀ i, |∑ j, axialDe p ρ i j - 1| ≤ ε := fun i => by
      rw [fb_filaAxial hFi hd hf' hρ0 hρ1 i]; exact hm _
    have hcol : ∀ j, |∑ i, axialDe p ρ i j - 1| ≤ ε := fun j => by
      rw [fb_colAxial hHi hd hg' hρ0 hρ1 j]; exact hm _
    have hseg : segunda (axialDe p ρ) γ := by rw [hax]; exact hsig R G hRG
    have hs2 := g8 hs0 hγ hγ1 hε hP0 hrow hcol hseg (fun i => v (F i)) (fun j => v (H j)) hxy
    rw [energiaAxial (a := inc n (vivas π t z)) (q := p) (π := ρ) hd (fun u => by
      cases he : ρ u with
      | none => exact hρ0 u he
      | some x => rcases x with ⟨i, j⟩; exact hρ1 u i j he) v] at hs2
    rw [agrupaEjes hFi hHi hfg hs (fun j => (parte (oblicuas n (vivas π t z))ᶜ v j)^2)
      (fun j hjo => by simp [parte,hjo])]
    simpa only [parte,if_pos (hf' _),if_pos (hg' _)] using hs2

end
end ReinasFila.Fisico
