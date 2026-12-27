import ReinasContinuacion.B3Meta
import ReinasTrayecto.Soporte
import ReinasContinuacion.FisicoMalla
import ReinasContinuacion.FisicoLineas

/-!
# Residuo de las semillas (R8, R9 y R10)

Pruebas de `LeyResiduoEjes` (R8), `LeyResiduoOblicuas` (R9) y `LeyResiduoReferencia` (R10), enunciadas en
`B3Meta`, condicionadas a tres leyes de la referencia: R3 (`LeySemillaProducto`), R6
(`LeyRiemannDiscrepancia`) y R7 (`LeyTramoIntegral`). El perfil de masa uno (P1) es el antecedente de
cada ley; de él salen aquí las cotas, la regularidad y las ecuaciones `filas`, `columnas`, `vacResta` y
`vacSuma`.

* Línea genérica (`fs_linea`). Casillas con posición en [0,1) y semilla F(posición)/n frente a ∫ F g:
  la discrepancia de recuentos (R6) y la oscilación de F por intervalos (R7) dan el error
  B·`errorPart` + 2L/(m+1), con L la constante de Lipschitz de F en [0,1].
* Filas y columnas (`fs_fila`, `fs_columna`). F·g es la densidad ν₁ a lo largo de la línea, de integral
  uno.
* Oblicuas (`fs_oblicua`). La vacante u/U(x) más sus casillas; con la indicatriz del dominio de filas,
  ∫ F g = x·J y u·J = 1 − u, de modo que u/U · (1 + xJ) = 1.
* R10 junta R8 y R9 con `activaTC` ≤ `totalTC` (`fdl_activaTotal`).

Constantes: K₁ = b₀A²/b y K₂ = 2L, con A la cota de r_R y r_C en [−1, 2], K la constante de Lipschitz
común del perfil y L la de la semilla continua (`fs_Leje`, `fs_Lobl`). No dependen de m, n ni de la
máscara. El término 1/n de las leyes no se usa.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## Perfil, corte y cotas genéricas -/

/-- Con P1, el perfil elegido cumple las ecuaciones del perfil de masa uno. -/
theorem fs_perfil (hP : LeyPerfilUno) : EsPerfilUno perfilFisico := by
  have hP' : ∃ f, EsPerfilUno f := hP
  have e : perfilFisico = hP'.choose := by unfold perfilFisico; rw [dif_pos hP']
  rw [e]
  exact hP'.choose_spec

/-- Con P1 el recorte no actúa: las vacancias de referencia son las del perfil. -/
theorem fs_recorte (hP : LeyPerfilUno) (y : ℝ) :
    vacDif y = perfilFisico.resta y ∧ vacSum y = perfilFisico.suma y := by
  have hf := fs_perfil hP
  obtain ⟨-, c, hc, hc'⟩ := hf.positivo
  have h1 := hc' y
  have h2 := hf.vacUno y
  unfold vacDif vacSum recorteUnidad
  constructor
  · rw [min_eq_right h2.1, max_eq_right (by linarith [h1.2.2.1])]
  · rw [min_eq_right h2.2, max_eq_right (by linarith [h1.2.2.2])]

/-- Constantes del perfil: cota A de los factores axiales en [−1, 2] y constante de Lipschitz común K
de los factores axiales y de las vacancias de referencia. -/
theorem fs_datos (hP : LeyPerfilUno) : ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ 0 < perfilFisico.b₀ ∧
    (∀ y ∈ Set.Icc (-1:ℝ) 2, |perfilFisico.fila y| ≤ A ∧ |perfilFisico.columna y| ≤ A) ∧
    ∀ y y' : ℝ, |perfilFisico.fila y - perfilFisico.fila y'| ≤ K * |y - y'| ∧
      |perfilFisico.columna y - perfilFisico.columna y'| ≤ K * |y - y'| ∧
      |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'| := by
  have hf := fs_perfil hP
  obtain ⟨K, hR, hC, hD, hS⟩ := hf.lipschitz
  have hl : ∀ {f : ℝ → ℝ}, LipschitzWith K f → ∀ y y' : ℝ, |f y - f y'| ≤ (K:ℝ) * |y - y'| := by
    intro f hf y y'
    have := hf.dist_le_mul y y'
    simpa [Real.dist_eq] using this
  refine ⟨|perfilFisico.fila 0| + |perfilFisico.columna 0| + 2 * K,
    K, by positivity, K.2, hf.positivo.1, fun y hy => ?_, fun y y' => ⟨hl hR y y', hl hC y y', ?_, ?_⟩⟩
  · have hy2 : |y - 0| ≤ 2 := by
      rw [sub_zero, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hK : (0:ℝ) ≤ K := K.2
    have h1 := hl hR y 0
    have h2 := hl hC y 0
    have h3 : (K:ℝ) * |y - 0| ≤ K * 2 := mul_le_mul_of_nonneg_left hy2 hK
    have h4 := abs_sub_abs_le_abs_sub (perfilFisico.fila y) (perfilFisico.fila 0)
    have h5 := abs_sub_abs_le_abs_sub (perfilFisico.columna y) (perfilFisico.columna 0)
    constructor <;> linarith [abs_nonneg (perfilFisico.fila 0), abs_nonneg (perfilFisico.columna 0)]
  · unfold vacDif
    exact (fdl_recorteLip _ _).trans (hl hD y y')
  · unfold vacSum
    exact (fdl_recorteLip _ _).trans (hl hS y y')

/-- Antes del corte la fracción libre está en [b, 1] y quedan filas libres. -/
theorem fs_corte {b : ℝ} {n t : ℕ} (hb : 0 < b) (hb1 : b < 1) (hn : 0 < n) (ht : t ≤ parada b n) :
    t < n ∧ 0 < fraccion n t ∧ b ≤ fraccion n t ∧ fraccion n t ≤ 1 := by
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < ⌈b * (n:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hcn : ⌈b * (n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  unfold parada at ht
  have htn : t < n := by omega
  obtain ⟨hx0, hx1, hW, -⟩ := fdl_fraccion htn
  refine ⟨htn, hx0, ?_, hx1⟩
  have h1 : ⌈b * (n:ℝ)⌉₊ ≤ n - t := by omega
  have h2 : ((⌈b * (n:ℝ)⌉₊ : ℕ) : ℝ) ≤ ((n-t:ℕ):ℝ) := by exact_mod_cast h1
  have h3 := Nat.le_ceil (b * (n:ℝ))
  rw [hW] at h2
  nlinarith

/-- Producto de tres factores acotados y Lipschitz en un conjunto. -/
theorem fs_lip3 {s : Set ℝ} {a b c : ℝ → ℝ} {A₁ A₂ A₃ K₁ K₂ K₃ : ℝ}
    (ha : ∀ y ∈ s, |a y| ≤ A₁) (hb : ∀ y ∈ s, |b y| ≤ A₂) (hc : ∀ y ∈ s, |c y| ≤ A₃)
    (hka : ∀ y ∈ s, ∀ y' ∈ s, |a y - a y'| ≤ K₁ * |y - y'|)
    (hkb : ∀ y ∈ s, ∀ y' ∈ s, |b y - b y'| ≤ K₂ * |y - y'|)
    (hkc : ∀ y ∈ s, ∀ y' ∈ s, |c y - c y'| ≤ K₃ * |y - y'|) :
    ∀ y ∈ s, ∀ y' ∈ s, |a y * b y * c y - a y' * b y' * c y'| ≤
      (K₁ * A₂ * A₃ + A₁ * K₂ * A₃ + A₁ * A₂ * K₃) * |y - y'| := by
  intro y hy y' hy'
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans (ha y hy)
  have hA₂ : 0 ≤ A₂ := (abs_nonneg _).trans (hb y hy)
  have e : a y * b y * c y - a y' * b y' * c y' =
      (a y - a y') * b y * c y + a y' * (b y - b y') * c y + a y' * b y' * (c y - c y') := by ring
  have h1 : |(a y - a y') * b y * c y| ≤ K₁ * |y - y'| * A₂ * A₃ := by
    have h := hka y hy y' hy'
    have h0 : 0 ≤ K₁ * |y - y'| := (abs_nonneg _).trans h
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul h (hb y hy) (abs_nonneg _) h0) (hc y hy) (abs_nonneg _)
      (mul_nonneg h0 hA₂)
  have h2 : |a y' * (b y - b y') * c y| ≤ A₁ * (K₂ * |y - y'|) * A₃ := by
    have h := hkb y hy y' hy'
    have h0 : 0 ≤ K₂ * |y - y'| := (abs_nonneg _).trans h
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha y' hy') h (abs_nonneg _) hA₁) (hc y hy) (abs_nonneg _)
      (mul_nonneg hA₁ h0)
  have h3 : |a y' * b y' * (c y - c y')| ≤ A₁ * A₂ * (K₃ * |y - y'|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha y' hy') (hb y' hy') (abs_nonneg _) hA₁) (hkc y hy y' hy')
      (abs_nonneg _) (mul_nonneg hA₁ hA₂)
  rw [e]
  calc _ ≤ |(a y - a y') * b y * c y| + |a y' * (b y - b y') * c y| + |a y' * b y' * (c y - c y')| :=
        abs_add_three _ _ _
    _ ≤ K₁ * |y - y'| * A₂ * A₃ + A₁ * (K₂ * |y - y'|) * A₃ + A₁ * A₂ * (K₃ * |y - y'|) := by
        linarith
    _ = _ := by ring

/-- Continuidad de u ↦ φ(u)/U(φ(u)) si φ es continua con valores en [0, 1]. -/
theorem fs_contF {φ : ℝ → ℝ} (hφ : Continuous φ) (h01 : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) : Continuous (fun u => fdl_f (φ u) x) := by
  unfold fdl_f fdl_U
  exact hφ.div (hφ.add (continuous_const.mul (continuous_const.sub hφ)))
    (fun u => (fdl_Upos (h01 u).1 (h01 u).2 hx0 hx1).ne')

/-- Lipschitz de u ↦ φ(u)/U(φ(u)). -/
theorem fs_fLip {φ : ℝ → ℝ} (h01 : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1) {x K : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hK : ∀ u v, |φ u - φ v| ≤ K * |u - v|) (u v : ℝ) :
    |fdl_f (φ u) x - fdl_f (φ v) x| ≤ K / x * |u - v| := by
  refine (fdl_fLip (h01 u).1 (h01 u).2 (h01 v).1 (h01 v).2 hx0 hx1).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hK u v) hx0.le

/-! ## Línea genérica -/

/-- Residuo genérico de una línea: las casillas T, con posición en [0,1) y peso F(posición)/n, frente a
∫ F g, con la discrepancia de recuentos (R6) y la oscilación de F por intervalos (R7). -/
theorem fs_linea (h6 : LeyRiemannDiscrepancia) (h7 : LeyTramoIntegral) {m n : ℕ} (hn : 0 < n)
    (T : Finset (Finset ℕ)) (pos y : Finset ℕ → ℝ) (F g : ℝ → ℝ) (ref : Fin (m+1) → ℝ)
    (B L V : ℝ) (hT : T.card ≤ n) (hpos : ∀ S ∈ T, 0 ≤ pos S ∧ pos S < 1)
    (hy : ∀ S ∈ T, y S = F (pos S) / n) (hF : Continuous F)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1) (hL : 0 ≤ L)
    (hLip : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, |F u - F v| ≤ L * |u - v|)
    (hB : ∀ u ∈ Set.Icc (0:ℝ) 1, |F u| ≤ B)
    (href : ∀ k : Fin (m+1), ref k = ∫ u in extremo m k.val..extremo m (k.val+1), g u)
    (hgabs : ∫ u in (0:ℝ)..1, |g u| ≤ 1) (hV : ∫ u in (0:ℝ)..1, F u * g u = V) :
    |∑ S ∈ T, y S - V| ≤
      B * errorPart T (fun S => tramoDe m (pos S)) n ref + 2 * (L / ((m:ℝ) + 1)) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  set ω := L / ((m:ℝ) + 1) with hω
  have hω0 : 0 ≤ ω := div_nonneg hL hm1.le
  have hext : ∀ k : ℕ, k ≤ m + 1 → extremo m k ∈ Set.Icc (0:ℝ) 1 := by
    intro k hk
    refine ⟨fm_extremoPos m k, ?_⟩
    unfold extremo
    rw [div_le_one hm1]
    have : (k:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast hk
    push_cast at this
    exact this
  have hosc : ∀ k : Fin (m+1), ∀ u ∈ Set.Icc (extremo m k.val) (extremo m (k.val+1)),
      |F u - F (extremo m k.val)| ≤ ω := by
    intro k u hu
    have hk0 := hext k.val (by omega)
    have hk1 := hext (k.val+1) (by omega)
    have hu01 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hk0.1.trans hu.1, hu.2.trans hk1.2⟩
    refine (hLip u hu01 _ hk0).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    have h2 : u - extremo m k.val ≤ 1 / ((m:ℝ) + 1) := by
      have := hu.2
      rw [fm_extremoPaso] at this
      linarith
    calc L * (u - extremo m k.val) ≤ L * (1 / ((m:ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 hL
      _ = ω := by rw [hω]; ring
  have hR6 := h6 T (fun S => tramoDe m (pos S)) n (fun S => F (pos S))
    (fun k => F (extremo m k.val)) ref B ω hn (fun k => hB _ (hext k.val (by omega))) (by
      intro S hS
      have hp := hpos S hS
      have hk := (fm_tramoDe hp.1 hp.2 (tramoDe m (pos S))).mp rfl
      exact hosc _ _ ⟨hk.1, hk.2.le⟩)
  have hR7 := h7 m F g (fun k => F (extremo m k.val)) ω hF hg hosc
  beta_reduce at hR6 hR7
  have hsum : ∑ S ∈ T, y S = (∑ S ∈ T, F (pos S)) / n := by
    rw [sum_div]
    exact sum_congr rfl hy
  have hrefsum : ∑ k, F (extremo m k.val) * ref k =
      ∑ k : Fin (m+1), F (extremo m k.val) * ∫ u in extremo m k.val..extremo m (k.val+1), g u :=
    sum_congr rfl fun k _ => by rw [href k]
  set E := errorPart T (fun S => tramoDe m (pos S)) n ref with hE
  set Sg := ∑ S ∈ T, F (pos S) with hSg
  set R := ∑ k, F (extremo m k.val) * ref k with hR
  have h1 : |Sg / n - R| ≤ B * E + ω := by
    have e : Sg / n - R = (Sg - n * R) / n := by field_simp
    have hc : (T.card : ℝ) ≤ n := by exact_mod_cast hT
    rw [e, abs_div, abs_of_pos hnp, div_le_iff₀ hnp]
    have h3 : ω * T.card ≤ ω * n := mul_le_mul_of_nonneg_left hc hω0
    linarith
  have h2 : |R - V| ≤ ω := by
    rw [← hV, hrefsum]
    refine hR7.trans ?_
    calc ω * ∫ u in (0:ℝ)..1, |g u| ≤ ω * 1 := mul_le_mul_of_nonneg_left hgabs hω0
      _ = ω := mul_one ω
  rw [hsum]
  calc |Sg / n - V| ≤ |Sg / n - R| + |R - V| := abs_sub_le _ _ _
    _ ≤ B * E + ω + ω := add_le_add h1 h2
    _ = _ := by ring

/-! ## Vacancias de referencia de una casilla y átomos de una línea -/

theorem fs_vacRefD (n : ℕ) (i c : Fin n) (x : ℝ) :
    vacRef n (2*n + (ReinasEnergia.idD i c).val) x =
      fdl_f (vacDif (centroCasilla n i.val - centroCasilla n c.val)) x := by
  have hi := i.isLt
  have hc := c.isLt
  have hd : (ReinasEnergia.idD i c).val = n + i.val - c.val := rfl
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold vacRef vacLinea coordOblicua
  rw [if_pos (by omega), if_pos (by omega)]
  have e : (((2*n + (ReinasEnergia.idD i c).val : ℕ) : ℝ) - 3*n) / n =
      centroCasilla n i.val - centroCasilla n c.val := by
    rw [hd]
    unfold centroCasilla
    push_cast [Nat.cast_sub (by omega : c.val ≤ n + i.val)]
    field_simp
    ring
  rw [e]
  rfl

theorem fs_vacRefA (n : ℕ) (i c : Fin n) (x : ℝ) :
    vacRef n (4*n + (ReinasEnergia.idA i c).val) x =
      fdl_f (vacSum (centroCasilla n i.val + centroCasilla n c.val)) x := by
  have hi := i.isLt
  have hc := c.isLt
  have hd : (ReinasEnergia.idA i c).val = i.val + c.val + 1 := rfl
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold vacRef vacLinea coordOblicua
  rw [if_neg (by omega), if_neg (by omega)]
  have e : (((4*n + (ReinasEnergia.idA i c).val : ℕ) : ℝ) - 4*n) / n =
      centroCasilla n i.val + centroCasilla n c.val := by
    rw [hd]
    unfold centroCasilla
    push_cast
    field_simp
    ring
  rw [e]
  rfl

/-- En una fila o columna, los átomos que la contienen son sus casillas vivas. -/
theorem fs_filtroEje {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ} (hj2 : j < 2*n) :
    (atomos n (vivas π t z)).filter (fun S => j ∈ S) = tramoD π t z j := by
  unfold tramoD
  ext S
  simp only [mem_filter]
  constructor
  · rintro ⟨ha, hjS⟩
    refine ⟨ha, ?_, hjS⟩
    rcases (memAtomo.mp ha).2 with ⟨i, c, rfl⟩ | ⟨k, hk, _, rfl⟩
    · exact cardCuatro i c
    · rw [mem_singleton] at hjS
      omega
  · rintro ⟨ha, -, hjS⟩
    exact ⟨ha, hjS⟩

/-- En una oblicua viva, los átomos que la contienen son su vacante y sus casillas vivas. -/
theorem fs_filtroObl {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ}
    (hj : j ∈ vivas π t z) (hj2 : 2*n ≤ j) :
    (atomos n (vivas π t z)).filter (fun S => j ∈ S) = insert {j} (tramoD π t z j) ∧
      ({j} : Finset ℕ) ∉ tramoD π t z j := by
  have hjA : ({j} : Finset ℕ) ∈ atomos n (vivas π t z) :=
    memAtomo.mpr ⟨singleton_subset_iff.mpr hj, .inr ⟨j, hj2, fdl_seis hj, rfl⟩⟩
  refine ⟨?_, fun h => by simp [tramoD] at h⟩
  unfold tramoD
  ext S
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨ha, hjS⟩
    rcases (memAtomo.mp ha).2 with ⟨i, c, rfl⟩ | ⟨k, hk, _, rfl⟩
    · exact .inr ⟨ha, cardCuatro i c, hjS⟩
    · rw [mem_singleton] at hjS
      exact .inl (by rw [hjS])
  · rintro (rfl | ⟨ha, -, hjS⟩)
    · exact ⟨hjA, mem_singleton_self j⟩
    · exact ⟨ha, hjS⟩

/-! ## Cotas puntuales -/

theorem fs_cota3 {a b c A₁ A₂ A₃ : ℝ} (ha : |a| ≤ A₁) (hb : |b| ≤ A₂) (hc : |c| ≤ A₃) :
    |a * b * c| ≤ A₁ * A₂ * A₃ := by
  rw [abs_mul, abs_mul]
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans ha
  have hA₂ : 0 ≤ A₂ := (abs_nonneg _).trans hb
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA₁) hc (abs_nonneg _) (mul_nonneg hA₁ hA₂)

theorem fs_Pcota {a b x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |fdl_P a b x| ≤ 1 := by
  rw [abs_of_nonneg (fdl_Pnn ha0 ha1 hb0 hb1 hx0 hx1)]
  have h1 := fdl_Uge ha0 ha1 hx1
  have h2 := fdl_Uge hb0 hb1 hx1
  unfold fdl_P
  exact mul_le_one₀ (mul_le_one₀ hx1 (hx0.trans h1.1) h1.2) (hx0.trans h2.1) h2.2

theorem fs_absInt {g : ℝ → ℝ} (hg : ∀ u, |g u| ≤ 1) : ∫ u in (0:ℝ)..1, |g u| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun u => |g u|) (fun u _ => by rw [Real.norm_eq_abs, abs_abs]; exact hg u)
  rw [Real.norm_eq_abs] at h
  norm_num at h
  exact (le_abs_self _).trans h

/-- Integral de una indicatriz de (lo, hi] sobre [a, b]: el tramo común, con la convención de los
tramos de las oblicuas. -/
theorem fs_indicador {a b lo hi : ℝ} (h : ℝ → ℝ) (hab : a ≤ b) :
    ∫ u in a..b, (Set.Ioc lo hi).indicator h u =
      ∫ u in (max a lo)..(max (max a lo) (min b hi)), h u := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.Ioc_inter_Ioc]
  by_cases hle : max a lo ≤ min b hi
  · rw [max_eq_right hle, intervalIntegral.integral_of_le hle]
  · rw [Set.Ioc_eq_empty (by linarith [not_le.mp hle] : ¬ max a lo < min b hi),
      MeasureTheory.setIntegral_empty, max_eq_left (not_le.mp hle).le,
      intervalIntegral.integral_same]

/-- Continuidad de los factores axiales del perfil (P1). -/
theorem fs_cont (hP : LeyPerfilUno) : Continuous perfilFisico.fila ∧ Continuous perfilFisico.columna := by
  obtain ⟨K, hR, hC, -, -⟩ := (fs_perfil hP).lipschitz
  exact ⟨hR.continuous, hC.continuous⟩

/-! ## Filas y columnas -/

/-- Semilla continua de una línea axial: C/x · P · (u/U)_D · (u/U)_A. -/
def fs_Feje (C x : ℝ) (P D E : ℝ → ℝ) (u : ℝ) : ℝ :=
  C / x * P u * fdl_f (vacDif (D u)) x * fdl_f (vacSum (E u)) x

/-- Integrando de la referencia axial: x U_D U_A. -/
def fs_geje (x : ℝ) (D E : ℝ → ℝ) (u : ℝ) : ℝ := fdl_P (vacDif (D u)) (vacSum (E u)) x

/-- Regularidad de la semilla axial y producto con el integrando de la referencia. -/
theorem fs_ejeAnalitico {A K b x C M : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hbx : b ≤ x)
    (hx1 : x ≤ 1)
    (hvac : ∀ y y', |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'|)
    {P D E : ℝ → ℝ} (hPc : Continuous P) (hDc : Continuous D) (hEc : Continuous E)
    (hPA : ∀ u ∈ Set.Icc (0:ℝ) 1, |P u| ≤ A) (hPK : ∀ u v, |P u - P v| ≤ K * |u - v|)
    (hDl : ∀ u v, |D u - D v| ≤ |u - v|) (hEl : ∀ u v, |E u - E v| ≤ |u - v|) (hC : |C| ≤ M) :
    Continuous (fs_Feje C x P D E) ∧ Continuous (fs_geje x D E) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, |fs_Feje C x P D E u| ≤ M / b * A * 1 * 1) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        |fs_Feje C x P D E u - fs_Feje C x P D E v| ≤
          (M / b * K * 1 * 1 + M / b * A * (K / b) * 1 + M / b * A * 1 * (K / b)) * |u - v|) ∧
      (∀ u, |fs_geje x D E u| ≤ 1) ∧
      ∀ u, fs_Feje C x P D E u * fs_geje x D E u = C * (P u * vacDif (D u) * vacSum (E u)) := by
  have hx0 : 0 < x := hb.trans_le hbx
  have hM : 0 ≤ M := (abs_nonneg _).trans hC
  have hCx : |C / x| ≤ M / b := by
    rw [abs_div, abs_of_pos hx0]
    exact (div_le_div_of_nonneg_right hC hx0.le).trans (div_le_div_of_nonneg_left hM hb hbx)
  have hKx : K / x ≤ K / b := div_le_div_of_nonneg_left hK hb hbx
  have hφD : ∀ u, 0 ≤ vacDif (D u) ∧ vacDif (D u) ≤ 1 := fun u => fm_vacDif _
  have hφE : ∀ u, 0 ≤ vacSum (E u) ∧ vacSum (E u) ≤ 1 := fun u => fm_vacSum _
  have hfD := fs_contF (fm_contVacDif.comp hDc) hφD hx0 hx1
  have hfE := fs_contF (fm_contVacSum.comp hEc) hφE hx0 hx1
  have ha : ∀ u ∈ Set.Icc (0:ℝ) 1, |C / x * P u| ≤ M / b * A := fun u hu => by
    rw [abs_mul]
    exact mul_le_mul hCx (hPA u hu) (abs_nonneg _) (by positivity)
  have hbD : ∀ u ∈ Set.Icc (0:ℝ) 1, |fdl_f (vacDif (D u)) x| ≤ 1 := fun u _ => by
    have h := fdl_fRango (hφD u).1 (hφD u).2 hx0 hx1
    rw [abs_of_nonneg h.1]
    exact h.2
  have hbE : ∀ u ∈ Set.Icc (0:ℝ) 1, |fdl_f (vacSum (E u)) x| ≤ 1 := fun u _ => by
    have h := fdl_fRango (hφE u).1 (hφE u).2 hx0 hx1
    rw [abs_of_nonneg h.1]
    exact h.2
  have hka : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |C / x * P u - C / x * P v| ≤ M / b * K * |u - v| := fun u _ v _ => by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul hCx (hPK u v) (abs_nonneg _) (by positivity)
  have hkD : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |fdl_f (vacDif (D u)) x - fdl_f (vacDif (D v)) x| ≤ K / b * |u - v| := fun u _ v _ =>
    (fs_fLip hφD hx0 hx1 (fun u v => (hvac _ _).1.trans (mul_le_mul_of_nonneg_left (hDl u v) hK))
      u v).trans (mul_le_mul_of_nonneg_right hKx (abs_nonneg _))
  have hkE : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |fdl_f (vacSum (E u)) x - fdl_f (vacSum (E v)) x| ≤ K / b * |u - v| := fun u _ v _ =>
    (fs_fLip hφE hx0 hx1 (fun u v => (hvac _ _).2.trans (mul_le_mul_of_nonneg_left (hEl u v) hK))
      u v).trans (mul_le_mul_of_nonneg_right hKx (abs_nonneg _))
  have hL := fs_lip3 ha hbD hbE hka hkD hkE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fs_Feje
    exact ((continuous_const.mul hPc).mul hfD).mul hfE
  · unfold fs_geje
    exact fdl_contP (fm_contVacDif.comp hDc) (fm_contVacSum.comp hEc) x
  · intro u hu
    exact fs_cota3 (ha u hu) (hbD u hu) (hbE u hu)
  · intro u hu v hv
    exact hL u hu v hv
  · intro u
    exact fs_Pcota (hφD u).1 (hφD u).2 (hφE u).1 (hφE u).2 hx0.le hx1
  · intro u
    have hUD := fdl_Upos (hφD u).1 (hφD u).2 hx0 hx1
    have hUE := fdl_Upos (hφE u).1 (hφE u).2 hx0 hx1
    unfold fs_Feje fs_geje fdl_f fdl_P
    field_simp
    ring

/-- Datos del perfil que usan las cotas del residuo (salida de `fs_datos`). -/
def fs_Datos (A K : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ K ∧ 0 < perfilFisico.b₀ ∧
    (∀ y ∈ Set.Icc (-1:ℝ) 2, |perfilFisico.fila y| ≤ A ∧ |perfilFisico.columna y| ≤ A) ∧
    ∀ y y' : ℝ, |perfilFisico.fila y - perfilFisico.fila y'| ≤ K * |y - y'| ∧
      |perfilFisico.columna y - perfilFisico.columna y'| ≤ K * |y - y'| ∧
      |vacDif y - vacDif y'| ≤ K * |y - y'| ∧ |vacSum y - vacSum y'| ≤ K * |y - y'|

/-- Constante de Lipschitz de las semillas axiales. -/
def fs_Leje (A K b : ℝ) : ℝ :=
  perfilFisico.b₀ * A / b * K * 1 * 1 + perfilFisico.b₀ * A / b * A * (K / b) * 1 +
    perfilFisico.b₀ * A / b * A * 1 * (K / b)

/-- R8 en la fila j < n (no hace falta que esté viva). -/
theorem fs_fila (hP : LeyPerfilUno) (h3 : LeySemillaProducto) (h6 : LeyRiemannDiscrepancia)
    (h7 : LeyTramoIntegral) {A K b : ℝ} (hD : fs_Datos A K) (hb : 0 < b) (hb1 : b < 1)
    {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} (hn : 0 < n) (ht : t ≤ parada b n)
    {j : ℕ} (hjn : j < n) :
    |∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S),
        semillaPeso n (vivas π t z) (fraccion n t) S - 1| ≤
      perfilFisico.b₀ * A / b * A * 1 * 1 * activaTC (Dfis m n) π t z j +
        2 * (fs_Leje A K b / ((m:ℝ) + 1)) := by
  obtain ⟨hA, hK, hb₀, hAc, hKl⟩ := hD
  obtain ⟨htn, hx0, hbx, hx1⟩ := fs_corte hb hb1 hn ht
  obtain ⟨-, hcC⟩ := fs_cont hP
  have hf := fs_perfil hP
  have hρ := fm_centro hjn
  have hρI : centroCasilla n j ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hC : |perfilFisico.b₀ * perfilFisico.fila (centroCasilla n j)| ≤ perfilFisico.b₀ * A := by
    rw [abs_mul, abs_of_pos hb₀]
    exact mul_le_mul_of_nonneg_left (hAc _ hρI).1 hb₀.le
  obtain ⟨hFc, hgc, hFB, hFL, hg1, hFg⟩ := fs_ejeAnalitico (P := perfilFisico.columna)
    (D := fun u => centroCasilla n j - u) (E := fun u => centroCasilla n j + u) hK hb hbx hx1
    (fun y y' => ⟨(hKl y y').2.2.1, (hKl y y').2.2.2⟩) hcC (continuous_const.sub continuous_id)
    (continuous_const.add continuous_id)
    (fun u hu => (hAc u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2) (fun u v => (hKl u v).2.1)
    (fun u v => le_of_eq (by
      rw [show centroCasilla n j - u - (centroCasilla n j - v) = -(u - v) by ring, abs_neg]))
    (fun u v => le_of_eq (by
      rw [show centroCasilla n j + u - (centroCasilla n j + v) = u - v by ring])) hC
  rw [fs_filtroEje (by omega : j < 2*n)]
  have hI : indiceTramo m n j = fun S => tramoDe m (centroCasilla n (colDe n S)) := by
    funext S
    unfold indiceTramo
    rw [if_pos hjn]
  have hact : activaTC (Dfis m n) π t z j = errorPart (tramoD π t z j)
      (fun S => tramoDe m (centroCasilla n (colDe n S))) n
        (referencia (axialFis m n j) (fraccion n t)) := by
    unfold activaTC
    rw [if_pos (by omega)]
    show errorPart (tramoD π t z j) (indiceTramo m n j) n
      (referencia (axialFis m n j) (fraccion n t)) = _
    rw [hI]
  rw [hact]
  refine fs_linea h6 h7 hn (tramoD π t z j) (fun S => centroCasilla n (colDe n S))
    (semillaPeso n (vivas π t z) (fraccion n t))
    (fs_Feje (perfilFisico.b₀ * perfilFisico.fila (centroCasilla n j)) (fraccion n t)
      perfilFisico.columna (fun u => centroCasilla n j - u) (fun u => centroCasilla n j + u))
    (fs_geje (fraccion n t) (fun u => centroCasilla n j - u) (fun u => centroCasilla n j + u))
    (referencia (axialFis m n j) (fraccion n t)) _ (fs_Leje A K b) 1 ?_ ?_ ?_ hFc
    (hgc.intervalIntegrable 0 1) (by unfold fs_Leje; positivity) hFL hFB ?_ (fs_absInt hg1) ?_
  · -- A lo sumo n casillas: una por columna.
    calc (tramoD π t z j).card ≤ (range n).card := by
          refine card_le_card_of_injOn (fun S => colDe n S) ?_ ?_
          · intro S hS
            obtain ⟨hS1, -⟩ := fdl_tramoCas hS
            obtain ⟨i, c, rfl⟩ := fdl_celda hS1
            show colDe n (cuatro i c) ∈ range n
            rw [mem_range, fm_colDe]
            exact c.isLt
          · intro S hS S' hS' h
            obtain ⟨hS1, hjS⟩ := fdl_tramoCas (mem_coe.mp hS)
            obtain ⟨i, c, rfl⟩ := fdl_celda hS1
            obtain ⟨hS1', hjS'⟩ := fdl_tramoCas (mem_coe.mp hS')
            obtain ⟨i', c', rfl⟩ := fdl_celda hS1'
            have hi : (⟨j, hjn⟩ : Fin n) = i := (filasOriginales i c ⟨j, hjn⟩).mp hjS
            have hi' : (⟨j, hjn⟩ : Fin n) = i' := (filasOriginales i' c' ⟨j, hjn⟩).mp hjS'
            have hc : c = c' := by
              apply Fin.ext
              have h2 : colDe n (cuatro i c) = colDe n (cuatro i' c') := h
              rwa [fm_colDe, fm_colDe] at h2
            rw [← hi, ← hi', hc]
      _ = n := card_range n
  · intro S hS
    obtain ⟨hS1, -⟩ := fdl_tramoCas hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    show 0 ≤ centroCasilla n (colDe n (cuatro i c)) ∧ centroCasilla n (colDe n (cuatro i c)) < 1
    rw [fm_colDe]
    exact ⟨(fm_centro c.isLt).1.le, (fm_centro c.isLt).2⟩
  · -- Semillas de las casillas de la fila.
    intro S hS
    obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    have hsub : cuatro i c ⊆ vivas π t z := (memAtomo.mp (mem_filter.mp hS1).1).1
    have hi : (⟨j, hjn⟩ : Fin n) = i := (filasOriginales i c ⟨j, hjn⟩).mp hjS
    have hij : i.val = j := by rw [← hi]
    show _ = fs_Feje _ _ _ _ _ (centroCasilla n (colDe n (cuatro i c))) / n
    rw [(h3 hP hn hx0).1 i c hsub, fm_colDe]
    unfold semillaCasilla fs_Feje
    rw [fs_vacRefD, fs_vacRefA, hij]
    ring
  · -- Referencia del intervalo k.
    intro k
    have hg := (guardasFisicas m n).2.2.1 j
    unfold referencia fs_geje
    rw [hg]
    exact fdl_refMezcla (A := fun c => centroCasilla n j - c) (B := fun c => centroCasilla n j + c)
      (continuous_const.sub continuous_id) (continuous_const.add continuous_id)
      (pesoAxial m n j k) (fun d => by unfold pesoAxial; rw [if_pos hjn]) (fraccion n t)
  · -- Masa uno de la fila (P1).
    have e : ∀ u, fs_Feje (perfilFisico.b₀ * perfilFisico.fila (centroCasilla n j)) (fraccion n t)
        perfilFisico.columna (fun u => centroCasilla n j - u) (fun u => centroCasilla n j + u) u *
        fs_geje (fraccion n t) (fun u => centroCasilla n j - u) (fun u => centroCasilla n j + u) u =
        densidadUno perfilFisico (centroCasilla n j) u := by
      intro u
      rw [hFg u, (fs_recorte hP _).1, (fs_recorte hP _).2]
      unfold densidadUno
      ring
    simp only [e]
    exact hf.filas _ ⟨hρ.1.le, hρ.2.le⟩

/-- R8 en la columna j − n, con n ≤ j < 2n (no hace falta que esté viva). -/
theorem fs_columna (hP : LeyPerfilUno) (h3 : LeySemillaProducto) (h6 : LeyRiemannDiscrepancia)
    (h7 : LeyTramoIntegral) {A K b : ℝ} (hD : fs_Datos A K) (hb : 0 < b) (hb1 : b < 1)
    {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} (hn : 0 < n) (ht : t ≤ parada b n)
    {j : ℕ} (hjn : n ≤ j) (hj2 : j < 2*n) :
    |∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S),
        semillaPeso n (vivas π t z) (fraccion n t) S - 1| ≤
      perfilFisico.b₀ * A / b * A * 1 * 1 * activaTC (Dfis m n) π t z j +
        2 * (fs_Leje A K b / ((m:ℝ) + 1)) := by
  obtain ⟨hA, hK, hb₀, hAc, hKl⟩ := hD
  obtain ⟨htn, hx0, hbx, hx1⟩ := fs_corte hb hb1 hn ht
  obtain ⟨hcR, -⟩ := fs_cont hP
  have hf := fs_perfil hP
  have hc0 : j - n < n := by omega
  have hρ := fm_centro hc0
  have hρI : centroCasilla n (j - n) ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hC : |perfilFisico.b₀ * perfilFisico.columna (centroCasilla n (j - n))| ≤
      perfilFisico.b₀ * A := by
    rw [abs_mul, abs_of_pos hb₀]
    exact mul_le_mul_of_nonneg_left (hAc _ hρI).2 hb₀.le
  obtain ⟨hFc, hgc, hFB, hFL, hg1, hFg⟩ := fs_ejeAnalitico (P := perfilFisico.fila)
    (D := fun u => u - centroCasilla n (j - n)) (E := fun u => u + centroCasilla n (j - n)) hK hb
    hbx hx1 (fun y y' => ⟨(hKl y y').2.2.1, (hKl y y').2.2.2⟩) hcR (continuous_id.sub continuous_const)
    (continuous_id.add continuous_const)
    (fun u hu => (hAc u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1) (fun u v => (hKl u v).1)
    (fun u v => le_of_eq (by
      rw [show u - centroCasilla n (j - n) - (v - centroCasilla n (j - n)) = u - v by ring]))
    (fun u v => le_of_eq (by
      rw [show u + centroCasilla n (j - n) - (v + centroCasilla n (j - n)) = u - v by ring])) hC
  rw [fs_filtroEje hj2]
  have hI : indiceTramo m n j = fun S => tramoDe m (centroCasilla n (filaDe n S)) := by
    funext S
    unfold indiceTramo
    rw [if_neg (by omega)]
  have hact : activaTC (Dfis m n) π t z j = errorPart (tramoD π t z j)
      (fun S => tramoDe m (centroCasilla n (filaDe n S))) n
        (referencia (axialFis m n j) (fraccion n t)) := by
    unfold activaTC
    rw [if_pos hj2]
    show errorPart (tramoD π t z j) (indiceTramo m n j) n
      (referencia (axialFis m n j) (fraccion n t)) = _
    rw [hI]
  rw [hact]
  have hcol : ∀ i c : Fin n, j ∈ cuatro i c → c = ⟨j - n, hc0⟩ := by
    intro i c hjS
    have hjS' : n + (⟨j - n, hc0⟩ : Fin n).val ∈ cuatro i c := by
      show n + (j - n) ∈ cuatro i c
      rw [show n + (j - n) = j by omega]
      exact hjS
    exact ((colOriginal i c ⟨j - n, hc0⟩).mp hjS').symm
  refine fs_linea h6 h7 hn (tramoD π t z j) (fun S => centroCasilla n (filaDe n S))
    (semillaPeso n (vivas π t z) (fraccion n t))
    (fs_Feje (perfilFisico.b₀ * perfilFisico.columna (centroCasilla n (j - n))) (fraccion n t)
      perfilFisico.fila (fun u => u - centroCasilla n (j - n)) (fun u => u + centroCasilla n (j - n)))
    (fs_geje (fraccion n t) (fun u => u - centroCasilla n (j - n))
      (fun u => u + centroCasilla n (j - n)))
    (referencia (axialFis m n j) (fraccion n t)) _ (fs_Leje A K b) 1 ?_ ?_ ?_ hFc
    (hgc.intervalIntegrable 0 1) (by unfold fs_Leje; positivity) hFL hFB ?_ (fs_absInt hg1) ?_
  · -- A lo sumo n casillas: una por fila.
    calc (tramoD π t z j).card ≤ (range n).card := by
          refine card_le_card_of_injOn (fun S => filaDe n S) ?_ ?_
          · intro S hS
            obtain ⟨hS1, -⟩ := fdl_tramoCas hS
            obtain ⟨i, c, rfl⟩ := fdl_celda hS1
            show filaDe n (cuatro i c) ∈ range n
            rw [mem_range, fm_filaDe]
            exact i.isLt
          · intro S hS S' hS' h
            obtain ⟨hS1, hjS⟩ := fdl_tramoCas (mem_coe.mp hS)
            obtain ⟨i, c, rfl⟩ := fdl_celda hS1
            obtain ⟨hS1', hjS'⟩ := fdl_tramoCas (mem_coe.mp hS')
            obtain ⟨i', c', rfl⟩ := fdl_celda hS1'
            have hi : i = i' := by
              apply Fin.ext
              have h2 : filaDe n (cuatro i c) = filaDe n (cuatro i' c') := h
              rwa [fm_filaDe, fm_filaDe] at h2
            rw [hcol i c hjS, hcol i' c' hjS', hi]
      _ = n := card_range n
  · intro S hS
    obtain ⟨hS1, -⟩ := fdl_tramoCas hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    show 0 ≤ centroCasilla n (filaDe n (cuatro i c)) ∧ centroCasilla n (filaDe n (cuatro i c)) < 1
    rw [fm_filaDe]
    exact ⟨(fm_centro i.isLt).1.le, (fm_centro i.isLt).2⟩
  · -- Semillas de las casillas de la columna.
    intro S hS
    obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    have hsub : cuatro i c ⊆ vivas π t z := (memAtomo.mp (mem_filter.mp hS1).1).1
    have hcj : c.val = j - n := by rw [hcol i c hjS]
    show _ = fs_Feje _ _ _ _ _ (centroCasilla n (filaDe n (cuatro i c))) / n
    rw [(h3 hP hn hx0).1 i c hsub, fm_filaDe]
    unfold semillaCasilla fs_Feje
    rw [fs_vacRefD, fs_vacRefA, hcj]
    ring
  · -- Referencia del intervalo k.
    intro k
    have hg := (guardasFisicas m n).2.2.1 j
    unfold referencia fs_geje
    rw [hg]
    exact fdl_refMezcla (A := fun c => c - centroCasilla n (j - n))
      (B := fun c => c + centroCasilla n (j - n))
      (continuous_id.sub continuous_const) (continuous_id.add continuous_const)
      (pesoAxial m n j k) (fun d => by unfold pesoAxial; rw [if_neg (by omega), if_pos hj2])
      (fraccion n t)
  · -- Masa uno de la columna (P1).
    have e : ∀ u, fs_Feje (perfilFisico.b₀ * perfilFisico.columna (centroCasilla n (j - n)))
        (fraccion n t) perfilFisico.fila (fun u => u - centroCasilla n (j - n))
        (fun u => u + centroCasilla n (j - n)) u *
        fs_geje (fraccion n t) (fun u => u - centroCasilla n (j - n))
          (fun u => u + centroCasilla n (j - n)) u =
        densidadUno perfilFisico u (centroCasilla n (j - n)) := by
      intro u
      rw [hFg u, (fs_recorte hP _).1, (fs_recorte hP _).2]
      unfold densidadUno
      ring
    simp only [e]
    exact hf.columnas _ ⟨hρ.1.le, hρ.2.le⟩

/-! ## Oblicuas -/

/-- Coordenada de la columna de la casilla de la oblicua j con centro de fila u. -/
def fs_sigma (n j : ℕ) (u : ℝ) : ℝ :=
  if j < 4*n then u - coordOblicua n j else coordOblicua n j - u

/-- Semilla continua de una oblicua sin su vacante: b₀/x · r_R · r_C · (u/U) de la transversal. -/
def fs_Gobl (n j : ℕ) (x u : ℝ) : ℝ :=
  perfilFisico.b₀ / x * perfilFisico.fila u * perfilFisico.columna (fs_sigma n j u) *
    fdl_f (vacTransversal n j u) x

/-- Integrando de los objetivos de la oblicua: x² U de la transversal en (inicio, fin]. -/
def fs_gobl (n j : ℕ) (x : ℝ) : ℝ → ℝ :=
  (Set.Ioc (inicioOblicua n j) (finOblicua n j)).indicator (fun u => fdl_P 0 (vacTransversal n j u) x)

/-- Constante de Lipschitz de las semillas de las oblicuas. -/
def fs_Lobl (A K b : ℝ) : ℝ :=
  perfilFisico.b₀ / b * K * A * 1 + perfilFisico.b₀ / b * A * K * 1 +
    perfilFisico.b₀ / b * A * A * (2 * K / b)

/-- Coordenada y dominio de filas de una oblicua: [inicio, fin] es [máx(0,d), mín(1,1+d)] en las de
diferencia y [máx(0,a−1), mín(1,a)] en las de suma. -/
theorem fs_geoObl {n j : ℕ} (hn : 0 < n) (hjl : j ∈ lineas n) (hj2 : 2*n ≤ j) :
    (j < 4*n → -1 ≤ coordOblicua n j ∧ coordOblicua n j ≤ 1 ∧
      inicioOblicua n j = max 0 (coordOblicua n j) ∧
      finOblicua n j = min 1 (1 + coordOblicua n j)) ∧
    (¬ j < 4*n → 0 ≤ coordOblicua n j ∧ coordOblicua n j ≤ 2 ∧
      inicioOblicua n j = max 0 (coordOblicua n j - 1) ∧ finOblicua n j = min 1 (coordOblicua n j)) := by
  have hl := fm_lineas hjl
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hjr : (2*n:ℝ) ≤ j := by exact_mod_cast hj2
  have hj6 : (j:ℝ) < 6*n := by exact_mod_cast hl.1
  constructor
  · intro h4
    have hj4 : (j:ℝ) < 4*n := by exact_mod_cast h4
    have hc : coordOblicua n j = ((j:ℝ) - 3*n) / n := by unfold coordOblicua; rw [if_pos h4]
    have hid : idOblicua n j = j - 2*n := by unfold idOblicua; rw [if_pos h4]
    rw [hc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hnp]; linarith
    · rw [div_le_iff₀ hnp]; linarith
    · unfold inicioOblicua
      rw [hid]
      rcases le_or_lt (3*n) j with h3 | h3
      · have h3r : (3*n:ℝ) ≤ j := by exact_mod_cast h3
        rw [show j - 2*n - n = j - 3*n by omega, Nat.cast_sub h3,
          max_eq_right (div_nonneg (by linarith) hnp.le)]
        push_cast
        ring
      · have h3r : (j:ℝ) < 3*n := by exact_mod_cast h3
        rw [show j - 2*n - n = 0 by omega, Nat.cast_zero, zero_div, max_eq_left]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hnp.le
    · unfold finOblicua
      rw [hid]
      have e : 1 + ((j:ℝ) - 3*n) / n = ((j:ℝ) - 2*n) / n := by field_simp; ring
      rw [e]
      rcases le_or_lt (j - 2*n) n with h3 | h3
      · have h3r : (j:ℝ) - 2*n ≤ n := by
          have : ((j - 2*n : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
          rwa [Nat.cast_sub hj2, Nat.cast_mul, Nat.cast_ofNat] at this
        rw [min_eq_right h3, min_eq_right ((div_le_one hnp).mpr h3r), Nat.cast_sub hj2]
        push_cast
        ring
      · have h3r : (n:ℝ) < (j:ℝ) - 2*n := by
          have : (n:ℝ) < ((j - 2*n : ℕ) : ℝ) := by exact_mod_cast h3
          rwa [Nat.cast_sub hj2, Nat.cast_mul, Nat.cast_ofNat] at this
        rw [min_eq_left h3.le, min_eq_left ((one_le_div hnp).mpr h3r.le), div_self hnp.ne']
  · intro h4
    have h4' : 4*n < j := by have := hl.2.2; omega
    have hj4 : (4*n:ℝ) < j := by exact_mod_cast h4'
    have hc : coordOblicua n j = ((j:ℝ) - 4*n) / n := by unfold coordOblicua; rw [if_neg h4]
    have hid : idOblicua n j = j - 4*n := by unfold idOblicua; rw [if_neg h4]
    rw [hc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) hnp.le
    · rw [div_le_iff₀ hnp]; linarith
    · unfold inicioOblicua
      rw [hid]
      have e : ((j:ℝ) - 4*n) / n - 1 = ((j:ℝ) - 5*n) / n := by field_simp; ring
      rw [e]
      rcases le_or_lt (5*n) j with h3 | h3
      · have h3r : (5*n:ℝ) ≤ j := by exact_mod_cast h3
        rw [show j - 4*n - n = j - 5*n by omega, Nat.cast_sub h3,
          max_eq_right (div_nonneg (by linarith) hnp.le)]
        push_cast
        ring
      · have h3r : (j:ℝ) < 5*n := by exact_mod_cast h3
        rw [show j - 4*n - n = 0 by omega, Nat.cast_zero, zero_div, max_eq_left]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hnp.le
    · unfold finOblicua
      rw [hid]
      have h4n : 4*n ≤ j := h4'.le
      rcases le_or_lt (j - 4*n) n with h3 | h3
      · have h3r : (j:ℝ) - 4*n ≤ n := by
          have : ((j - 4*n : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
          rwa [Nat.cast_sub h4n, Nat.cast_mul, Nat.cast_ofNat] at this
        rw [min_eq_right h3, min_eq_right ((div_le_one hnp).mpr h3r), Nat.cast_sub h4n]
        push_cast
        ring
      · have h3r : (n:ℝ) < (j:ℝ) - 4*n := by
          have : (n:ℝ) < ((j - 4*n : ℕ) : ℝ) := by exact_mod_cast h3
          rwa [Nat.cast_sub h4n, Nat.cast_mul, Nat.cast_ofNat] at this
        rw [min_eq_left h3.le, min_eq_left ((one_le_div hnp).mpr h3r.le), div_self hnp.ne']

/-- Semilla de una casilla de la oblicua j: vacancia prevista de j por la semilla continua en su fila. -/
theorem fs_semObl {n j : ℕ} (hn : 0 < n) (hjl : j ∈ lineas n) (hj2 : 2*n ≤ j) {i c : Fin n}
    (hjS : j ∈ cuatro i c) (x : ℝ) :
    semillaCasilla n x i c = vacRef n j x * fs_Gobl n j x (centroCasilla n i.val) / n := by
  have hmem := (fm_obliMem hjl hj2 i c).mp hjS
  have hi := i.isLt
  have hc := c.isLt
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  unfold semillaCasilla fs_Gobl fs_sigma
  by_cases h4 : j < 4*n
  · rw [if_pos h4] at hmem
    have hjD : 2*n + (ReinasEnergia.idD i c).val = j := by
      show 2*n + (n + i.val - c.val) = j
      omega
    have hjr : (j:ℝ) = 3*n + i - c := by
      have := congrArg (Nat.cast (R := ℝ)) hmem
      push_cast at this
      linarith
    have hco : coordOblicua n j = ((j:ℝ) - 3*n) / n := by unfold coordOblicua; rw [if_pos h4]
    have e1 : centroCasilla n i.val - coordOblicua n j = centroCasilla n c.val := by
      rw [hco, hjr]
      unfold centroCasilla
      field_simp
      ring
    have e2 : vacTransversal n j (centroCasilla n i.val) =
        vacSum (centroCasilla n i.val + centroCasilla n c.val) := by
      unfold vacTransversal
      rw [if_pos h4, hco, hjr]
      congr 1
      unfold centroCasilla
      field_simp
      ring
    rw [hjD, fs_vacRefA, if_pos h4, e1, e2]
    ring
  · rw [if_neg h4] at hmem
    have hjA : 4*n + (ReinasEnergia.idA i c).val = j := by
      show 4*n + (i.val + c.val + 1) = j
      omega
    have hjr : (j:ℝ) = 4*n + i + c + 1 := by
      have := congrArg (Nat.cast (R := ℝ)) hmem
      push_cast at this
      linarith
    have hco : coordOblicua n j = ((j:ℝ) - 4*n) / n := by unfold coordOblicua; rw [if_neg h4]
    have e1 : coordOblicua n j - centroCasilla n i.val = centroCasilla n c.val := by
      rw [hco, hjr]
      unfold centroCasilla
      field_simp
      ring
    have e2 : vacTransversal n j (centroCasilla n i.val) =
        vacDif (centroCasilla n i.val - centroCasilla n c.val) := by
      unfold vacTransversal
      rw [if_neg h4, hco, hjr]
      congr 1
      unfold centroCasilla
      field_simp
      ring
    rw [hjA, fs_vacRefD, if_neg h4, e1, e2]
    ring

/-- Ecuación de la vacancia de la oblicua (P1, `vacResta` y `vacSuma`): u · J = 1 − u. -/
theorem fs_masaObl (hP : LeyPerfilUno) {n j : ℕ} (hn : 0 < n) (hjl : j ∈ lineas n) (hj2 : 2*n ≤ j) :
    vacLinea n j * (∫ u in inicioOblicua n j..finOblicua n j, perfilFisico.b₀ * perfilFisico.fila u *
      perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u) = 1 - vacLinea n j := by
  have hf := fs_perfil hP
  obtain ⟨hD, hA⟩ := fs_geoObl hn hjl hj2
  rw [← intervalIntegral.integral_const_mul]
  by_cases h4 : j < 4*n
  · obtain ⟨h1, h2, hini, hfin⟩ := hD h4
    have hv : vacLinea n j = perfilFisico.resta (coordOblicua n j) := by
      unfold vacLinea
      rw [if_pos h4]
      exact (fs_recorte hP _).1
    have e : ∀ u, vacLinea n j * (perfilFisico.b₀ * perfilFisico.fila u *
        perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u) =
        densidadUno perfilFisico u (u - coordOblicua n j) := by
      intro u
      unfold fs_sigma vacTransversal densidadUno
      rw [if_pos h4, if_pos h4, hv, (fs_recorte hP _).2,
        show u - (u - coordOblicua n j) = coordOblicua n j by ring,
        show u + (u - coordOblicua n j) = 2 * u - coordOblicua n j by ring]
      ring
    simp only [e]
    rw [hini, hfin, hv]
    have := hf.vacResta (coordOblicua n j) ⟨h1, h2⟩
    linarith
  · obtain ⟨h1, h2, hini, hfin⟩ := hA h4
    have hv : vacLinea n j = perfilFisico.suma (coordOblicua n j) := by
      unfold vacLinea
      rw [if_neg h4]
      exact (fs_recorte hP _).2
    have e : ∀ u, vacLinea n j * (perfilFisico.b₀ * perfilFisico.fila u *
        perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u) =
        densidadUno perfilFisico u (coordOblicua n j - u) := by
      intro u
      unfold fs_sigma vacTransversal densidadUno
      rw [if_neg h4, if_neg h4, hv, (fs_recorte hP _).1,
        show u - (coordOblicua n j - u) = 2 * u - coordOblicua n j by ring,
        show u + (coordOblicua n j - u) = coordOblicua n j by ring]
      ring
    simp only [e]
    rw [hini, hfin, hv]
    have := hf.vacSuma (coordOblicua n j) ⟨h1, h2⟩
    linarith

/-- Los objetivos de la oblicua son las integrales por intervalos de su integrando con indicatriz. -/
theorem fs_refObl {m n j : ℕ} (k : Fin (m+1)) (x : ℝ) :
    objetivo (oblicuaFis m n j) x k =
      ∫ u in extremo m k.val..extremo m (k.val+1), fs_gobl n j x u := by
  rw [fdl_refObl, fs_gobl, fs_indicador _ (by rw [fm_extremoPaso]; linarith [fm_unoPos m])]
  rfl

/-- Integral de la semilla continua contra el integrando: x · J. -/
theorem fs_intObl {n j : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (h0 : 0 ≤ inicioOblicua n j)
    (h01 : inicioOblicua n j ≤ finOblicua n j) (h1 : finOblicua n j ≤ 1) :
    ∫ u in (0:ℝ)..1, fs_Gobl n j x u * fs_gobl n j x u =
      x * ∫ u in inicioOblicua n j..finOblicua n j, perfilFisico.b₀ * perfilFisico.fila u *
        perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u := by
  have e1 : ∀ u, fs_Gobl n j x u * fs_gobl n j x u =
      (Set.Ioc (inicioOblicua n j) (finOblicua n j)).indicator
        (fun u => fs_Gobl n j x u * fdl_P 0 (vacTransversal n j u) x) u := by
    intro u
    unfold fs_gobl
    exact (Set.indicator_mul_right _ _ _).symm
  simp only [e1]
  rw [fs_indicador _ zero_le_one, max_eq_right h0, min_eq_right h1, max_eq_right h01,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hU := fdl_Upos (fm_vacTrans n j u).1 (fm_vacTrans n j u).2 hx0 hx1
  unfold fdl_U at hU
  show fs_Gobl n j x u * fdl_P 0 (vacTransversal n j u) x = x * (perfilFisico.b₀ *
    perfilFisico.fila u * perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u)
  unfold fs_Gobl fdl_f fdl_P fdl_U
  field_simp
  ring

/-- Regularidad de la semilla continua de una oblicua y de su integrando. -/
theorem fs_oblAnalitico (hP : LeyPerfilUno) {A K b x : ℝ} (hD : fs_Datos A K) (hb : 0 < b)
    (hbx : b ≤ x) (hx1 : x ≤ 1) {n j : ℕ} (hn : 0 < n) (hjl : j ∈ lineas n) (hj2 : 2*n ≤ j) :
    Continuous (fs_Gobl n j x) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, |fs_Gobl n j x u| ≤ perfilFisico.b₀ * A / b * A * 1 * 1) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
        |fs_Gobl n j x u - fs_Gobl n j x v| ≤ fs_Lobl A K b * |u - v|) ∧
      IntervalIntegrable (fs_gobl n j x) MeasureTheory.volume 0 1 ∧ ∀ u, |fs_gobl n j x u| ≤ 1 := by
  obtain ⟨hA, hK, hb₀, hAc, hKl⟩ := hD
  obtain ⟨hcR, hcC⟩ := fs_cont hP
  have hx0 : 0 < x := hb.trans_le hbx
  obtain ⟨hDo, hAo⟩ := fs_geoObl hn hjl hj2
  have hσ : ∀ u ∈ Set.Icc (0:ℝ) 1, fs_sigma n j u ∈ Set.Icc (-1:ℝ) 2 := by
    intro u hu
    unfold fs_sigma
    split_ifs with h4
    · obtain ⟨h1, h2, -, -⟩ := hDo h4
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · obtain ⟨h1, h2, -, -⟩ := hAo h4
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hσl : ∀ u v, |fs_sigma n j u - fs_sigma n j v| = |u - v| := by
    intro u v
    unfold fs_sigma
    split_ifs
    · congr 1; ring
    · rw [show coordOblicua n j - u - (coordOblicua n j - v) = -(u - v) by ring, abs_neg]
  have hσc : Continuous (fs_sigma n j) := by
    unfold fs_sigma
    split_ifs
    · exact continuous_id.sub continuous_const
    · exact continuous_const.sub continuous_id
  have hvT := fm_vacTrans n j
  have hfc := fs_contF (fdl_contTrans n j) hvT hx0 hx1
  have hbx' : perfilFisico.b₀ / x ≤ perfilFisico.b₀ / b := div_le_div_of_nonneg_left hb₀.le hb hbx
  have hb₀x : |perfilFisico.b₀ / x| ≤ perfilFisico.b₀ / b := by
    rw [abs_of_pos (div_pos hb₀ hx0)]
    exact hbx'
  have ha : ∀ u ∈ Set.Icc (0:ℝ) 1, |perfilFisico.b₀ / x * perfilFisico.fila u| ≤
      perfilFisico.b₀ / b * A := fun u hu => by
    rw [abs_mul]
    exact mul_le_mul hb₀x (hAc u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1 (abs_nonneg _)
      (by positivity)
  have hb' : ∀ u ∈ Set.Icc (0:ℝ) 1, |perfilFisico.columna (fs_sigma n j u)| ≤ A :=
    fun u hu => (hAc _ (hσ u hu)).2
  have hc' : ∀ u ∈ Set.Icc (0:ℝ) 1, |fdl_f (vacTransversal n j u) x| ≤ 1 := fun u _ => by
    have h := fdl_fRango (hvT u).1 (hvT u).2 hx0 hx1
    rw [abs_of_nonneg h.1]
    exact h.2
  have hka : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |perfilFisico.b₀ / x * perfilFisico.fila u - perfilFisico.b₀ / x * perfilFisico.fila v| ≤
        perfilFisico.b₀ / b * K * |u - v| := fun u _ v _ => by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul hb₀x (hKl u v).1 (abs_nonneg _) (by positivity)
  have hkb : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |perfilFisico.columna (fs_sigma n j u) - perfilFisico.columna (fs_sigma n j v)| ≤
        K * |u - v| := fun u _ v _ => by
    rw [← hσl u v]
    exact (hKl _ _).2.1
  have hkc : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      |fdl_f (vacTransversal n j u) x - fdl_f (vacTransversal n j v) x| ≤ 2 * K / b * |u - v| := by
    intro u _ v _
    have hT : ∀ u v, |vacTransversal n j u - vacTransversal n j v| ≤ 2 * K * |u - v| := by
      intro u v
      refine (fdl_transLip (fun y y' => ⟨(hKl y y').2.2.1, (hKl y y').2.2.2⟩) n j u v).trans
        (le_of_eq ?_)
      rw [abs_mul, abs_two]
      ring
    refine (fs_fLip hvT hx0 hx1 hT u v).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hb hbx)
      (abs_nonneg _)
  have hL := fs_lip3 ha hb' hc' hka hkb hkc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fs_Gobl
    exact ((continuous_const.mul hcR).mul (hcC.comp hσc)).mul hfc
  · intro u hu
    unfold fs_Gobl
    refine (fs_cota3 (ha u hu) (hb' u hu) (hc' u hu)).trans (le_of_eq ?_)
    ring
  · intro u hu v hv
    unfold fs_Gobl fs_Lobl
    exact hL u hu v hv
  · have h := (fdl_contP (a := fun _ => (0:ℝ)) continuous_const (fdl_contTrans n j) x).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1
    unfold fs_gobl
    rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator measurableSet_Ioc
  · intro u
    unfold fs_gobl
    rw [Set.indicator_apply]
    split_ifs
    · exact fs_Pcota le_rfl zero_le_one (hvT u).1 (hvT u).2 hx0.le hx1
    · simp

/-- Las líneas vivas son líneas del tablero. -/
theorem fs_vivasLineas {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ}
    (hj : j ∈ vivas π t z) : j ∈ lineas n := by
  unfold vivas libres at hj
  unfold lineas
  simp only [mem_sdiff, mem_range] at hj ⊢
  exact ⟨hj.1.1, hj.2⟩

/-- R9 en una oblicua viva: su vacante más sus casillas vivas. -/
theorem fs_oblicua (hP : LeyPerfilUno) (h3 : LeySemillaProducto) (h6 : LeyRiemannDiscrepancia)
    (h7 : LeyTramoIntegral) {A K b : ℝ} (hD : fs_Datos A K) (hb : 0 < b) (hb1 : b < 1)
    {m n t : ℕ} {π : OrdenFila n} {z : Posicion n} (hn : 0 < n) (ht : t ≤ parada b n)
    {j : ℕ} (hj : j ∈ vivas π t z) (hj2 : 2*n ≤ j) :
    |∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S),
        semillaPeso n (vivas π t z) (fraccion n t) S - 1| ≤
      perfilFisico.b₀ * A / b * A * 1 * 1 * activaTC (Dfis m n) π t z j +
        2 * (fs_Lobl A K b / ((m:ℝ) + 1)) := by
  have hD' := hD
  obtain ⟨hA, hK, hb₀, -, -⟩ := hD
  obtain ⟨htn, hx0, hbx, hx1⟩ := fs_corte hb hb1 hn ht
  have hjl := fs_vivasLineas hj
  obtain ⟨hGc, hGB, hGL, hgi, hg1⟩ := fs_oblAnalitico hP hD' hb hbx hx1 hn hjl hj2
  obtain ⟨hfil, hnot⟩ := fs_filtroObl hj hj2
  rw [hfil, sum_insert hnot, (h3 hP hn hx0).2 j hj hj2 (fdl_seis hj)]
  have hcas : ∀ S ∈ tramoD π t z j, semillaPeso n (vivas π t z) (fraccion n t) S =
      vacRef n j (fraccion n t) *
        (fs_Gobl n j (fraccion n t) (centroCasilla n (filaDe n S)) / n) := by
    intro S hS
    obtain ⟨hS1, hjS⟩ := fdl_tramoCas hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    have hsub : cuatro i c ⊆ vivas π t z := (memAtomo.mp (mem_filter.mp hS1).1).1
    rw [(h3 hP hn hx0).1 i c hsub, fs_semObl hn hjl hj2 hjS, fm_filaDe]
    ring
  rw [sum_congr rfl hcas, ← mul_sum]
  -- Dominio de filas de la oblicua.
  obtain ⟨hDo, hAo⟩ := fs_geoObl hn hjl hj2
  have hseg : 0 ≤ inicioOblicua n j ∧ inicioOblicua n j ≤ finOblicua n j ∧
      finOblicua n j ≤ 1 := by
    by_cases h4 : j < 4*n
    · obtain ⟨h1, h2, hini, hfin⟩ := hDo h4
      rw [hini, hfin]
      exact ⟨le_max_left _ _, max_le (le_min zero_le_one (by linarith))
        (le_min h2 (by linarith)), min_le_left _ _⟩
    · obtain ⟨h1, h2, hini, hfin⟩ := hAo h4
      rw [hini, hfin]
      exact ⟨le_max_left _ _, max_le (le_min zero_le_one h1)
        (le_min (by linarith) (by linarith)), min_le_left _ _⟩
  -- A lo sumo una casilla por fila.
  have hcard : (tramoD π t z j).card ≤ n := by
    calc (tramoD π t z j).card ≤ (range n).card := by
          refine card_le_card_of_injOn (fun S => filaDe n S) ?_ ?_
          · intro S hS
            obtain ⟨hS1, -⟩ := fdl_tramoCas hS
            obtain ⟨i, c, rfl⟩ := fdl_celda hS1
            show filaDe n (cuatro i c) ∈ range n
            rw [mem_range, fm_filaDe]
            exact i.isLt
          · intro S hS S' hS' h
            obtain ⟨hS1, hjS⟩ := fdl_tramoCas (mem_coe.mp hS)
            obtain ⟨i, c, rfl⟩ := fdl_celda hS1
            obtain ⟨hS1', hjS'⟩ := fdl_tramoCas (mem_coe.mp hS')
            obtain ⟨i', c', rfl⟩ := fdl_celda hS1'
            have hi : i = i' := by
              apply Fin.ext
              have h2 : filaDe n (cuatro i c) = filaDe n (cuatro i' c') := h
              rwa [fm_filaDe, fm_filaDe] at h2
            subst hi
            rw [fm_obliUnica hjl hj2 hjS hjS']
      _ = n := card_range n
  have hpos : ∀ S ∈ tramoD π t z j, 0 ≤ centroCasilla n (filaDe n S) ∧
      centroCasilla n (filaDe n S) < 1 := by
    intro S hS
    obtain ⟨hS1, -⟩ := fdl_tramoCas hS
    obtain ⟨i, c, rfl⟩ := fdl_celda hS1
    rw [fm_filaDe]
    exact ⟨(fm_centro i.isLt).1.le, (fm_centro i.isLt).2⟩
  have hJ := fs_masaObl hP hn hjl hj2
  have hact : activaTC (Dfis m n) π t z j = errorPart (tramoD π t z j)
      (fun S => tramoDe m (centroCasilla n (filaDe n S))) n
        (objetivo (oblicuaFis m n j) (fraccion n t)) := by
    unfold activaTC
    rw [if_neg (by omega)]
    rfl
  rw [hact]
  have hlin := fs_linea h6 h7 hn (tramoD π t z j) (fun S => centroCasilla n (filaDe n S))
    (fun S => fs_Gobl n j (fraccion n t) (centroCasilla n (filaDe n S)) / n)
    (fs_Gobl n j (fraccion n t)) (fs_gobl n j (fraccion n t))
    (objetivo (oblicuaFis m n j) (fraccion n t)) _ (fs_Lobl A K b)
    (fraccion n t * ∫ u in inicioOblicua n j..finOblicua n j, perfilFisico.b₀ * perfilFisico.fila u *
      perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u)
    hcard hpos (fun S _ => rfl) hGc hgi (by unfold fs_Lobl; positivity) hGL hGB
    (fun k => fs_refObl k _) (fs_absInt hg1) (fs_intObl hx0 hx1 hseg.1 hseg.2.1 hseg.2.2)
  beta_reduce at hlin
  -- La vacancia prevista cierra la ecuación de la oblicua: h · (1 + x J) = 1.
  have hu : 0 ≤ vacLinea n j ∧ vacLinea n j ≤ 1 := by
    unfold vacLinea
    split_ifs
    · exact fm_vacDif _
    · exact fm_vacSum _
  have hU := fdl_Upos hu.1 hu.2 hx0 hx1
  unfold fdl_U at hU
  have hh01 : 0 ≤ vacRef n j (fraccion n t) ∧ vacRef n j (fraccion n t) ≤ 1 :=
    fdl_fRango hu.1 hu.2 hx0 hx1
  have hh : vacRef n j (fraccion n t) * (1 + fraccion n t * ∫ u in inicioOblicua n j..finOblicua n j,
      perfilFisico.b₀ * perfilFisico.fila u * perfilFisico.columna (fs_sigma n j u) *
        vacTransversal n j u) = 1 := by
    unfold vacRef
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hU.ne']
    linear_combination (fraccion n t) * hJ
  set J := ∫ u in inicioOblicua n j..finOblicua n j, perfilFisico.b₀ * perfilFisico.fila u *
    perfilFisico.columna (fs_sigma n j u) * vacTransversal n j u with hJdef
  set Sg := ∑ S ∈ tramoD π t z j, fs_Gobl n j (fraccion n t) (centroCasilla n (filaDe n S)) / n
    with hSg
  calc |vacRef n j (fraccion n t) + vacRef n j (fraccion n t) * Sg - 1| =
        vacRef n j (fraccion n t) * |Sg - fraccion n t * J| := by
          rw [show vacRef n j (fraccion n t) + vacRef n j (fraccion n t) * Sg - 1 =
            vacRef n j (fraccion n t) * (Sg - fraccion n t * J) by linear_combination hh,
            abs_mul, abs_of_nonneg hh01.1]
    _ ≤ 1 * |Sg - fraccion n t * J| := mul_le_mul_of_nonneg_right hh01.2 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hlin

/-! ## Leyes R8, R9 y R10 -/

/-- R8. Residuo de las semillas en las filas y columnas vivas, condicionado a R3, R6 y R7. -/
theorem residuoEjesCond (h3 : LeySemillaProducto) (h6 : LeyRiemannDiscrepancia)
    (h7 : LeyTramoIntegral) : LeyResiduoEjes := by
  intro hP b hb0 hb1
  obtain ⟨A, K, hD⟩ := fs_datos hP
  have hD' : fs_Datos A K := hD
  obtain ⟨hA, hK, hb₀, -, -⟩ := hD
  have hL : 0 ≤ fs_Leje A K b := by unfold fs_Leje; positivity
  refine ⟨perfilFisico.b₀ * A / b * A * 1 * 1, 2 * fs_Leje A K b, by positivity, by positivity, ?_⟩
  intro m n t π z hn ht _ j _ hj2
  have hm : 2 * (fs_Leje A K b / ((m:ℝ) + 1)) ≤
      2 * fs_Leje A K b * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) := by
    have h1 : (0:ℝ) ≤ 1 / (n:ℝ) := by positivity
    have e : fs_Leje A K b / ((m:ℝ) + 1) = fs_Leje A K b * (1 / ((m:ℝ) + 1)) := by ring
    rw [e]
    nlinarith [mul_nonneg hL h1]
  by_cases hjn : j < n
  · exact (fs_fila hP h3 h6 h7 hD' hb0 hb1 hn ht hjn).trans (add_le_add_left hm _)
  · exact (fs_columna hP h3 h6 h7 hD' hb0 hb1 hn ht (by omega) hj2).trans (add_le_add_left hm _)

/-- R9. Residuo de las semillas en las oblicuas vivas, vacante incluida, condicionado a R3, R6 y
R7. -/
theorem residuoOblicuasCond (h3 : LeySemillaProducto) (h6 : LeyRiemannDiscrepancia)
    (h7 : LeyTramoIntegral) : LeyResiduoOblicuas := by
  intro hP b hb0 hb1
  obtain ⟨A, K, hD⟩ := fs_datos hP
  have hD' : fs_Datos A K := hD
  obtain ⟨hA, hK, hb₀, -, -⟩ := hD
  have hL : 0 ≤ fs_Lobl A K b := by unfold fs_Lobl; positivity
  refine ⟨perfilFisico.b₀ * A / b * A * 1 * 1, 2 * fs_Lobl A K b, by positivity, by positivity, ?_⟩
  intro m n t π z hn ht _ j hj hj2
  have hm : 2 * (fs_Lobl A K b / ((m:ℝ) + 1)) ≤
      2 * fs_Lobl A K b * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) := by
    have h1 : (0:ℝ) ≤ 1 / (n:ℝ) := by positivity
    have e : fs_Lobl A K b / ((m:ℝ) + 1) = fs_Lobl A K b * (1 / ((m:ℝ) + 1)) := by ring
    rw [e]
    nlinarith [mul_nonneg hL h1]
  exact (fs_oblicua hP h3 h6 h7 hD' hb0 hb1 hn ht hj hj2).trans (add_le_add_left hm _)

/-- R10. Residuo uniforme con el desvío total: R8 y R9 con `activaTC` ≤ `totalTC`. -/
theorem residuoReferenciaCond (h3 : LeySemillaProducto) (h6 : LeyRiemannDiscrepancia)
    (h7 : LeyTramoIntegral) : LeyResiduoReferencia := by
  intro hP b hb0 hb1
  obtain ⟨K₁, K₂, hK₁, hK₂, hE⟩ := residuoEjesCond h3 h6 h7 hP b hb0 hb1
  obtain ⟨K₁', K₂', hK₁', hK₂', hO⟩ := residuoOblicuasCond h3 h6 h7 hP b hb0 hb1
  refine ⟨max K₁ K₁', max K₂ K₂', le_max_of_le_left hK₁, le_max_of_le_left hK₂, ?_⟩
  intro m n t π z hn ht hz j hj
  have hτ := fdl_activaTotal (Dfis m n) (fs_vivasLineas hj) hj
  have hτ0 := fe_totalNoNeg (Dfis m n) π t z
  have hmn : (0:ℝ) ≤ 1 / ((m:ℝ) + 1) + 1 / (n:ℝ) := by positivity
  by_cases hj2 : j < 2*n
  · refine (hE m n t π z hn ht hz j hj hj2).trans ?_
    have h1 : K₁ * activaTC (Dfis m n) π t z j ≤ max K₁ K₁' * totalTC (Dfis m n) π t z :=
      (mul_le_mul_of_nonneg_left hτ hK₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0)
    have h2 : K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) ≤ max K₂ K₂' * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hmn
    linarith
  · refine (hO m n t π z hn ht hz j hj (by omega)).trans ?_
    have h1 : K₁' * activaTC (Dfis m n) π t z j ≤ max K₁ K₁' * totalTC (Dfis m n) π t z :=
      (mul_le_mul_of_nonneg_left hτ hK₁').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0)
    have h2 : K₂' * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) ≤ max K₂ K₂' * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hmn
    linarith

end
end ReinasFila.Fisico
