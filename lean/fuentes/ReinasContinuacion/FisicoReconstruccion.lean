import ReinasContinuacion.B3Meta
import ReinasContinuacion.FisicoPuntos
import ReinasContinuacion.FisicoEnsamblaje
import ReinasContinuacion.FisicoMalla
import ReinasTrayecto.Ejes
import ReinasTrayecto.Soporte
import ReinasTrayecto.Corte
import ReinasMascara.Bethe

/-!
# Ensamblajes E1′, E3 y E4

Pruebas de las tres leyes de ensamblaje de `B3Meta`. Son incondicionales: sus antecedentes ya
son las piezas que usan.

* E1′. `cuantitativaDesdePiezas : LeyCuantitativaDesdePiezas`. En cada máscara del doble radio
  las semillas `semillaRef` tienen residuo δR ≤ K₁Δ + K₂(1/(m+1) + 1/n) (R10). Las respuestas en
  cero quedan a ε de los márgenes y tienen brecha axial γ₀ (G6, G7); de ahí la brecha completa
  (G10), la coercividad (N0) y la inversa local con filas ≤ K (N1). El enlace (N2, N3) y la
  contracción (N4) dan el punto de Bethe a distancia logarítmica ≤ A(Δ + 1/(m+1) + 1/n) de las
  semillas (`fq_nucleo`). Constantes: M = 2e·Y₀ e ι = c/e, con Y₀ = b₀Ā² y Ā, c las cotas del
  perfil (R1); para cada corte, A = 8K(K₁ + K₂ + 24Y₀/b) + 12e·Y₀/b.
* E3. `reconstruccionDesdeCuantitativa : LeyReconstruccionDesdeCuantitativa`. B3 con γ = γ₀:
  `pos`, `eq` y `bethe` por `bethePerfil`, `dif` y `vac` por E1, `control` por la rama
  `PorPatrones` de G6.
* E4. `vacanciasDesdeCuantitativa : LeyVacanciasDesdeCuantitativa`. P4 con A' = 8A: en cada
  oblicua viva |q{j} − u/U(x)| ≤ 2λ, con λ = A(Δ + 1/(m+1) + 1/n), y hay a lo sumo 4n.

Reutiliza `puntoUnico`, `puntoElegido`, `bethePerfil`, `fp_pesoEnumera`, `fp_sumaFiltro` y
`fp_simetrica` (FisicoPuntos), `fe_totalNoNeg` (FisicoEnsamblaje), `fm_centro` (FisicoMalla) y,
de la biblioteca, `corte`, `cruces`, `choquesMascara`, `agrupaEjes`, `soporte`, `memAtomo`,
`original`, `celda`, `reduce_mem`, `caben`, `seis`, `dosEjes`, `formaEjes`, `dosFamilias`,
`oblicua` y `soloEje`.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Auxiliares de la máscara -/

/-- Átomo de una vacante: su índice tiene una sola línea. -/
theorem fq_cardUno {n : ℕ} {L : Finset ℕ} {a : Ind n L} {j : ℕ}
    (he : enumera (atomos n L) a = {j}) : (inc n L a).card = 1 := by
  have h := original n L a
  rw [he] at h
  have hc := congrArg card h
  rwa [card_image_of_injective _ (enum_iny L), card_singleton] at hc

/-- Cada línea oblicua viva tiene su átomo vacante. -/
theorem fq_atomoVac {n : ℕ} {L : Finset ℕ} {j : ℕ} (hj : j ∈ L) (hj2 : 2*n ≤ j) (hj6 : j < 6*n) :
    ∃ a : Ind n L, enumera (atomos n L) a = {j} :=
  enum_ex (memAtomo.mpr ⟨singleton_subset_iff.mpr hj, .inr ⟨j, hj2, hj6, rfl⟩⟩)

/-- Los átomos son casillas (cuatro líneas) o vacantes de una oblicua (una línea). -/
theorem fq_tipo (n : ℕ) (L : Finset ℕ) (a : Ind n L) :
    ((inc n L a).card = 4 ∧ ∃ i c : Fin n, enumera (atomos n L) a = cuatro i c ∧ cuatro i c ⊆ L) ∨
    ((inc n L a).card = 1 ∧ ∃ j, enumera (atomos n L) a = {j} ∧ j ∈ L ∧ 2*n ≤ j ∧ j < 6*n) := by
  have hm := memAtomo.mp (enum_mem (atomos n L) a)
  rcases hm.2 with ⟨i, c, he⟩ | ⟨j, hj, hj', he⟩
  · exact .inl ⟨(soporte n L a).2.2.mpr ⟨i, c, he⟩, i, c, he, he ▸ hm.1⟩
  · exact .inr ⟨fq_cardUno he, j, he, hm.1 (he ▸ mem_singleton_self j), hj, hj'⟩

/-- Suma de las semillas sobre los átomos de una línea, leída en los índices. -/
theorem fq_sumaSemilla (n : ℕ) (L : Finset ℕ) (x : ℝ) (j : Fin L.card) :
    ∑ a ∈ univ.filter (fun a => j ∈ inc n L a), semillaRef n L x a =
      ∑ S ∈ (atomos n L).filter (fun S => enumera L j ∈ S), semillaPeso n L x S := by
  rw [fp_sumaFiltro]
  have e : univ.filter (fun a => enumera L j ∈ enumera (atomos n L) a) =
      univ.filter (fun a => j ∈ inc n L a) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, reduce_mem]
  rw [e]
  refine sum_congr rfl fun a _ => ?_
  unfold semillaPeso
  rw [fp_pesoEnumera]

/-! ## Vacancias del perfil -/

/-- Con P1 las vacancias recortadas son las del perfil, en [c, 1]. -/
theorem fq_perfilVac (hP : LeyPerfilUno) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ y, c ≤ vacDif y ∧ vacDif y ≤ 1 ∧ c ≤ vacSum y ∧ vacSum y ≤ 1 := by
  have hP' : ∃ f, EsPerfilUno f := hP
  have e : perfilFisico = hP'.choose := by unfold perfilFisico; rw [dif_pos hP']
  obtain ⟨-, c, hc, hpos⟩ := hP'.choose_spec.positivo
  have hv := hP'.choose_spec.vacUno
  have hc1 : c ≤ 1 := (hpos 0).2.2.1.trans (hv 0).1
  refine ⟨c, hc, hc1, fun y => ?_⟩
  have h1 := hpos y
  have h2 := hv y
  have hr1 : (0:ℝ) ≤ hP'.choose.resta y := hc.le.trans h1.2.2.1
  have hs1 : (0:ℝ) ≤ hP'.choose.suma y := hc.le.trans h1.2.2.2
  unfold vacDif vacSum recorteUnidad
  rw [e, min_eq_right h2.1, min_eq_right h2.2, max_eq_right hr1, max_eq_right hs1]
  exact ⟨h1.2.2.1, h2.1, h1.2.2.2, h2.2⟩

/-- La vacancia escalada u/(u + x(1−u)) queda en [c, 1]. -/
theorem fq_vacRef {c u x : ℝ} (hc : 0 < c) (hu : c ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : c ≤ u / (u + x * (1 - u)) ∧ u / (u + x * (1 - u)) ≤ 1 := by
  have hD : u ≤ u + x * (1 - u) := by nlinarith
  have hD1 : u + x * (1 - u) ≤ 1 := by nlinarith
  have hD0 : 0 < u + x * (1 - u) := by linarith
  refine ⟨?_, (div_le_one hD0).mpr hD⟩
  rw [le_div_iff₀ hD0]
  nlinarith

/-- Semilla de la vacante {j}: exp de su potencial, que es log(u/U(x)). -/
theorem fq_semillaVac {n : ℕ} {L : Finset ℕ} {x : ℝ} {a : Ind n L} {j : ℕ}
    (he : enumera (atomos n L) a = {j}) (hj : 2*n ≤ j) (hv : 0 < vacRef n j x) :
    semillaRef n L x a = vacRef n j x := by
  show Real.exp (∑ k ∈ inc n L a, potRef n x (enumera L k)) = vacRef n j x
  have e : ∑ k ∈ inc n L a, potRef n x (enumera L k) =
      ∑ l ∈ (inc n L a).image (enumera L), potRef n x l :=
    (sum_image (fun u _ v _ h => enum_iny L h)).symm
  rw [e, original, he, sum_singleton]
  unfold potRef
  rw [if_neg (by omega), if_neg (by omega), Real.exp_log hv]

/-- Con P1 la semilla de cada vacante viva es u/U(x) ∈ [c, 1]. -/
theorem fq_vacSemilla (hP : LeyPerfilUno) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ {n : ℕ} {L : Finset ℕ} {x : ℝ} {a : Ind n L} {j : ℕ}, 0 ≤ x → x ≤ 1 →
      enumera (atomos n L) a = {j} → 2*n ≤ j →
      semillaRef n L x a = vacRef n j x ∧ c ≤ vacRef n j x ∧ vacRef n j x ≤ 1 := by
  obtain ⟨c, hc, hc1, hv⟩ := fq_perfilVac hP
  refine ⟨c, hc, hc1, fun {n L x a j} hx hx1 he hj => ?_⟩
  have hu : c ≤ vacLinea n j ∧ vacLinea n j ≤ 1 := by
    unfold vacLinea
    split_ifs
    · exact ⟨(hv _).1, (hv _).2.1⟩
    · exact ⟨(hv _).2.2.1, (hv _).2.2.2⟩
  have hr := fq_vacRef hc hu.1 hu.2 hx hx1
  exact ⟨fq_semillaVac he hj (hc.trans_le hr.1), hr.1, hr.2⟩

/-! ## Desigualdades reales -/

/-- Cola en n: si X ≥ A/ε, entonces A/X ≤ ε. -/
theorem fq_cola {A ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) (h : A / ε ≤ X) : A / X ≤ ε := by
  rw [div_le_iff₀ hX]
  rw [div_le_iff₀ hε] at h
  linarith

/-- Si |log(q/y)| ≤ λ ≤ 1, con q, y > 0 e y ≤ 1, entonces |q − y| ≤ 2λ. -/
theorem fq_cercaAbs {q y l : ℝ} (hq : 0 < q) (hy : 0 < y) (hy1 : y ≤ 1)
    (hl : |Real.log (q / y)| ≤ l) (hl1 : l ≤ 1) : |q - y| ≤ 2 * l := by
  have hs : |Real.log (q / y)| ≤ 1 := hl.trans hl1
  have e : q - y = y * (Real.exp (Real.log (q / y)) - 1) := by
    rw [Real.exp_log (div_pos hq hy)]
    field_simp
  rw [e, abs_mul, abs_of_pos hy]
  have h2 := Real.abs_exp_sub_one_le hs
  calc y * |Real.exp (Real.log (q / y)) - 1| ≤ 1 * (2 * |Real.log (q / y)|) :=
        mul_le_mul hy1 h2 (abs_nonneg _) zero_le_one
    _ ≤ 2 * l := by linarith

/-! ## E3. B3 desde la reconstrucción cuantitativa -/

/-- El punto elegido es el dado (U1 y U2). -/
theorem fq_elegido {n : ℕ} {L : Finset ℕ} {q : Ind n L → ℝ} (hq : EsPunto n L 1 q) :
    masaBethe n L = pesoAtomos n L q := by
  unfold masaBethe
  rw [puntoUnico (puntoElegido ⟨q, hq⟩) hq]

/-- E3. B3 desde E1 y G6: γ = γ₀ y ρ₀ ≤ ε₀/(4A+1); `pos`, `eq` y `bethe` por `bethePerfil`,
`dif` y `vac` por E1 y `control` por G6, rama `PorPatrones`. -/
theorem reconstruccionDesdeCuantitativa : LeyReconstruccionDesdeCuantitativa := by
  intro hP hE hG
  obtain ⟨M, ι, hM, hι, hE⟩ := hE
  obtain ⟨γ₀, hγ₀, hγ₁, hG⟩ := hG hP
  refine ⟨M, ι, γ₀, hM, hι, hγ₀, hγ₁, ?_⟩
  intro b hb hb1
  obtain ⟨A, ρ₁, hA, hρ₁, m₁, hE⟩ := hE b hb hb1
  obtain ⟨ρ₂, ε₀, hρ₂, hε₀, m₂, hG⟩ := hG b hb hb1
  refine ⟨min (min ρ₁ ρ₂) (ε₀ / (4 * A + 1)), by positivity, ?_⟩
  intro ρ hρ hρ'
  refine ⟨max (max m₁ m₂) ⌈4 * A / ε₀⌉₊, ?_⟩
  intro m hm
  obtain ⟨N₁, hN₁⟩ := hE m ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
  obtain ⟨N₂, hN₂⟩ := hG m ((le_max_right _ _).trans ((le_max_left _ _).trans hm))
  refine ⟨max (max N₁ N₂) ⌈4 * A / ε₀⌉₊, ?_⟩
  intro n hn hn0 π t ht z hz hΔ
  have hρ1 : ρ ≤ ρ₁ := hρ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ2 : ρ ≤ ρ₂ := hρ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ3 : ρ ≤ ε₀ / (4 * A + 1) := hρ'.trans (min_le_right _ _)
  have hΔ0 := fe_totalNoNeg (Dfis m n) π t z
  obtain ⟨q, hq, hlog, hdif, hvac⟩ := hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    hn0 π t ht z hz (by linarith only [hΔ, hρ1])
  have he := fq_elegido hq
  -- la cota logarítmica es ≤ ε₀
  have hsmall : A * (totalTC (Dfis m n) π t z + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) ≤ ε₀ := by
    have h1 : A * totalTC (Dfis m n) π t z ≤ ε₀ / 2 := by
      have h4 : A * (2 * (ε₀ / (4 * A + 1))) ≤ ε₀ / 2 := by
        rw [show A * (2 * (ε₀ / (4 * A + 1))) = ε₀ * (2 * A / (4 * A + 1)) by ring]
        have : 2 * A / (4 * A + 1) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith only []
        calc ε₀ * (2 * A / (4 * A + 1)) ≤ ε₀ * (1 / 2) := mul_le_mul_of_nonneg_left this hε₀.le
          _ = ε₀ / 2 := by ring
      calc A * totalTC (Dfis m n) π t z ≤ A * (2 * (ε₀ / (4 * A + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith only [hΔ, hρ3]) hA
        _ ≤ ε₀ / 2 := h4
    have hm' : (⌈4 * A / ε₀⌉₊ : ℝ) ≤ (m:ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hm
    have hn' : (⌈4 * A / ε₀⌉₊ : ℝ) ≤ (n:ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hn
    have hc := Nat.le_ceil (4 * A / ε₀)
    have h2 : A / ((m:ℝ) + 1) ≤ ε₀ / 4 :=
      fq_cola (by positivity) (by positivity) (by
        rw [show A / (ε₀ / 4) = 4 * A / ε₀ by ring]
        linarith only [hc, hm'])
    have h3 : A / (n:ℝ) ≤ ε₀ / 4 :=
      fq_cola (by positivity) (by exact_mod_cast hn0) (by
        rw [show A / (ε₀ / 4) = 4 * A / ε₀ by ring]
        linarith only [hc, hn'])
    rw [mul_add, mul_add, mul_one_div, mul_one_div]
    linarith only [h1, h2, h3]
  obtain ⟨hpos, heq, hbethe⟩ := bethePerfil ⟨q, hq⟩
  refine ⟨hpos, heq, ?_, ?_, hbethe, ?_⟩
  · intro i c hic
    obtain ⟨a, ha⟩ := enum_ex ((ReinasTrayecto.celda i c).mpr hic)
    rw [he, ← ha, fp_pesoEnumera]
    exact hdif a ((soporte n (vivas π t z) a).2.2.mpr ⟨i, c, ha⟩)
  · intro j hj hj2
    obtain ⟨a, ha⟩ := fq_atomoVac hj hj2 (mem_range.mp (caben π t z hj))
    rw [he, ← ha, fp_pesoEnumera]
    exact hvac a (fq_cardUno ha)
  · intro R G hRG
    right
    refine hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) hn0 π t ht z hz
      (by linarith only [hΔ, hρ2]) (masaBethe n (vivas π t z)) ?_ R G hRG
    intro i c hic
    obtain ⟨a, ha⟩ := enum_ex ((ReinasTrayecto.celda i c).mpr hic)
    rw [he, ← ha, fp_pesoEnumera]
    unfold semillaPeso
    rw [fp_pesoEnumera]
    exact ⟨hq.pos a, (hlog a).trans hsmall⟩

/-! ## E4. P4 desde la reconstrucción cuantitativa -/

/-- Hay a lo sumo 4n oblicuas vivas. -/
theorem fq_oblicuasCard {n t : ℕ} (π : OrdenFila n) (z : Posicion n) :
    ((vivas π t z).filter (fun j => 2*n ≤ j)).card ≤ 4 * n := by
  have hs : (vivas π t z).filter (fun j => 2*n ≤ j) ⊆ Ico (2*n) (6*n) := by
    intro j hj
    rw [mem_filter] at hj
    have := mem_range.mp (caben π t z hj.1)
    rw [mem_Ico]
    exact ⟨hj.2, this⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ico]
  omega

/-- E4. P4 desde E1: en cada oblicua viva |q{j} − u/U(x)| ≤ 2λ con λ = A(Δ + 1/(m+1) + 1/n) ≤ 1,
hay a lo sumo 4n oblicuas y A' = 8A. -/
theorem vacanciasDesdeCuantitativa : LeyVacanciasDesdeCuantitativa := by
  intro hP hE b hb hb1
  obtain ⟨cv, hcv, hcv1, hsv⟩ := fq_vacSemilla hP
  obtain ⟨M, ι, hM, hι, hE⟩ := hE
  obtain ⟨A, ρ₁, hA, hρ₁, m₁, hE⟩ := hE b hb hb1
  refine ⟨8 * A, min ρ₁ (1 / (4 * A + 4)), by positivity, by positivity, ?_⟩
  intro ρ hρ hρ' ε hε
  refine ⟨max m₁ ⌈16 * A / ε + 4 * A⌉₊, ?_⟩
  intro m hm
  obtain ⟨N₁, hN₁⟩ := hE m ((le_max_left _ _).trans hm)
  refine ⟨max N₁ ⌈16 * A / ε + 4 * A⌉₊, ?_⟩
  intro n hn hn0 π t ht z hz hΔ
  have hρ1 : ρ ≤ ρ₁ := hρ'.trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / (4 * A + 4) := hρ'.trans (min_le_right _ _)
  have hΔ0 := fe_totalNoNeg (Dfis m n) π t z
  obtain ⟨q, hq, hlog, -, -⟩ := hN₁ n ((le_max_left _ _).trans hn) hn0 π t ht z hz
    (by linarith only [hΔ, hρ1, hρ₁])
  set Δ := totalTC (Dfis m n) π t z with hΔdef
  set l := A * (Δ + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) with hl
  have he := fq_elegido hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  -- cotas de las colas
  have hc := Nat.le_ceil (16 * A / ε + 4 * A)
  have hm' : (⌈16 * A / ε + 4 * A⌉₊ : ℝ) ≤ (m:ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hm
  have hnn : (⌈16 * A / ε + 4 * A⌉₊ : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hn
  have h16 : 0 ≤ 16 * A / ε := by positivity
  have hmA : A / ((m:ℝ) + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hc, hm', h16]
  have hnA : A / (n:ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hn']; linarith only [hc, hnn, h16]
  have hmε : A / ((m:ℝ) + 1) ≤ ε / 16 :=
    fq_cola (by positivity) (by positivity) (by
      rw [show A / (ε / 16) = 16 * A / ε by ring]; linarith only [hc, hm', hA])
  have hnε : A / (n:ℝ) ≤ ε / 16 :=
    fq_cola (by positivity) hn' (by
      rw [show A / (ε / 16) = 16 * A / ε by ring]; linarith only [hc, hnn, hA])
  have hAΔ : A * Δ ≤ 1 / 4 := by
    have : A * (1 / (4 * A + 4)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith only []
    calc A * Δ ≤ A * (1 / (4 * A + 4)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hΔ, hρ2]) hA
      _ ≤ 1 / 4 := this
  have hl1 : l ≤ 1 := by
    rw [hl, mul_add, mul_add, mul_one_div, mul_one_div]; linarith only [hAΔ, hmA, hnA]
  have hx0 : 0 ≤ fraccion n t := by unfold fraccion; positivity
  have hx1 : fraccion n t ≤ 1 := by
    unfold fraccion
    rw [div_le_one hn']
    exact_mod_cast Nat.sub_le n t
  -- cada oblicua viva aporta a lo sumo 2λ
  have hterm : ∀ j ∈ (vivas π t z).filter (fun j => 2*n ≤ j),
      |masaBethe n (vivas π t z) {j} - vacRef n j (fraccion n t)| ≤ 2 * l := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨a, ha⟩ := fq_atomoVac hj.1 hj.2 (mem_range.mp (caben π t z hj.1))
    obtain ⟨hs, hv, hv1⟩ := hsv hx0 hx1 ha hj.2
    rw [he, ← ha, fp_pesoEnumera, ← hs]
    exact fq_cercaAbs (hq.pos a) (by rw [hs]; linarith only [hv, hcv]) (by rw [hs]; exact hv1)
      (hlog a) hl1
  unfold errorVacancias
  rw [div_le_iff₀ hn']
  have hsum := sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : (((vivas π t z).filter (fun j => 2*n ≤ j)).card : ℝ) ≤ 4 * n := by
    exact_mod_cast fq_oblicuasCard (t := t) π z
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have h8 : 8 * l ≤ 8 * A * Δ + ε := by
    have e : l = A * Δ + A / ((m:ℝ) + 1) + A / (n:ℝ) := by rw [hl]; ring
    rw [e]; linarith only [hmε, hnε]
  calc ∑ j ∈ (vivas π t z).filter (fun j => 2*n ≤ j),
        |masaBethe n (vivas π t z) {j} - vacRef n j (fraccion n t)|
      ≤ (((vivas π t z).filter (fun j => 2*n ≤ j)).card : ℝ) * (2 * l) := hsum
    _ ≤ (4 * n) * (2 * l) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 8 * l * n := by ring
    _ ≤ (8 * A * Δ + ε) * n := mul_le_mul_of_nonneg_right h8 hn'.le

/-! ## Hechos de la máscara para la contracción -/

/-- Las lecturas de `polar` se anulan en todos los átomos: +1 de la fila y −1 de la columna. -/
theorem fq_nula (n : ℕ) (L : Finset ℕ) (a : Ind n L) :
    ReinasMascara.lectura (inc n L) (polar n L) a = 0 := by
  unfold ReinasMascara.lectura
  have e : ∑ j ∈ inc n L a, polar n L j = ∑ k ∈ (inc n L a).image (enumera L),
      (if k < n then (1:ℝ) else if k < 2*n then -1 else 0) :=
    (sum_image (f := fun k => if k < n then (1:ℝ) else if k < 2*n then -1 else 0)
      (fun u _ v _ h => enum_iny L h)).symm
  rw [e, original]
  rcases (memAtomo.mp (enum_mem (atomos n L) a)).2 with ⟨u, v, he⟩ | ⟨k, hk, -, he⟩
  · rw [he]
    have h₁ : u.val ∉ ({n+v.val, 2*n + (ReinasEnergia.idD u v).val,
        4*n + (ReinasEnergia.idA u v).val} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h₂ : n+v.val ∉ ({2*n + (ReinasEnergia.idD u v).val,
        4*n + (ReinasEnergia.idA u v).val} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h₃ : 2*n + (ReinasEnergia.idD u v).val ∉
        ({4*n + (ReinasEnergia.idA u v).val} : Finset ℕ) := by
      simp only [mem_singleton]; omega
    have g1 : ¬ (n + v.val < n) := by omega
    have g2 : n + v.val < 2*n := by omega
    have g3 : ¬ (2*n + (ReinasEnergia.idD u v).val < n) := by omega
    have g4 : ¬ (2*n + (ReinasEnergia.idD u v).val < 2*n) := by omega
    have g5 : ¬ (4*n + (ReinasEnergia.idA u v).val < n) := by omega
    have g6 : ¬ (4*n + (ReinasEnergia.idA u v).val < 2*n) := by omega
    rw [cuatro, sum_insert h₁, sum_insert h₂, sum_insert h₃, sum_singleton]
    simp only [u.isLt, g1, g2, g3, g4, g5, g6, ↓reduceIte]
    norm_num
  · rw [he, sum_singleton]
    have g1 : ¬ (k < n) := by omega
    have g2 : ¬ (k < 2*n) := by omega
    simp only [g1, g2, ↓reduceIte]

/-- Dos átomos distintos comparten a lo sumo una línea (`choquesMascara`). -/
theorem fq_unica (n : ℕ) (L : Finset ℕ) (a b : Ind n L) (h : a ≠ b) :
    ((inc n L a) ∩ (inc n L b)).card ≤ 1 := by
  have h2 : ∀ i, (inc n L i).card ≤ 1 ∨
      ∃ u v : Fin n, (inc n L i).image (enumera L) = cuatro u v := by
    intro i
    rw [original]
    rcases (soporte n L i).2.1 with h1 | h4
    · exact .inl (by omega)
    · exact .inr ((soporte n L i).2.2.mp h4)
  have h3 : ∀ i j, ∀ u v : Fin n, (inc n L i).image (enumera L) = cuatro u v →
      (inc n L j).image (enumera L) = cuatro u v → i = j := by
    intro i j u v ei ej
    rw [original] at ei ej
    exact enum_iny _ (ei.trans ej.symm)
  exact choquesMascara (enum_iny L) h2 h3 a b h

/-- Sumas de una función de `polar` que se anula en 0: las n − t filas libres valen 1 y las
n − t columnas libres −1 (ejes de `padreReal`). -/
theorem fq_sumaPolar {n t : ℕ} {π : OrdenFila n} {z : Posicion n} (ht : t ≤ n)
    (hz : ParcialLegal π t z) (f : ℝ → ℝ) (h0 : f 0 = 0) :
    ∑ j, f (polar n (vivas π t z) j) = ((n - t : ℕ) : ℝ) * (f 1 + f (-1)) := by
  obtain ⟨R, G, hRG⟩ := dosEjes ht hz
  obtain ⟨F, H, hF, hH⟩ := formaEjes hRG
  change ∀ i, enumera (vivas π t z) (F i) = (R i).val at hF
  change ∀ i, enumera (vivas π t z) (H i) = n + (G i).val at hH
  have hFi : Function.Injective F := by
    intro i j e
    apply hRG.1
    apply Fin.ext
    rw [← hF, ← hF, e]
  have hHi : Function.Injective H := by
    intro i j e
    apply hRG.2.1
    apply Fin.ext
    have hh := congrArg (enumera (vivas π t z)) e
    rw [hH, hH] at hh
    exact Nat.add_left_cancel hh
  have hd : Disjoint (univ.image F) (univ.image H) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, he⟩ := mem_image.mp hy
    have hh := congrArg (enumera (vivas π t z)) he
    rw [hH, hF] at hh
    omega
  have hs : (oblicuas n (vivas π t z))ᶜ = univ.image F ∪ univ.image H := by
    ext j
    rw [soloEje, mem_union, mem_image, mem_image]
    have hj := dosFamilias hRG (enumera (vivas π t z) j)
    rw [and_iff_right (enum_mem (vivas π t z) j)] at hj
    rw [hj]
    exact or_congr
      ⟨fun ⟨i, e⟩ => ⟨i, mem_univ _, enum_iny _ ((hF i).trans e)⟩,
       fun ⟨i, _, e⟩ => ⟨i, by rw [← hF, e]⟩⟩
      ⟨fun ⟨i, e⟩ => ⟨i, mem_univ _, enum_iny _ ((hH i).trans e)⟩,
       fun ⟨i, _, e⟩ => ⟨i, by rw [← hH, e]⟩⟩
  have h1 : ∀ i, polar n (vivas π t z) (F i) = 1 := fun i => by
    rw [polar, hF, if_pos (R i).isLt]
  have h2 : ∀ i, polar n (vivas π t z) (H i) = -1 := fun i => by
    rw [polar, hH, if_neg (by omega), if_pos (by omega)]
  rw [agrupaEjes hFi hHi hd hs (fun j => f (polar n (vivas π t z) j)) (fun j hj => by
    show f (polar n (vivas π t z) j) = 0
    have hj' := oblicua.mp hj
    rw [polar, if_neg (by omega), if_neg (by omega), h0])]
  simp only [h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem fq_polarSuma {n t : ℕ} {π : OrdenFila n} {z : Posicion n} (ht : t ≤ n)
    (hz : ParcialLegal π t z) : ∑ j, polar n (vivas π t z) j = 0 := by
  rw [fq_sumaPolar ht hz (fun x => x) rfl]
  ring

theorem fq_polarCuad {n t : ℕ} {π : OrdenFila n} {z : Posicion n} (ht : t ≤ n)
    (hz : ParcialLegal π t z) : ∑ j, polar n (vivas π t z) j ^ 2 = 2 * ((n - t : ℕ) : ℝ) := by
  rw [fq_sumaPolar ht hz (fun x => x ^ 2) (by norm_num)]
  ring

theorem fq_polarAbs {n t : ℕ} {π : OrdenFila n} {z : Posicion n} (ht : t ≤ n)
    (hz : ParcialLegal π t z) : ∑ j, |polar n (vivas π t z) j| = 2 * ((n - t : ℕ) : ℝ) := by
  rw [fq_sumaPolar ht hz (fun x => |x|) (by norm_num)]
  simp only [abs_neg, abs_one]
  ring

theorem fq_polarVal (n : ℕ) (L : Finset ℕ) (j : Fin L.card) :
    |polar n L j| ≤ 1 ∧ |polar n L j| = polar n L j ^ 2 := by
  unfold polar
  split_ifs <;> norm_num

/-- Suma de una fila de `cruce`: cada átomo de la línea i cuenta |a| ≤ 4 veces. -/
theorem fq_cruceSuma {r s : ℕ} (a : Fin s → Finset (Fin r)) (d : Fin s → ℝ) (hd : ∀ k, 0 ≤ d k)
    (h4 : ∀ k, (a k).card ≤ 4) (i : Fin r) :
    ∑ j, ReinasMascara.cruce a univ d i j ≤ 4 * ReinasMascara.margen a univ d i := by
  unfold ReinasMascara.cruce ReinasMascara.margen
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hi : i ∈ a k
  · simp only [hi, true_and, ↓reduceIte]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : (univ.filter (fun j => j ∈ a k)).card ≤ 4 :=
      (card_le_card (fun j hj => (mem_filter.mp hj).2)).trans (h4 k)
    have hc' : ((univ.filter (fun j => j ∈ a k)).card : ℝ) ≤ 4 := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' (hd k)
  · simp only [hi, false_and, ↓reduceIte, sum_const_zero, mul_zero, le_refl]

/-! ## Desigualdades de la raíz de Bethe y de las sumas -/

/-- Casilla con semilla y ∈ (0, 1/16], t = raizBethe y y d = t(1−t)/(1−4t): y ≤ t ≤ 2y,
t(1−t)³ = y, t − y ≤ 12y², t ≤ d, d − t ≤ 24y² y d ≤ 4y. -/
theorem fq_casilla (hN2 : LeyRaizBethe) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1/16) :
    y ≤ raizBethe y ∧ raizBethe y ≤ 2 * y ∧ raizBethe y * (1 - raizBethe y) ^ 3 = y ∧
    raizBethe y - y ≤ 12 * y ^ 2 ∧
    raizBethe y ≤ raizBethe y * (1 - raizBethe y) / (1 - 4 * raizBethe y) ∧
    raizBethe y * (1 - raizBethe y) / (1 - 4 * raizBethe y) - raizBethe y ≤ 24 * y ^ 2 ∧
    raizBethe y * (1 - raizBethe y) / (1 - 4 * raizBethe y) ≤ 4 * y := by
  obtain ⟨hy1, hy2⟩ := hN2.2.2.1 y h0.le h1
  obtain ⟨ht0, -, hte⟩ := hN2.1 y h0.le (by linarith)
  set t := raizBethe y with htdef
  have h4 : 0 < 1 - 4 * t := by linarith
  have h8 : 0 ≤ 1 - 8 * t := by linarith
  have htt : t * t ≤ 4 * (y * y) := by
    have h := mul_le_mul hy2 hy2 ht0 (by linarith only [h0])
    linarith only [h]
  have hd : t ≤ t * (1 - t) / (1 - 4 * t) := by
    rw [le_div_iff₀ h4]; linarith only [sq_nonneg t]
  have hd2 : t * (1 - t) / (1 - 4 * t) ≤ t + 6 * t ^ 2 := by
    rw [div_le_iff₀ h4]; linarith only [mul_nonneg (sq_nonneg t) h8]
  have hty : t - y ≤ 12 * y ^ 2 := by
    have e : t - y = 3 * t ^ 2 - t ^ 3 * (3 - t) := by rw [← hte]; ring
    have : 0 ≤ t ^ 3 * (3 - t) := mul_nonneg (pow_nonneg ht0 3) (by linarith only [hy2, h1])
    linarith only [e, this, htt]
  refine ⟨hy1, hy2, hte, hty, hd, by linarith only [hd2, htt], ?_⟩
  have hyy : y * y ≤ y * (1/16) := mul_le_mul_of_nonneg_left h1 h0.le
  linarith only [hd2, htt, hyy, hy2, h0]

/-- Si y ≤ q y q − y ≤ C y², entonces 0 ≤ log(q/y) ≤ C y. -/
theorem fq_logCota {y q C : ℝ} (hy : 0 < y) (hq : y ≤ q) (hC : q - y ≤ C * y ^ 2) :
    0 ≤ Real.log (q / y) ∧ Real.log (q / y) ≤ C * y := by
  have h1 : 1 ≤ q / y := by rw [le_div_iff₀ hy]; linarith
  refine ⟨Real.log_nonneg h1, ?_⟩
  have h2 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h1)
  have h3 : q / y - 1 = (q - y) / y := by rw [sub_div, div_self hy.ne']
  have h4 : (q - y) / y ≤ C * y := by
    rw [div_le_iff₀ hy]; linarith only [hC]
  linarith only [h2, h3, h4]

/-- Suma de diferencias controladas por pesos de suma ≤ 2. -/
theorem fq_sumaCerca {ι : Type} (s : Finset ι) (f g w : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i - g i ∧ f i - g i ≤ B * w i) (hw : ∑ i ∈ s, w i ≤ 2) (hB : 0 ≤ B) :
    0 ≤ ∑ i ∈ s, f i - ∑ i ∈ s, g i ∧ ∑ i ∈ s, f i - ∑ i ∈ s, g i ≤ 2 * B := by
  have h1 : 0 ≤ ∑ i ∈ s, (f i - g i) := sum_nonneg fun i hi => (h i hi).1
  have h2 : ∑ i ∈ s, (f i - g i) ≤ ∑ i ∈ s, B * w i := sum_le_sum fun i hi => (h i hi).2
  rw [← mul_sum] at h2
  rw [sum_sub_distrib] at h1 h2
  have h3 : B * ∑ i ∈ s, w i ≤ B * 2 := mul_le_mul_of_nonneg_left hw hB
  exact ⟨h1, by linarith⟩

/-- Cota de un producto de cinco factores no negativos. -/
theorem fq_casillaCota {B f g u v F : ℝ} (hB : 0 ≤ B) (hf : 0 ≤ f) (hf1 : f ≤ F) (hg : 0 ≤ g)
    (hg1 : g ≤ F) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    B * f * g * u * v ≤ B * F ^ 2 := by
  have hF : 0 ≤ F := hf.trans hf1
  have h1 : B * f * g ≤ B * F * F :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf1 hB) hg1 hg (mul_nonneg hB hF)
  have h2 : u * v ≤ 1 := by nlinarith
  calc B * f * g * u * v = (B * f * g) * (u * v) := by ring
    _ ≤ (B * F * F) * 1 := mul_le_mul h1 h2 (mul_nonneg hu hv) (by positivity)
    _ = B * F ^ 2 := by ring

/-- Respuesta en cero de una casilla. -/
theorem fq_respCasilla {n : ℕ} {L : Finset ℕ} (y : Ind n L → ℝ) (a : Ind n L)
    (h4 : (inc n L a).card = 4) :
    respuestaMasa n L (fun b => enlace n L y b 0) a =
      raizBethe (y a) * (1 - raizBethe (y a)) / (1 - 4 * raizBethe (y a)) := by
  simp only [respuestaMasa, enlace, if_pos h4, Real.exp_zero, mul_one]

/-! ## Núcleo de E1: brecha, inversa local y contracción en una máscara -/

/-- Construcción en una máscara: con semillas y = exp(lectura w₀), residuo δR, brecha axial γ de
las respuestas y K por encima de la cota de N1, la contracción N4 da un punto de Bethe q con
|log(q/y)| ≤ 8K(δR + 24Y) + 12eY, q ≤ 2eY en las casillas y q ≥ c/e en las vacantes. -/
theorem fq_nucleo (hG10 : LeyBrechaMascara) (hN0 : LeyCoercivaBrecha) (hN1 : LeyInversaLocal)
    (hN2 : LeyRaizBethe) (hN3 : LeyEnlaceMascara) (hN4 : LeyContraccionMascara)
    {n t : ℕ} {π : OrdenFila n} {z : Posicion n} (ht : t < n) (hz : ParcialLegal π t z)
    {c γ ε b Y₀ Y δR K : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 ≤ ε) (hεγ : 8 * ε ≤ γ) (hε1 : ε ≤ 1/4)
    (hb : 0 < b) (hbn : b * n ≤ ((n - t : ℕ) : ℝ)) (hY : 0 ≤ Y)
    (hYn : Y * ((n - t : ℕ) : ℝ) ≤ Y₀) (hY64 : Y ≤ 1/64) (hδR : 0 ≤ δR)
    (hmarg : δR + 72 * Y ≤ ε)
    (hK : 2 + 4*6 + 4*6 * Real.sqrt (36 * (4 * Y₀ + 1) / b) /
      min ((γ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ - 4*ε))) 1 ≤ K)
    (hs1 : 256 * K ^ 2 * 32 * (δR + 24 * Y) ≤ 1) (hs2 : 8 * K * (δR + 24 * Y) ≤ 1) :
    ∀ (y : Ind n (vivas π t z) → ℝ) (w₀ : Fin (vivas π t z).card → ℝ),
      (∀ a, y a = Real.exp (ReinasMascara.lectura (inc n (vivas π t z)) w₀ a)) →
      (∀ a, (inc n (vivas π t z) a).card = 4 → y a ≤ Y) →
      (∀ a, (inc n (vivas π t z) a).card = 1 → c ≤ y a ∧ y a ≤ 1) →
      (∀ j, |∑ a ∈ univ.filter (fun a => j ∈ inc n (vivas π t z) a), y a - 1| ≤ δR) →
      (∀ R G, numerados π t z R G → ReinasMascara.segunda (axialReal (vivas π t z)
        (pesoAtomos n (vivas π t z) (respuestaMasa n (vivas π t z)
          (fun a => enlace n (vivas π t z) y a 0))) R G) γ) →
      ∃ q, EsPunto n (vivas π t z) 1 q ∧
        (∀ a, |Real.log (q a / y a)| ≤ 8 * K * (δR + 24 * Y) + 12 * Real.exp 1 * Y) ∧
        (∀ a, (inc n (vivas π t z) a).card = 4 → q a ≤ 2 * Real.exp 1 * Y) ∧
        (∀ a, (inc n (vivas π t z) a).card = 1 → c / Real.exp 1 ≤ q a) := by
  set L := vivas π t z with hL
  intro y w₀ hy hsq hvac hres hgap
  set p0 : Ind n L → ℝ := fun a => enlace n L y a 0 with hp0def
  set d : Ind n L → ℝ := respuestaMasa n L p0 with hddef
  have hnt : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have hnt1 : (1:ℝ) ≤ ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - t by omega)
  have hypos : ∀ a, 0 < y a := fun a => by rw [hy a]; exact Real.exp_pos _
  have hδR1 : δR ≤ 1 := by linarith only [hmarg, hε1, hY]
  have hδ0 : 0 ≤ δR + 24 * Y := by positivity
  have hcorta : ∀ a, (inc n L a).card ≤ 4 := fun a => by
    rcases (soporte n L a).2.1 with h | h <;> omega
  have triv : ∀ u w B : ℝ, 0 ≤ B → 0 ≤ w → 0 ≤ u - u ∧ u - u ≤ B * w :=
    fun u w B hB hw => by rw [sub_self]; exact ⟨le_rfl, mul_nonneg hB hw⟩
  -- análisis por átomo
  have hat : ∀ a, ((inc n L a).card = 4 ∧ y a ≤ p0 a ∧ p0 a - y a ≤ 12 * Y * y a ∧
      p0 a ≤ d a ∧ d a - p0 a ≤ 24 * Y * y a ∧ d a ≤ 4 * Y) ∨
      ((inc n L a).card = 1 ∧ p0 a = y a ∧ d a = y a) := by
    intro a
    rcases (soporte n L a).2.1 with h1 | h4
    · right
      have hne : (inc n L a).card ≠ 4 := by omega
      have e1 : p0 a = y a := by
        simp only [hp0def, enlace, if_neg hne, Real.exp_zero, mul_one]
      refine ⟨h1, e1, ?_⟩
      simp only [hddef, respuestaMasa, if_neg hne]
      exact e1
    · left
      have hya := hsq a h4
      obtain ⟨c1, -, -, c4, c5, c6, c7⟩ := fq_casilla hN2 (hypos a) (by linarith only [hya, hY64])
      have e1 : p0 a = raizBethe (y a) := by
        simp only [hp0def, enlace, if_pos h4, Real.exp_zero, mul_one]
      have e2 : d a = raizBethe (y a) * (1 - raizBethe (y a)) / (1 - 4 * raizBethe (y a)) := by
        simp only [hddef, respuestaMasa, if_pos h4]
        rw [e1]
      rw [e1, e2]
      have hyy : y a * y a ≤ Y * y a := mul_le_mul_of_nonneg_right hya (hypos a).le
      refine ⟨h4, c1, by linarith only [c4, hyy], c5, by linarith only [c6, hyy],
        by linarith only [c7, hya]⟩
  have hd0 : ∀ a, 0 ≤ d a := fun a => by
    rcases hat a with h | h
    · linarith only [hypos a, h.2.1, h.2.2.2.1]
    · rw [h.2.2]; exact (hypos a).le
  have hy1 : ∀ a, y a ≤ 1 := fun a => by
    rcases hat a with h | h
    · linarith only [hsq a h.1, hY64]
    · exact (hvac a h.1).2
  -- márgenes de las masas en cero y de las respuestas
  have hmarg' : ∀ j, |∑ a ∈ univ.filter (fun a => j ∈ inc n L a), p0 a - 1| ≤ δR + 24 * Y ∧
      |∑ a ∈ univ.filter (fun a => j ∈ inc n L a), d a - 1| ≤ ε := by
    intro j
    have hr := abs_le.mp (hres j)
    have hw : ∑ a ∈ univ.filter (fun a => j ∈ inc n L a), y a ≤ 2 := by
      linarith only [hr.2, hδR1]
    obtain ⟨h1, h2⟩ := fq_sumaCerca (univ.filter (fun a => j ∈ inc n L a)) p0 y y (12 * Y)
      (fun a _ => by
        rcases hat a with h | h
        · exact ⟨sub_nonneg.mpr h.2.1, h.2.2.1⟩
        · rw [h.2.1]; exact triv _ _ _ (by positivity) (hypos a).le) hw (by positivity)
    obtain ⟨h3, h4⟩ := fq_sumaCerca (univ.filter (fun a => j ∈ inc n L a)) d p0 y (24 * Y)
      (fun a _ => by
        rcases hat a with h | h
        · exact ⟨sub_nonneg.mpr h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [h.2.1, h.2.2]; exact triv _ _ _ (by positivity) (hypos a).le) hw (by positivity)
    constructor
    · rw [abs_le]; constructor <;> linarith only [h1, h2, hr.1, hr.2]
    · rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hr.1, hr.2, hmarg, hY]
  have hmd : ∀ j, |ReinasMascara.margen (inc n L) univ d j - 1| ≤ ε := fun j => (hmarg' j).2
  have hvacd : ∀ j ∈ L, 2*n ≤ j → c ≤ pesoAtomos n L d {j} := by
    intro j hj hj2
    obtain ⟨a, ha⟩ := fq_atomoVac hj hj2 (mem_range.mp (caben π t z hj))
    rw [← ha, fp_pesoEnumera]
    have h1 := fq_cardUno ha
    rcases hat a with h | h
    · have := h.1; omega
    · rw [h.2.2]; exact (hvac a h1).1
  -- brecha completa (G10) y coercividad (N0)
  have hγ4 : 0 < γ - 4 * ε := by linarith only [hεγ, hγ, hε]
  have hγb : 0 < (γ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ - 4*ε)) :=
    div_pos (mul_pos hγ4 hc) (by linarith only [hc, hε, hγ4])
  have hbr := hG10 ht hz hc hγ hγ1 hε (by linarith only [hεγ, hγ, hε]) hd0 hmd hvacd hgap
  have hS2 : ∑ k, polar n L k ^ 2 = 2 * ((n - t : ℕ) : ℝ) := fq_polarCuad ht.le hz
  have hSpos : 0 < ∑ k, polar n L k ^ 2 := by rw [hS2]; positivity
  have hSne : (∑ k, polar n L k ^ 2) ≠ 0 := hSpos.ne'
  have hsim : ∑ k, polar n L k = 0 := fq_polarSuma ht.le hz
  have habs : ∑ k, |polar n L k| = 2 * ((n - t : ℕ) : ℝ) := fq_polarAbs ht.le hz
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min ((γ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ - 4*ε))) 1 :=
    ⟨_, rfl⟩
  rw [← hκdef] at hK
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min hγb one_pos
  have hcoer := hN0 hγb (fq_nula n L) hSne hbr
  -- hipótesis de N1 para W = corregida
  set W : Matrix (Fin L.card) (Fin L.card) ℝ := Matrix.of (corregida (inc n L) d (polar n L))
    with hW
  have hWij : ∀ i j, W i j = corregida (inc n L) d (polar n L) i j := fun i j => by
    rw [hW, Matrix.of_apply]
  have hsymW : ∀ i j, W i j = W j i := fun i j => by
    rw [hWij, hWij]; exact fp_simetrica _ _ _ i j
  have hcoerW : ∀ v : Fin L.card → ℝ, κ * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * W i j * v j := by
    intro v
    simp only [hWij]
    rw [hκdef]
    exact hcoer v
  have hcr0 : ∀ i j, 0 ≤ ReinasMascara.cruce (inc n L) univ d i j := fun i j =>
    sum_nonneg fun a _ => hd0 a
  have hdiagW : ∀ i, 1/2 ≤ W i i ∧ W i i ≤ 2 := by
    intro i
    rw [hWij]
    unfold ReinasTrayecto.corregida
    have hcr : ReinasMascara.cruce (inc n L) univ d i i =
        ReinasMascara.margen (inc n L) univ d i := by
      unfold ReinasMascara.cruce ReinasMascara.margen
      simp only [and_self]
    rw [hcr]
    have hm := abs_le.mp (hmd i)
    have hg := fq_polarVal n L i
    have hgi : polar n L i * polar n L i ≤ 1 := by linarith only [hg.1, hg.2]
    have hq0 : 0 ≤ polar n L i * polar n L i / (∑ k, polar n L k ^ 2) :=
      div_nonneg (mul_self_nonneg _) hSpos.le
    have hq1 : polar n L i * polar n L i / (∑ k, polar n L k ^ 2) ≤ 1/2 := by
      rw [div_le_iff₀ hSpos, hS2]; linarith only [hgi, hnt1]
    constructor <;> linarith only [hm.1, hm.2, hq0, hq1, hε1, hε]
  -- fuera de la diagonal, a lo sumo una casilla común (`cruces`)
  have hcruce : ∀ i j, i ≠ j → ReinasMascara.cruce (inc n L) univ d i j ≤ 4 * Y :=
    cruces (by positivity) (fun a h2 => by
      rcases hat a with h | h
      · exact h.2.2.2.2.2
      · have := h.1; omega) (fq_unica n L)
  have hoffW : ∀ i j, i ≠ j → |W i j| ≤ 4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ)) := by
    intro i j hij
    rw [hWij]
    unfold ReinasTrayecto.corregida
    have h2 : |polar n L i * polar n L j / (∑ k, polar n L k ^ 2)| ≤
        1 / (2 * ((n - t : ℕ) : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hSpos, hS2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hi := (fq_polarVal n L i).1
      have hj := (fq_polarVal n L j).1
      calc |polar n L i| * |polar n L j| ≤ 1 * 1 := mul_le_mul hi hj (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine (abs_add _ _).trans ?_
    rw [abs_of_nonneg (hcr0 i j)]
    linarith only [hcruce i j hij, h2]
  have hrowW : ∀ i, ∑ j ∈ univ.erase i, |W i j| ≤ 6 := by
    intro i
    have hterm : ∀ j, |W i j| ≤ ReinasMascara.cruce (inc n L) univ d i j +
        |polar n L j| / (∑ k, polar n L k ^ 2) := by
      intro j
      rw [hWij]
      unfold ReinasTrayecto.corregida
      refine (abs_add _ _).trans ?_
      rw [abs_of_nonneg (hcr0 i j), abs_div, abs_mul, abs_of_pos hSpos]
      have hi := (fq_polarVal n L i).1
      have : |polar n L i| * |polar n L j| / (∑ k, polar n L k ^ 2) ≤
          |polar n L j| / (∑ k, polar n L k ^ 2) := by
        apply div_le_div_of_nonneg_right _ hSpos.le
        calc |polar n L i| * |polar n L j| ≤ 1 * |polar n L j| :=
              mul_le_mul_of_nonneg_right hi (abs_nonneg _)
          _ = |polar n L j| := one_mul _
      linarith only [this]
    have hm := abs_le.mp (hmd i)
    have hcs := fq_cruceSuma (inc n L) d hd0 hcorta i
    calc ∑ j ∈ univ.erase i, |W i j| ≤ ∑ j, |W i j| :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ j, (ReinasMascara.cruce (inc n L) univ d i j +
            |polar n L j| / (∑ k, polar n L k ^ 2)) := sum_le_sum fun j _ => hterm j
      _ = ∑ j, ReinasMascara.cruce (inc n L) univ d i j +
            (∑ j, |polar n L j|) / (∑ k, polar n L k ^ 2) := by
          rw [sum_add_distrib, sum_div]
      _ ≤ 4 * (1 + ε) + 1 := by
          rw [habs, hS2, div_self (by positivity)]
          linarith only [hcs, hm.2]
      _ ≤ 6 := by linarith only [hε1]
  -- inversa local (N1) y cota uniforme K
  have hτ : 0 ≤ 4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ)) := by positivity
  obtain ⟨Yi, hYW, -, hFil⟩ := hN1 hκ hτ (by norm_num : (0:ℝ) ≤ 6) hsymW hcoerW hdiagW hoffW hrowW
  have hr6 : ((L.card : ℕ) : ℝ) ≤ 6 * n := by exact_mod_cast seis π t z
  have e1 : ((n - t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) = 1/2 := by
    rw [mul_one_div, div_eq_iff (by positivity)]; ring
  have hτn : ((n - t : ℕ) : ℝ) * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) ≤ 4 * Y₀ + 1 := by
    have e : ((n - t : ℕ) : ℝ) * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) =
        4 * (Y * ((n - t : ℕ) : ℝ)) + ((n - t : ℕ) : ℝ) * (1 / (2 * ((n - t : ℕ) : ℝ))) := by
      ring
    rw [e, e1]; linarith only [hYn]
  have hrτ : ((L.card : ℕ) : ℝ) * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) * 6 ≤
      36 * (4 * Y₀ + 1) / b := by
    rw [le_div_iff₀ hb]
    have h1 : ((L.card : ℕ) : ℝ) * b ≤ 6 * ((n - t : ℕ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hr6 hb.le, hbn]
    calc ((L.card : ℕ) : ℝ) * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) * 6 * b
        = 6 * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) * (((L.card : ℕ) : ℝ) * b) := by ring
      _ ≤ 6 * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) * (6 * ((n - t : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 36 * (((n - t : ℕ) : ℝ) * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ)))) := by ring
      _ ≤ 36 * (4 * Y₀ + 1) := by linarith only [hτn]
  have hKn : 2 + 4*6 + 4*6 * Real.sqrt (((L.card : ℕ) : ℝ) *
      (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) * 6) / κ ≤ K := by
    refine le_trans ?_ hK
    have hs := Real.sqrt_le_sqrt hrτ
    have : 4*6 * Real.sqrt (((L.card : ℕ) : ℝ) * (4 * Y + 1 / (2 * ((n - t : ℕ) : ℝ))) * 6) / κ
        ≤ 4*6 * Real.sqrt (36 * (4 * Y₀ + 1) / b) / κ :=
      div_le_div_of_nonneg_right (by linarith only [hs]) hκ.le
    linarith only [this]
  have hFilK : ReinasGanancia.Filas Yi K := fun i => (hFil i).trans hKn
  have hK0 : 0 < K := by
    have : 0 ≤ 4*6 * Real.sqrt (36 * (4 * Y₀ + 1) / b) / κ := div_nonneg (by positivity) hκ.le
    linarith only [this, hK]
  -- enlace (N3) y contracción (N4)
  have hψ := hN3 hypos hy1 (fun a h => (hsq a h).trans hY64)
  have hcol : ∀ j, ∑ i ∈ univ.filter (fun i => j ∈ inc n L i), d i ≤ 2 := fun j => by
    have := abs_le.mp (hmarg' j).2; linarith only [this.2, hε1]
  have hres0 : ∀ j, |∑ i ∈ univ.filter (fun i => j ∈ inc n L i), enlace n L y i 0 - 1| ≤
      δR + 24 * Y := fun j => (hmarg' j).1
  obtain ⟨v, -, hv, heq⟩ := hN4 hcorta (fq_nula n L) hsim hSne hd0 hcol hK0
    (by norm_num : (0:ℝ) ≤ 32) hδ0 hψ hYW hFilK hres0 hs1 hs2
  set σ : Ind n L → ℝ := fun a => ReinasMascara.lectura (inc n L) v a with hσdef
  have hσ : ∀ a, |σ a| ≤ 8 * K * (δR + 24 * Y) := by
    intro a
    show |∑ j ∈ inc n L a, v j| ≤ 8 * K * (δR + 24 * Y)
    calc |∑ j ∈ inc n L a, v j| ≤ ∑ j ∈ inc n L a, |v j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ inc n L a, 2 * K * (δR + 24 * Y) := sum_le_sum fun j _ => hv j
      _ = ((inc n L a).card : ℝ) * (2 * K * (δR + 24 * Y)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * K * (δR + 24 * Y)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcorta a) (by positivity)
      _ = 8 * K * (δR + 24 * Y) := by ring
  have hσ1 : ∀ a, |σ a| ≤ 1 := fun a => (hσ a).trans hs2
  have he4 : Real.exp 1 < 4 := by
    have h := Real.abs_exp_sub_one_le (x := 1) (by norm_num)
    rw [abs_one, mul_one] at h
    linarith only [(abs_le.mp h).2]
  set q : Ind n L → ℝ := fun a => enlace n L y a (σ a) with hqdef
  have hqsq : ∀ a, (inc n L a).card = 4 → q a = raizBethe (y a * Real.exp (σ a)) :=
    fun a h => by simp only [hqdef, enlace, if_pos h]
  have hqvac : ∀ a, (inc n L a).card ≠ 4 → q a = y a * Real.exp (σ a) :=
    fun a h => by simp only [hqdef, enlace, if_neg h]
  have hcas : ∀ a, (inc n L a).card = 4 → 0 < q a ∧ q a ≤ 2 * Real.exp 1 * Y ∧
      q a * (1 - 1 * q a) ^ 3 = y a * Real.exp (σ a) ∧
      |Real.log (q a / y a)| ≤ 8 * K * (δR + 24 * Y) + 12 * Real.exp 1 * Y := by
    intro a h4
    have hex : Real.exp (σ a) ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_of_abs_le (hσ1 a))
    have hex0 := Real.exp_pos (σ a)
    have hya := hsq a h4
    have hy0 := hypos a
    have hy' : 0 < y a * Real.exp (σ a) := mul_pos hy0 hex0
    have hy'Y : y a * Real.exp (σ a) ≤ Real.exp 1 * Y := by
      calc y a * Real.exp (σ a) ≤ Y * Real.exp 1 := mul_le_mul hya hex hex0.le hY
        _ = Real.exp 1 * Y := mul_comm _ _
    have heY : Real.exp 1 * Y ≤ 4 * Y := mul_le_mul_of_nonneg_right he4.le hY
    have hy'16 : y a * Real.exp (σ a) ≤ 1/16 := by linarith only [hy'Y, heY, hY64]
    obtain ⟨c1, c2, c3, c4, -, -, -⟩ := fq_casilla hN2 hy' hy'16
    rw [hqsq a h4]
    refine ⟨hy'.trans_le c1, by linarith only [c2, hy'Y], by rw [one_mul]; exact c3, ?_⟩
    have hlc := fq_logCota hy' c1 c4
    have hE0 : Real.exp (σ a) ≠ 0 := hex0.ne'
    have e : raizBethe (y a * Real.exp (σ a)) / y a =
        raizBethe (y a * Real.exp (σ a)) / (y a * Real.exp (σ a)) * Real.exp (σ a) := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hE0]
    rw [e, Real.log_mul (div_pos (hy'.trans_le c1) hy').ne' hE0, Real.log_exp]
    calc |Real.log (raizBethe (y a * Real.exp (σ a)) / (y a * Real.exp (σ a))) + σ a|
        ≤ |Real.log (raizBethe (y a * Real.exp (σ a)) / (y a * Real.exp (σ a)))| + |σ a| :=
          abs_add _ _
      _ ≤ 12 * (y a * Real.exp (σ a)) + 8 * K * (δR + 24 * Y) := by
          rw [abs_of_nonneg hlc.1]; linarith only [hlc.2, hσ a]
      _ ≤ 8 * K * (δR + 24 * Y) + 12 * Real.exp 1 * Y := by linarith only [hy'Y]
  have hvq : ∀ a, (inc n L a).card ≠ 4 → 0 < q a ∧
      |Real.log (q a / y a)| ≤ 8 * K * (δR + 24 * Y) ∧
      ((inc n L a).card = 1 → c / Real.exp 1 ≤ q a) := by
    intro a hne
    rw [hqvac a hne]
    have hy0 := hypos a
    refine ⟨mul_pos hy0 (Real.exp_pos _), ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ hy0.ne', Real.log_exp]; exact hσ a
    · intro h1
      have hcy := (hvac a h1).1
      have hex : Real.exp (-1) ≤ Real.exp (σ a) :=
        Real.exp_le_exp.mpr (neg_le_of_abs_le (hσ1 a))
      rw [Real.exp_neg] at hex
      calc c / Real.exp 1 = c * (Real.exp 1)⁻¹ := div_eq_mul_inv _ _
        _ ≤ y a * Real.exp (σ a) := mul_le_mul hcy hex (by positivity) hy0.le
  have hlw : ∀ a, ReinasMascara.lectura (inc n L) (w₀ + v) a =
      ReinasMascara.lectura (inc n L) w₀ a + σ a := fun a => by
    simp only [hσdef, ReinasMascara.lectura, Pi.add_apply, sum_add_distrib]
  refine ⟨q, ⟨fun a => ?_, heq, fun a h4 => ?_, ⟨w₀ + v, fun a => ?_⟩⟩, fun a => ?_,
    fun a h4 => (hcas a h4).2.1, fun a h1 => (hvq a (by omega)).2.2 h1⟩
  · by_cases h4 : (inc n L a).card = 4
    · exact (hcas a h4).1
    · exact (hvq a h4).1
  · have h := (hcas a h4).2.1
    have heY : Real.exp 1 * Y ≤ 4 * Y := mul_le_mul_of_nonneg_right he4.le hY
    linarith only [h, heY, hY64]
  · rw [hlw, Real.exp_add, ← hy a]
    split_ifs with h4
    · exact (hcas a h4).2.2.1
    · exact hqvac a h4
  · by_cases h4 : (inc n L a).card = 4
    · exact (hcas a h4).2.2.2
    · refine (hvq a h4).2.1.trans ?_
      have : 0 ≤ 12 * Real.exp 1 * Y := by positivity
      linarith only [this]

/-! ## E1′. Reconstrucción cuantitativa desde las piezas -/

/-- E1′. Constantes del perfil: M = 2e·Y₀ e ι = c/e, con Y₀ = b₀Ā² y Ā, c las cotas de R1. Para
cada corte: ε = mín(γ₀/8, 1/4), K por encima de la cota de N1, residuo δR + 24Y ≤ δm y
A = 8K(K₁ + K₂ + 24Y₀/b) + 12e·Y₀/b. En cada máscara las semillas son `semillaRef`, su residuo
sale de R10, la brecha de G6 y G7, y el punto de `fq_nucleo`. -/
theorem cuantitativaDesdePiezas : LeyCuantitativaDesdePiezas := by
  intro hP hR1 hR2 hR3 hR10 hG6 hG7 hG10 hN0 hN1 hN2 hN3 hN4
  obtain ⟨a₀, A₀, c, ha₀, haA, hc, hc1, hb₀, hfc, hvc, -, -⟩ := hR1 hP
  obtain ⟨γ₀, hγ₀, hγ₁, hG6⟩ := hG6 hP
  have hA₀ : 0 < A₀ := ha₀.trans_le haA
  obtain ⟨Y₀, hY₀def⟩ : ∃ Y₀ : ℝ, Y₀ = perfilFisico.b₀ * A₀ ^ 2 := ⟨_, rfl⟩
  have hY₀ : 0 < Y₀ := by rw [hY₀def]; positivity
  refine ⟨2 * Real.exp 1 * Y₀, c / Real.exp 1, by positivity, by positivity, ?_⟩
  intro b hb hb1
  obtain ⟨K₁, K₂, hK₁, hK₂, hR10⟩ := hR10 hP b hb hb1
  obtain ⟨ρG, εG, hρG, hεG, mG, hG6⟩ := hG6 b hb hb1
  obtain ⟨Nc, hNc⟩ := corte hb hb1
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (γ₀ / 8) (1 / 4) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact lt_min (by positivity) (by norm_num)
  have hε8 : 8 * ε ≤ γ₀ := by
    have h : ε ≤ γ₀ / 8 := by rw [hεdef]; exact min_le_left _ _
    linarith only [h]
  have hε4 : ε ≤ 1 / 4 := by rw [hεdef]; exact min_le_right _ _
  have hκ : 0 < min ((γ₀ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ₀ - 4*ε))) 1 :=
    lt_min (div_pos (mul_pos (by linarith only [hε8, hγ₀, hε0]) hc)
      (by linarith only [hc, hε0, hε8, hγ₀])) one_pos
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 + 4*6 + 4*6 * Real.sqrt (36 * (4 * Y₀ + 1) / b) /
      min ((γ₀ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ₀ - 4*ε))) 1 := ⟨_, rfl⟩
  have hK : 0 < K := by
    have : 0 ≤ 4*6 * Real.sqrt (36 * (4 * Y₀ + 1) / b) /
        min ((γ₀ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ₀ - 4*ε))) 1 :=
      div_nonneg (by positivity) hκ.le
    linarith only [this, hKdef]
  obtain ⟨δm, hδmdef⟩ : ∃ δm : ℝ,
      δm = min (min (1 / (256 * K ^ 2 * 32)) (1 / (8 * K))) (ε / 2) := ⟨_, rfl⟩
  have hδm : 0 < δm := by
    rw [hδmdef]; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδm1 : δm ≤ 1 / (256 * K ^ 2 * 32) := by
    rw [hδmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδm2 : δm ≤ 1 / (8 * K) := by
    rw [hδmdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδm3 : δm ≤ ε / 2 := by rw [hδmdef]; exact min_le_right _ _
  obtain ⟨Ym, hYmdef⟩ : ∃ Ym : ℝ,
      Ym = min (min (ε / 144) (1 / 64)) (min (εG / 36) (δm / 96)) := ⟨_, rfl⟩
  have hYm : 0 < Ym := by
    rw [hYmdef]
    exact lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hYm1 : Ym ≤ ε / 144 := by rw [hYmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hYm2 : Ym ≤ 1 / 64 := by rw [hYmdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hYm3 : Ym ≤ εG / 36 := by rw [hYmdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hYm4 : Ym ≤ δm / 96 := by rw [hYmdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ,
      A = 8 * K * (K₁ + K₂ + 24 * Y₀ / b) + 12 * Real.exp 1 * Y₀ / b := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  refine ⟨A, min ρG (δm / (8 * K₁ + 1)), hA0, lt_min hρG (by positivity), ?_⟩
  refine ⟨max mG ⌈4 * K₂ / δm⌉₊, ?_⟩
  intro m hm
  obtain ⟨NG, hNG⟩ := hG6 m ((le_max_left _ _).trans hm)
  refine ⟨max (max NG ⌈4 * K₂ / δm + Y₀ / (b * Ym)⌉₊) Nc, ?_⟩
  intro n hn hn0 π t ht z hz hΔ
  have hNcn := hNc n ((le_max_right _ _).trans hn) hn0
  have htn : t < n := lt_of_le_of_lt ht hNcn.2.1
  have hbn := hNcn.2.2 t ht
  set L := vivas π t z with hL
  set x := fraccion n t with hxdef
  have hΔ0 : 0 ≤ totalTC (Dfis m n) π t z := fe_totalNoNeg _ _ _ _
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = totalTC (Dfis m n) π t z := ⟨_, rfl⟩
  rw [← hΔdef] at hΔ hΔ0 ⊢
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnt : (0:ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htn
  have hnx : (n:ℝ) * x = ((n - t : ℕ) : ℝ) := by
    rw [hxdef]; unfold fraccion; rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hn'.ne'
  have hx0 : 0 < x := by rw [hxdef]; unfold fraccion; positivity
  have hx1 : x ≤ 1 := by
    rw [hxdef]; unfold fraccion; rw [div_le_one hn']; exact_mod_cast Nat.sub_le n t
  -- colas en m y en n
  have hmc : (⌈4 * K₂ / δm⌉₊ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hnc : (⌈4 * K₂ / δm + Y₀ / (b * Ym)⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hc1' := Nat.le_ceil (4 * K₂ / δm)
  have hc2' := Nat.le_ceil (4 * K₂ / δm + Y₀ / (b * Ym))
  have hYb : 0 ≤ Y₀ / (b * Ym) := by positivity
  have h4K : 0 ≤ 4 * K₂ / δm := by positivity
  have hK₂m : K₂ / ((m:ℝ) + 1) ≤ δm / 4 :=
    fq_cola (by positivity) (by positivity) (by
      rw [show K₂ / (δm / 4) = 4 * K₂ / δm by ring]; linarith only [hc1', hmc])
  have hK₂n : K₂ / (n:ℝ) ≤ δm / 4 :=
    fq_cola (by positivity) hn' (by
      rw [show K₂ / (δm / 4) = 4 * K₂ / δm by ring]; linarith only [hc2', hnc, hYb])
  have hYn : Y₀ / (b * n) ≤ Ym := by
    rw [div_le_iff₀ (by positivity)]
    have h : Y₀ / (b * Ym) ≤ n := by linarith only [hc2', hnc, h4K]
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = Y₀ / ((n - t : ℕ) : ℝ) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hYY : Y ≤ Y₀ / (b * n) := by
    rw [hYdef]; exact div_le_div_of_nonneg_left hY₀.le (by positivity) hbn
  have hYm' : Y ≤ Ym := hYY.trans hYn
  have hYnt : Y * ((n - t : ℕ) : ℝ) ≤ Y₀ := by rw [hYdef, div_mul_cancel₀ _ hnt.ne']
  have hK₁Δ : K₁ * Δ ≤ δm / 4 := by
    have hρ : Δ < 2 * (δm / (8 * K₁ + 1)) := by
      have := min_le_right ρG (δm / (8 * K₁ + 1)); linarith only [this, hΔ]
    have h2 : 2 * K₁ / (8 * K₁ + 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith only []
    have h3 : K₁ * (2 * (δm / (8 * K₁ + 1))) ≤ δm / 4 := by
      rw [show K₁ * (2 * (δm / (8 * K₁ + 1))) = δm * (2 * K₁ / (8 * K₁ + 1)) by ring]
      calc δm * (2 * K₁ / (8 * K₁ + 1)) ≤ δm * (1 / 4) := mul_le_mul_of_nonneg_left h2 hδm.le
        _ = δm / 4 := by ring
    calc K₁ * Δ ≤ K₁ * (2 * (δm / (8 * K₁ + 1))) := mul_le_mul_of_nonneg_left hρ.le hK₁
      _ ≤ δm / 4 := h3
  obtain ⟨δR, hδRdef⟩ : ∃ δR : ℝ, δR = K₁ * Δ + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) :=
    ⟨_, rfl⟩
  have hδR0 : 0 ≤ δR := by rw [hδRdef]; positivity
  have hδR : δR ≤ 3 * δm / 4 := by
    rw [hδRdef, mul_add, mul_one_div, mul_one_div]; linarith only [hK₁Δ, hK₂m, hK₂n]
  have h24 : 24 * Y ≤ δm / 4 := by linarith only [hYm', hYm4]
  -- semillas
  obtain ⟨y, hydef⟩ : ∃ y : Ind n L → ℝ, y = semillaRef n L x := ⟨_, rfl⟩
  have hyPeso : ∀ a, semillaPeso n L x (enumera (atomos n L) a) = y a := fun a => by
    rw [hydef]; unfold semillaPeso; rw [fp_pesoEnumera]
  have hvr : ∀ j, c ≤ vacRef n j x ∧ vacRef n j x ≤ 1 := fun j => by
    have hu : c ≤ vacLinea n j ∧ vacLinea n j ≤ 1 := by
      unfold vacLinea
      split_ifs
      · exact ⟨(hvc _).1, (hvc _).2.1⟩
      · exact ⟨(hvc _).2.2.1, (hvc _).2.2.2⟩
    have h := hR2 hc hu.1 hu.2 hu.1 hu.2 hx0.le hx1
    exact ⟨hu.1.trans h.1, h.2.1⟩
  have hR3c : ∀ i c' : Fin n, cuatro i c' ⊆ L →
      semillaPeso n L x (cuatro i c') = semillaCasilla n x i c' := (hR3 hP hn0 hx0).1
  have hR3v : ∀ j ∈ L, 2*n ≤ j → j < 6*n → semillaPeso n L x {j} = vacRef n j x :=
    (hR3 hP hn0 hx0).2
  have hsq : ∀ a, (inc n L a).card = 4 → y a ≤ Y := by
    intro a h4
    rcases fq_tipo n L a with ⟨-, i, c', he, hsub⟩ | ⟨h1, -⟩
    · rw [← hyPeso a, he, hR3c i c' hsub]
      unfold semillaCasilla
      have hfi := hfc (centroCasilla n i.val) ⟨(fm_centro i.isLt).1.le, (fm_centro i.isLt).2.le⟩
      have hco := hfc (centroCasilla n c'.val) ⟨(fm_centro c'.isLt).1.le, (fm_centro c'.isLt).2.le⟩
      have hv1 := hvr (2*n + (ReinasEnergia.idD i c').val)
      have hv2 := hvr (4*n + (ReinasEnergia.idA i c').val)
      have hB : 0 ≤ perfilFisico.b₀ / ((n:ℝ) * x) := div_nonneg hb₀.le (mul_nonneg hn'.le hx0.le)
      have h := fq_casillaCota hB (hc.le.trans hfi.1) hfi.2.1 (hc.le.trans hco.2.2.1) hco.2.2.2
        (hc.le.trans hv1.1) hv1.2 (hc.le.trans hv2.1) hv2.2
      refine h.trans (le_of_eq ?_)
      rw [hYdef, ← hnx, hY₀def]
      ring
    · omega
  have hvacY : ∀ a, (inc n L a).card = 1 → c ≤ y a ∧ y a ≤ 1 := by
    intro a h1
    rcases fq_tipo n L a with ⟨h4, -⟩ | ⟨-, j, he, hj, hj2, hj6⟩
    · omega
    · rw [← hyPeso a, he, hR3v j hj hj2 hj6]
      exact hvr j
  have hres : ∀ j, |∑ a ∈ univ.filter (fun a => j ∈ inc n L a), y a - 1| ≤ δR := by
    intro j
    rw [hydef, fq_sumaSemilla, hδRdef, hΔdef]
    exact hR10 m n t π z hn0 ht hz (enumera L j) (enum_mem L j)
  -- brecha rectangular para las respuestas en cero (G6 y G7)
  have hΔG : Δ < 2 * ρG := by
    have := min_le_left ρG (δm / (8 * K₁ + 1)); linarith only [this, hΔ]
  have hcerca : CercaSemilla n L x
      (pesoAtomos n L (respuestaMasa n L (fun a => enlace n L y a 0))) εG := by
    intro i c' hic
    obtain ⟨a, ha⟩ := enum_ex ((ReinasTrayecto.celda i c').mpr hic)
    have h4 : (inc n L a).card = 4 := (soporte n L a).2.2.mpr ⟨i, c', ha⟩
    rw [← ha, fp_pesoEnumera, hyPeso a, fq_respCasilla y a h4]
    have hya : y a ≤ 1/16 := by linarith only [hsq a h4, hYm', hYm2]
    have hyp : 0 < y a := by rw [hydef]; exact Real.exp_pos _
    obtain ⟨c1, -, -, c4, c5, c6, -⟩ := fq_casilla hN2 hyp hya
    have hd36 : raizBethe (y a) * (1 - raizBethe (y a)) / (1 - 4 * raizBethe (y a)) - y a ≤
        36 * y a ^ 2 := by linarith only [c4, c6]
    have hlc := fq_logCota hyp (c1.trans c5) hd36
    refine ⟨hyp.trans_le (c1.trans c5), ?_⟩
    rw [abs_of_nonneg hlc.1]
    have := hsq a h4
    linarith only [hlc.2, this, hYm', hYm3]
  have hgap : ∀ R G, numerados π t z R G → ReinasMascara.segunda (axialReal L
      (pesoAtomos n L (respuestaMasa n L (fun a => enlace n L y a 0))) R G) γ₀ :=
    fun R G hRG => hG7 (hNG n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hn0 π t ht z hz
      (by rw [← hΔdef]; exact hΔG) _ hcerca R G hRG)
  -- constantes de la contracción
  have hδtot : δR + 24 * Y ≤ δm := by linarith only [hδR, h24]
  have hs1 : 256 * K ^ 2 * 32 * (δR + 24 * Y) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0:ℝ) < 256 * K ^ 2 * 32)).mp hδm1
    have h2 : 256 * K ^ 2 * 32 * (δR + 24 * Y) ≤ 256 * K ^ 2 * 32 * δm :=
      mul_le_mul_of_nonneg_left hδtot (by positivity)
    linarith only [h1, h2]
  have hs2 : 8 * K * (δR + 24 * Y) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0:ℝ) < 8 * K)).mp hδm2
    have h2 : 8 * K * (δR + 24 * Y) ≤ 8 * K * δm := mul_le_mul_of_nonneg_left hδtot (by positivity)
    linarith only [h1, h2]
  obtain ⟨q, hq, hlog, hdif, hvac'⟩ := fq_nucleo hG10 hN0 hN1 hN2 hN3 hN4 htn hz
    (c := c) (γ := γ₀) (ε := ε) (b := b) (Y₀ := Y₀) (Y := Y) (δR := δR) (K := K)
    hc hγ₀ hγ₁ hε0.le hε8 hε4 hb hbn hY0 hYnt (by linarith only [hYm', hYm2]) hδR0
    (by linarith only [hδR, hδm3, hYm', hYm1, hε0, hδm]) (le_of_eq hKdef.symm) hs1 hs2
    y (fun j => potRef n x (enumera L j)) (fun a => by rw [hydef]; rfl) hsq hvacY hres hgap
  rw [hydef] at hlog
  refine ⟨q, hq, fun a => (hlog a).trans ?_, fun a h4 => (hdif a h4).trans (le_of_eq ?_), hvac'⟩
  · -- 8K(δR + 24Y) + 12eY ≤ A(Δ + 1/(m+1) + 1/n)
    have hP0 : 0 ≤ 1 / ((m:ℝ) + 1) := by positivity
    have hQ0 : 0 ≤ 1 / (n:ℝ) := by positivity
    have hY1n : Y ≤ Y₀ / b * (1 / (n:ℝ)) := by
      rw [div_mul_div_comm, mul_one]; exact hYY
    have hY' : (192 * K + 12 * Real.exp 1) * Y ≤
        (192 * K + 12 * Real.exp 1) * (Y₀ / b) * (1 / (n:ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY1n (by positivity)
    have e : A = 8 * K * K₁ + 8 * K * K₂ + (192 * K + 12 * Real.exp 1) * (Y₀ / b) := by
      rw [hAdef]; ring
    have t1 : 0 ≤ 8 * K * K₁ := by positivity
    have t2 : 0 ≤ 8 * K * K₂ := by positivity
    have t3 : 0 ≤ (192 * K + 12 * Real.exp 1) * (Y₀ / b) := by positivity
    have hA1 : 8 * K * K₁ ≤ A := by linarith only [e, t1, t2, t3]
    have hA2 : 8 * K * K₂ ≤ A := by linarith only [e, t1, t2, t3]
    have hA3 : 8 * K * K₂ + (192 * K + 12 * Real.exp 1) * (Y₀ / b) ≤ A := by
      linarith only [e, t1, t2, t3]
    have m1 := mul_le_mul_of_nonneg_right hA1 hΔ0
    have m2 := mul_le_mul_of_nonneg_right hA2 hP0
    have m3 := mul_le_mul_of_nonneg_right hA3 hQ0
    calc 8 * K * (δR + 24 * Y) + 12 * Real.exp 1 * Y
        = 8 * K * K₁ * Δ + 8 * K * K₂ * (1 / ((m:ℝ) + 1)) + 8 * K * K₂ * (1 / (n:ℝ)) +
            (192 * K + 12 * Real.exp 1) * Y := by rw [hδRdef]; ring
      _ ≤ 8 * K * K₁ * Δ + 8 * K * K₂ * (1 / ((m:ℝ) + 1)) + 8 * K * K₂ * (1 / (n:ℝ)) +
            (192 * K + 12 * Real.exp 1) * (Y₀ / b) * (1 / (n:ℝ)) := by linarith only [hY']
      _ ≤ A * Δ + A * (1 / ((m:ℝ) + 1)) + A * (1 / (n:ℝ)) := by linarith only [m1, m2, m3]
      _ = A * (Δ + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ)) := by ring
  · rw [hYdef]; ring

end
end ReinasFila.Fisico
