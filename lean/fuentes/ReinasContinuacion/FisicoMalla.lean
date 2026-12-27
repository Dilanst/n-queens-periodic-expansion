import ReinasContinuacion.FisicoMeta
import ReinasLeyHC2.Inicial
import ReinasTrayecto.Soporte
import ReinasMascara.Geometria

/-!
# Malla física

Pruebas de `LeyGuardasFisicas` (A1′), `LeyMallaFisica` (A1) y `LeyInicioFisico` (B2), enunciadas en
`FisicoMeta`. Las referencias son integrales de funciones continuas: la suma de los coeficientes de cada
peso es el valor del polinomio en x = 1, que vale 1, y la integral de 1 es la medida del dominio.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## Continuidad y cotas de las vacancias -/

/-- El perfil elegido es continuo en las dos ramas de la elección. -/
theorem fm_contResta : Continuous perfilFisico.resta := by
  unfold perfilFisico
  split
  next h => exact h.choose_spec.lipschitz.choose_spec.2.2.1.continuous
  next => exact continuous_const

theorem fm_contSuma : Continuous perfilFisico.suma := by
  unfold perfilFisico
  split
  next h => exact h.choose_spec.lipschitz.choose_spec.2.2.2.continuous
  next => exact continuous_const

theorem fm_contRecorte : Continuous recorteUnidad :=
  continuous_const.max (continuous_const.min continuous_id)

theorem fm_contVacDif : Continuous vacDif := fm_contRecorte.comp fm_contResta
theorem fm_contVacSum : Continuous vacSum := fm_contRecorte.comp fm_contSuma

theorem fm_recorte (y : ℝ) : 0 ≤ recorteUnidad y ∧ recorteUnidad y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fm_vacDif (y : ℝ) : 0 ≤ vacDif y ∧ vacDif y ≤ 1 := fm_recorte _
theorem fm_vacSum (y : ℝ) : 0 ≤ vacSum y ∧ vacSum y ≤ 1 := fm_recorte _

/-! ## Coeficientes de los monomios -/

/-- Los coeficientes son no negativos si los factores están en [0,1]. -/
theorem fm_coefPos {ι : Type} (a : ℕ) (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (k : ℕ) : 0 ≤ coefMonomios a s u k := by
  unfold coefMonomios
  split_ifs
  · exact sum_nonneg fun S _ => mul_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (hu i).2)
      (prod_nonneg fun i _ => (hu i).1)
  · exact le_rfl

/-- La suma de los coeficientes es el valor en x = 1, si el grado no pasa de d. -/
theorem fm_coefSuma {ι : Type} (a d : ℕ) (s : Finset ι) (u : ι → ℝ) (h : a + s.card ≤ d) :
    ∑ k : Fin (d+1), coefMonomios a s u k.val = 1 := by
  have h1 : ∏ i ∈ s, ((1 - u i) + u i) = 1 := by simp
  rw [prod_add] at h1
  have hg : ∀ S ∈ s.powerset, (fun S : Finset ι => a + S.card) S ∈ range (d+1) := by
    intro S hS
    have := card_le_card (mem_powerset.mp hS)
    simp only [mem_range]
    omega
  rw [← h1, Fin.sum_univ_eq_sum_range (fun k => coefMonomios a s u k) (d+1),
    ← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun k _ => ?_
  unfold coefMonomios
  split_ifs with hak
  · rw [powersetCard_eq_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  · symm
    refine sum_eq_zero fun S hS => ?_
    simp only [mem_filter] at hS
    omega

/-- Continuidad de un coeficiente cuando los factores son continuos. -/
theorem fm_contCoef {X ι : Type} [TopologicalSpace X] (a : ℕ) (s : Finset ι) (u : X → ι → ℝ)
    (hu : ∀ i, Continuous (fun x => u x i)) (k : ℕ) :
    Continuous (fun x => coefMonomios a s (u x) k) := by
  unfold coefMonomios
  by_cases h : a ≤ k
  · simp only [h, if_true]
    exact continuous_finset_sum _ fun S _ => (continuous_finset_prod _ fun i _ =>
      continuous_const.sub (hu i)).mul (continuous_finset_prod _ fun i _ => hu i)
  · simp only [h, if_false]
    exact continuous_const

theorem fm_contVertice (v : Esquina × Bool) :
    Continuous (fun y : Fin 4 → ℝ => vacVertice y v) := by
  unfold vacVertice
  exact continuous_if_const _
    (fun _ => fm_contVacSum.comp ((continuous_apply _).add (continuous_apply _)))
    (fun _ => fm_contVacDif.comp ((continuous_apply _).sub (continuous_apply _)))

theorem fm_vertice (y : Fin 4 → ℝ) (v : Esquina × Bool) :
    0 ≤ vacVertice y v ∧ vacVertice y v ≤ 1 := by
  unfold vacVertice
  split_ifs <;> first | exact fm_vacSum _ | exact fm_vacDif _

/-! ## Extremos de la partición y sumas de los pesos -/

theorem fm_extremoPaso (m k : ℕ) : extremo m (k+1) = extremo m k + 1/((m:ℝ)+1) := by
  unfold extremo; push_cast; ring

theorem fm_extremoPos (m k : ℕ) : 0 ≤ extremo m k := by
  unfold extremo; positivity

theorem fm_unoPos (m : ℕ) : (0:ℝ) < 1/((m:ℝ)+1) := by positivity

theorem fm_cajaOrden (m : ℕ) (u : Caja (m+1)) : cajaInf m u ≤ cajaSup m u := by
  intro i
  have h := fun k => (fm_extremoPaso m k).symm ▸ (le_add_of_nonneg_right (fm_unoPos m).le :
    extremo m k ≤ extremo m k + 1/((m:ℝ)+1))
  fin_cases i <;> simp [cajaInf, cajaSup, h]

/-- Suma de los pesos de un rectángulo: su volumen. -/
theorem fm_sumaCaja (m : ℕ) (T : Patron) (u : Caja (m+1)) :
    ∑ k, pesoCaja m T u k = (1/((m:ℝ)+1))^4 := by
  have hT : 4 + (factoresVertice T).card ≤ 12 := by
    have : T.card ≤ 4 := by simpa using card_le_univ T
    simp only [factoresVertice, card_product, card_univ, Fintype.card_bool]
    omega
  unfold pesoCaja
  rw [← MeasureTheory.integral_finset_sum]
  · have h1 : ∀ y : Fin 4 → ℝ,
        ∑ k : Fin (12+1), coefMonomios 4 (factoresVertice T) (vacVertice y) k.val = 1 :=
      fun y => fm_coefSuma 4 12 _ _ hT
    simp only [h1]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real_def,
      Real.volume_Icc_pi_toReal (fm_cajaOrden m u), Fin.prod_univ_four]
    simp only [cajaInf, cajaSup, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, fm_extremoPaso]
    ring
  · intro k _
    exact (fm_contCoef 4 _ (fun y v => vacVertice y v) fm_contVertice k.val).integrableOn_Icc

theorem fm_contAxial (a b : ℝ) (s : ℝ) :
    ∀ e : Bool, Continuous (fun c : ℝ => (fun e : Bool => if e then vacSum (a + s * c)
      else vacDif (b - s * c)) e) := by
  intro e
  cases e
  · simp only [Bool.false_eq_true, if_false]
    exact fm_contVacDif.comp (continuous_const.sub (continuous_const.mul continuous_id))
  · simp only [if_true]
    exact fm_contVacSum.comp (continuous_const.add (continuous_const.mul continuous_id))

/-- Suma de los pesos axiales de un intervalo: su longitud. -/
theorem fm_sumaAxial (m n j : ℕ) (k : Fin (m+1)) (hj : j < 2*n) :
    ∑ d, pesoAxial m n j k d = 1/((m:ℝ)+1) := by
  unfold pesoAxial
  by_cases h1 : j < n
  · simp only [h1, if_true]
    rw [← intervalIntegral.integral_finset_sum]
    · have h2 : ∀ c : ℝ, ∑ d : Fin (3+1), coefMonomios 1 (univ : Finset Bool)
          (fun e => if e then vacSum (centroCasilla n j + c) else vacDif (centroCasilla n j - c))
          d.val = 1 := fun c => fm_coefSuma 1 3 _ _ (by simp)
      simp only [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one, fm_extremoPaso]
      ring
    · intro d _
      have := fm_contCoef 1 (univ : Finset Bool) (fun c e => if e then
        vacSum (centroCasilla n j + 1 * c) else vacDif (centroCasilla n j - 1 * c))
        (fm_contAxial _ _ 1) d.val
      simp only [one_mul] at this
      exact this.intervalIntegrable _ _
  · simp only [h1, hj, if_true, if_false]
    rw [← intervalIntegral.integral_finset_sum]
    · have h2 : ∀ r : ℝ, ∑ d : Fin (3+1), coefMonomios 1 (univ : Finset Bool)
          (fun e => if e then vacSum (r + centroCasilla n (j - n))
            else vacDif (r - centroCasilla n (j - n))) d.val = 1 :=
        fun c => fm_coefSuma 1 3 _ _ (by simp)
      simp only [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one, fm_extremoPaso]
      ring
    · intro d _
      refine Continuous.intervalIntegrable ?_ _ _
      refine fm_contCoef 1 (univ : Finset Bool) _ (fun e => ?_) d.val
      cases e
      · simp only [Bool.false_eq_true, if_false]
        exact fm_contVacDif.comp (continuous_id.sub continuous_const)
      · simp only [if_true]
        exact fm_contVacSum.comp (continuous_id.add continuous_const)

theorem fm_sumaMargen (m : ℕ) (i : Bool × Fin (m+1)) :
    ∑ d, pesoMargen m i d = 1/((m:ℝ)+1) := by
  simp [Fin.sum_univ_two, pesoMargen]

/-- Cada tramo de una oblicua mide a lo sumo lo que su intervalo. -/
theorem fm_longOblicua (m n j : ℕ) (k : Fin (m+1)) :
    0 ≤ longOblicua m n j k ∧ longOblicua m n j k ≤ 1/((m:ℝ)+1) := by
  unfold longOblicua segFin
  constructor
  · exact sub_nonneg.mpr (le_max_left _ _)
  · have h1 : extremo m k.val ≤ segIni m n j k.val := le_max_left _ _
    have h2 := fm_extremoPaso m k.val
    have h3 : min (extremo m (k.val + 1)) (finOblicua n j) ≤ extremo m (k.val+1) :=
      min_le_left _ _
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith [fm_unoPos m]

theorem fm_vacTrans (n j : ℕ) (r : ℝ) : 0 ≤ vacTransversal n j r ∧ vacTransversal n j r ≤ 1 := by
  unfold vacTransversal
  split_ifs
  · exact fm_vacSum _
  · exact fm_vacDif _

theorem fm_vacOblicua (m n j : ℕ) (k : Fin (m+1)) :
    0 ≤ vacOblicua m n j k ∧ vacOblicua m n j k ≤ longOblicua m n j k := by
  have hab : segIni m n j k.val ≤ segFin m n j k.val := le_max_left _ _
  unfold vacOblicua longOblicua
  constructor
  · exact intervalIntegral.integral_nonneg hab (fun r _ => (fm_vacTrans n j r).1)
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := segIni m n j k.val)
      (b := segFin m n j k.val) (C := 1) (f := vacTransversal n j) (fun r _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fm_vacTrans n j r).1]; exact (fm_vacTrans n j r).2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), one_mul] at this
    exact (le_abs_self _).trans this

/-! ## A1′ -/

/-- A1′. Las guardas de la partición física se cumplen para todo m, n y j. -/
theorem guardasFisicas : LeyGuardasFisicas := by
  intro m n
  have hm := fm_unoPos m
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  refine ⟨?_, fun T => ?_, fun j => ?_, fun j => ?_⟩
  · simp only [margenFis, mezclaDe]
    rw [if_pos]
    refine ⟨fun i d => ?_, ?_⟩
    · unfold pesoMargen; split_ifs <;> linarith
    · simp only [fm_sumaMargen, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
  · simp only [cajaFis, mezclaDe]
    rw [if_pos]
    refine ⟨fun u k => ?_, ?_⟩
    · unfold pesoCaja
      exact MeasureTheory.integral_nonneg (fun y => fm_coefPos _ _ _ (fm_vertice y) _)
    · simp only [fm_sumaCaja, sum_const, card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      rw [div_le_one (by positivity)]
      exact le_of_eq (by ring)
  · simp only [axialFis, mezclaDe]
    rw [if_pos]
    have hk : ∀ k : ℕ, extremo m k ≤ extremo m (k+1) := fun k => by
      rw [fm_extremoPaso]; linarith
    refine ⟨fun k d => ?_, ?_⟩
    · unfold pesoAxial
      split_ifs
      · exact intervalIntegral.integral_nonneg (hk _) (fun c _ => fm_coefPos _ _ _
          (fun e => by split_ifs <;> first | exact fm_vacSum _ | exact fm_vacDif _) _)
      · exact intervalIntegral.integral_nonneg (hk _) (fun c _ => fm_coefPos _ _ _
          (fun e => by split_ifs <;> first | exact fm_vacSum _ | exact fm_vacDif _) _)
      · exact le_rfl
    · by_cases hj : j < 2*n
      · simp only [fm_sumaAxial m n j _ hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
      · have h0 : ∀ k d, pesoAxial m n j k d = 0 := by
          intro k d
          unfold pesoAxial
          simp [show ¬ j < n by omega, hj]
        simp [h0]
  · have hc : (∀ k, 0 ≤ vacOblicua m n j k) ∧ (∀ k, vacOblicua m n j k ≤ longOblicua m n j k) ∧
        (∑ k, longOblicua m n j k) ≤ 1 := by
      refine ⟨fun k => (fm_vacOblicua m n j k).1, fun k => (fm_vacOblicua m n j k).2, ?_⟩
      calc (∑ k, longOblicua m n j k) ≤ ∑ _k : Fin (m+1), 1/((m:ℝ)+1) :=
            sum_le_sum fun k _ => (fm_longOblicua m n j k).2
        _ = 1 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            field_simp
    simp only [oblicuaFis, particionDe]
    exact ⟨if_pos hc, if_pos hc⟩

/-! ## Centros de las casillas -/

/-- Intervalo de un punto de [0,1). -/
theorem fm_tramoDe {m : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (k : Fin (m+1)) :
    tramoDe m x = k ↔ extremo m k.val ≤ x ∧ x < extremo m (k.val+1) := by
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hx : 0 ≤ ((m:ℝ)+1) * x := mul_nonneg hm1.le h0
  have hfl : ⌊((m:ℝ)+1) * x⌋₊ ≤ m := by
    have h2 : ((m:ℝ)+1) * x < ((m+1 : ℕ) : ℝ) := by push_cast; nlinarith
    have := (Nat.floor_lt hx).mpr h2
    omega
  unfold tramoDe
  rw [Fin.ext_iff]
  simp only [min_eq_right hfl]
  rw [Nat.floor_eq_iff hx]
  unfold extremo
  rw [div_le_iff₀ hm1, lt_div_iff₀ hm1]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem fm_centro {n i : ℕ} (hi : i < n) : 0 < centroCasilla n i ∧ centroCasilla n i < 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold centroCasilla
  constructor
  · positivity
  · rw [div_lt_one hn]
    have : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
    linarith

theorem fm_memCentros {n m : ℕ} (k : Fin (m+1)) (i : Fin n) :
    i ∈ centrosInicial n (extremo m k.val) (extremo m (k.val+1)) ↔
      tramoDe m (centroCasilla n i.val) = k := by
  have h := fm_centro i.isLt
  rw [fm_tramoDe h.1.le h.2]
  simp [centrosInicial, centroCasilla]

/-- Recuento sobre el intervalo k entero, de longitud 1/(m+1). -/
theorem fm_tramoUnidad {n m c : ℕ} {L : ℝ} (k : Fin (m+1)) (hL : L = 1/((m:ℝ)+1))
    (hc : c = (centrosInicial n (extremo m k.val) (extremo m (k.val+1))).card) :
    TramoInicial n c L := by
  refine ⟨extremo m k.val, extremo m (k.val+1), fm_extremoPos _ _, ?_, ?_, ?_, hc⟩
  · rw [fm_extremoPaso]; linarith [fm_unoPos m]
  · unfold extremo
    rw [div_le_one (by positivity)]
    have := k.isLt
    have h : ((k.val + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    exact h
  · rw [hL, fm_extremoPaso]; ring

theorem fm_centroEn {n A i : ℕ} (hn : 0 < n) : (A:ℝ)/n ≤ centroCasilla n i ↔ A ≤ i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold centroCasilla
  rw [div_le_div_iff_of_pos_right hn']
  constructor
  · intro h
    by_contra h'
    have : (i:ℝ) + 1 ≤ A := by exact_mod_cast (show i + 1 ≤ A by omega)
    linarith
  · intro h
    have : (A:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem fm_centroLt {n B i : ℕ} (hn : 0 < n) : centroCasilla n i < (B:ℝ)/n ↔ i < B := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold centroCasilla
  rw [div_lt_div_iff_of_pos_right hn']
  constructor
  · intro h
    by_contra h'
    have : (B:ℝ) ≤ i := by exact_mod_cast (show B ≤ i by omega)
    linarith
  · intro h
    have : (i:ℝ) + 1 ≤ B := by exact_mod_cast (show i + 1 ≤ B by omega)
    linarith

/-! ## La máscara de la raíz y sus átomos -/

theorem fm_vivasRaiz (n : ℕ) : vivas (1 : OrdenFila n) 0 id = range (6*n) \ {2*n, 4*n} := by
  unfold vivas libres
  have : filasRuta (1 : OrdenFila n) 0 = ∅ := by
    unfold filasRuta
    ext i
    simp
  rw [this]
  simp

theorem fm_ejesRaiz (n : ℕ) : ejes n (vivas (1 : OrdenFila n) 0 id) = range (2*n) := by
  rw [fm_vivasRaiz]
  unfold ejes
  ext j
  simp only [mem_filter, mem_sdiff, mem_range, mem_insert, mem_singleton]
  omega

theorem fm_cuatroViva {n : ℕ} (i c : Fin n) : cuatro i c ⊆ vivas (1 : OrdenFila n) 0 id := by
  rw [fm_vivasRaiz]
  intro l hl
  have := i.isLt
  have := c.isLt
  simp only [cuatro, ReinasEnergia.idD, ReinasEnergia.idA, mem_insert, mem_singleton] at hl
  simp only [mem_sdiff, mem_range, mem_insert, mem_singleton]
  omega

/-- En la raíz, los átomos de cuatro líneas que contienen a j son las casillas de j. -/
theorem fm_memTramoD {n j : ℕ} {S : Finset ℕ} :
    S ∈ tramoD (1 : OrdenFila n) 0 id j ↔ ∃ i c : Fin n, S = cuatro i c ∧ j ∈ cuatro i c := by
  unfold tramoD
  rw [mem_filter, memAtomo]
  constructor
  · rintro ⟨⟨_, ⟨i, c, rfl⟩ | ⟨l, _, _, rfl⟩⟩, h4, hj⟩
    · exact ⟨i, c, rfl, hj⟩
    · simp at h4
  · rintro ⟨i, c, rfl, hj⟩
    exact ⟨⟨fm_cuatroViva i c, .inl ⟨i, c, rfl⟩⟩, cardCuatro i c, hj⟩

theorem fm_filaDe {n : ℕ} (i c : Fin n) : filaDe n (cuatro i c) = i.val := by
  have hmem : ∀ l, l ∈ (cuatro i c).filter (fun l => l < n) ↔ l = i.val := by
    intro l
    have := i.isLt
    have := c.isLt
    simp only [cuatro, ReinasEnergia.idD, ReinasEnergia.idA, mem_filter, mem_insert, mem_singleton]
    omega
  have hne : ((cuatro i c).filter (fun l => l < n)).Nonempty := ⟨i.val, (hmem _).mpr rfl⟩
  unfold filaDe
  rw [dif_pos hne]
  exact le_antisymm (min'_le _ _ ((hmem _).mpr rfl))
    (le_min' _ _ _ fun y hy => ((hmem y).mp hy).ge)

theorem fm_colDe {n : ℕ} (i c : Fin n) : colDe n (cuatro i c) = c.val := by
  have hmem : ∀ l, l ∈ (cuatro i c).filter (fun l => n ≤ l ∧ l < 2*n) ↔ l = n + c.val := by
    intro l
    have := i.isLt
    have := c.isLt
    simp only [cuatro, ReinasEnergia.idD, ReinasEnergia.idA, mem_filter, mem_insert, mem_singleton]
    omega
  have hne : ((cuatro i c).filter (fun l => n ≤ l ∧ l < 2*n)).Nonempty :=
    ⟨n + c.val, (hmem _).mpr rfl⟩
  unfold colDe
  rw [dif_pos hne]
  have : ((cuatro i c).filter (fun l => n ≤ l ∧ l < 2*n)).min' hne = n + c.val :=
    le_antisymm (min'_le _ _ ((hmem _).mpr rfl)) (le_min' _ _ _ fun y hy => ((hmem y).mp hy).ge)
  rw [this]
  omega

/-! ## Recuentos de las líneas axiales -/

theorem fm_cuentaEjes (m n : ℕ) (k : Bool × Fin (m+1)) :
    (indiceInicial (range (2*n)) (ejeFis m n) k).card =
      (centrosInicial n (extremo m k.2.val) (extremo m (k.2.val+1))).card := by
  symm
  rcases k with ⟨b, k⟩
  cases b
  · refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [indiceInicial, mem_filter, mem_range, ejeFis]
      refine ⟨by omega, ?_⟩
      rw [if_pos i.isLt, (fm_memCentros k i).mp hi]
    · intro i _ i' _ h
      exact Fin.ext h
    · intro j hj
      simp only [indiceInicial, mem_filter, mem_range, ejeFis] at hj
      by_cases hjn : j < n
      · rw [if_pos hjn] at hj
        exact ⟨⟨j, hjn⟩, (fm_memCentros k ⟨j, hjn⟩).mpr (Prod.mk.inj hj.2).2, rfl⟩
      · rw [if_neg hjn] at hj
        exact absurd (Prod.mk.inj hj.2).1 (by simp)
  · refine card_bij (fun i _ => n + i.val) ?_ ?_ ?_
    · intro i hi
      simp only [indiceInicial, mem_filter, mem_range, ejeFis]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), show n + i.val - n = i.val by omega, (fm_memCentros k i).mp hi]
    · intro i _ i' _ h
      simp only at h
      exact Fin.ext (by omega)
    · intro j hj
      simp only [indiceInicial, mem_filter, mem_range, ejeFis] at hj
      by_cases hjn : j < n
      · rw [if_pos hjn] at hj
        exact absurd (Prod.mk.inj hj.2).1 (by simp)
      · rw [if_neg hjn] at hj
        exact ⟨⟨j - n, by omega⟩, (fm_memCentros k ⟨j - n, by omega⟩).mpr (Prod.mk.inj hj.2).2,
          by simp only; omega⟩

theorem fm_cuentaFila {m n j : ℕ} (hj : j < n) (k : Fin (m+1)) :
    (indiceInicial (tramoD (1 : OrdenFila n) 0 id j) (indiceTramo m n j) k).card =
      (centrosInicial n (extremo m k.val) (extremo m (k.val+1))).card := by
  symm
  refine card_bij (fun c _ => cuatro ⟨j, hj⟩ c) ?_ ?_ ?_
  · intro c hc
    simp only [indiceInicial, mem_filter]
    have hjc : j ∈ cuatro ⟨j, hj⟩ c := (filasOriginales ⟨j, hj⟩ c ⟨j, hj⟩).mpr rfl
    refine ⟨fm_memTramoD.mpr ⟨⟨j, hj⟩, c, rfl, hjc⟩, ?_⟩
    unfold indiceTramo
    rw [if_pos hj, fm_colDe]
    exact (fm_memCentros k c).mp hc
  · intro c _ c' _ h
    exact (cuatroIgual h).2
  · intro S hS
    simp only [indiceInicial, mem_filter] at hS
    obtain ⟨i, c, rfl, hjS⟩ := fm_memTramoD.mp hS.1
    have hi : (⟨j, hj⟩ : Fin n) = i := (filasOriginales i c ⟨j, hj⟩).mp hjS
    subst hi
    refine ⟨c, (fm_memCentros k c).mpr ?_, rfl⟩
    have h2 := hS.2
    unfold indiceTramo at h2
    rwa [if_pos hj, fm_colDe] at h2

theorem fm_cuentaColumna {m n j : ℕ} (hj1 : n ≤ j) (hj2 : j < 2*n) (k : Fin (m+1)) :
    (indiceInicial (tramoD (1 : OrdenFila n) 0 id j) (indiceTramo m n j) k).card =
      (centrosInicial n (extremo m k.val) (extremo m (k.val+1))).card := by
  symm
  have hc : j - n < n := by omega
  have hj : n + (j - n) = j := by omega
  refine card_bij (fun i _ => cuatro i ⟨j - n, hc⟩) ?_ ?_ ?_
  · intro i hi
    simp only [indiceInicial, mem_filter]
    refine ⟨fm_memTramoD.mpr ⟨i, ⟨j - n, hc⟩, rfl, ?_⟩, ?_⟩
    · have h3 := (colOriginal i ⟨j - n, hc⟩ ⟨j - n, hc⟩).mpr rfl
      simp only [hj] at h3
      exact h3
    · unfold indiceTramo
      rw [if_neg (by omega), fm_filaDe]
      exact (fm_memCentros k i).mp hi
  · intro i _ i' _ h
    exact (cuatroIgual h).1
  · intro S hS
    simp only [indiceInicial, mem_filter] at hS
    obtain ⟨i, c, rfl, hjS⟩ := fm_memTramoD.mp hS.1
    have hc' : (⟨j - n, hc⟩ : Fin n) = c :=
      (colOriginal i c ⟨j - n, hc⟩).mp (by simp only [hj]; exact hjS)
    subst hc'
    refine ⟨i, (fm_memCentros k i).mpr ?_, rfl⟩
    have h2 := hS.2
    unfold indiceTramo at h2
    rwa [if_neg (by omega), fm_filaDe] at h2

/-! ## Oblicuas de la raíz -/

theorem fm_lineas {n j : ℕ} (hj : j ∈ lineas n) : j < 6*n ∧ j ≠ 2*n ∧ j ≠ 4*n := by
  simp only [lineas, mem_sdiff, mem_range, mem_insert, mem_singleton] at hj
  omega

/-- La casilla (i, c) está en la oblicua j según la familia de j. -/
theorem fm_obliMem {n j : ℕ} (hj : j ∈ lineas n) (hj2 : 2*n ≤ j) (i c : Fin n) :
    j ∈ cuatro i c ↔
      (if j < 4*n then j + c.val = 3*n + i.val else j = 4*n + i.val + c.val + 1) := by
  have hi := i.isLt
  have hc := c.isLt
  have hl := fm_lineas hj
  simp only [cuatro, ReinasEnergia.idD, ReinasEnergia.idA, mem_insert, mem_singleton]
  split_ifs <;> omega

/-- Las filas de una oblicua forman [id − n, min n id). -/
theorem fm_obliFila {n j : ℕ} (hj : j ∈ lineas n) (hj2 : 2*n ≤ j) {i c : Fin n}
    (h : j ∈ cuatro i c) : idOblicua n j - n ≤ i.val ∧ i.val < min n (idOblicua n j) := by
  rw [fm_obliMem hj hj2] at h
  have hi := i.isLt
  have hc := c.isLt
  unfold idOblicua
  split_ifs at h ⊢ <;> omega

/-- Una oblicua corta a cada fila en una casilla a lo sumo. -/
theorem fm_obliUnica {n j : ℕ} (hj : j ∈ lineas n) (hj2 : 2*n ≤ j) {i c c' : Fin n}
    (h : j ∈ cuatro i c) (h' : j ∈ cuatro i c') : c = c' := by
  rw [fm_obliMem hj hj2] at h h'
  apply Fin.ext
  split_ifs at h h' <;> omega

theorem fm_obliExiste {n j : ℕ} (hj : j ∈ lineas n) (hj2 : 2*n ≤ j) {i : Fin n}
    (h1 : idOblicua n j - n ≤ i.val) (h2 : i.val < min n (idOblicua n j)) :
    ∃ c : Fin n, j ∈ cuatro i c := by
  have hi := i.isLt
  have hl := fm_lineas hj
  unfold idOblicua at h1 h2
  by_cases h4 : j < 4*n
  · rw [if_pos h4] at h1 h2
    refine ⟨⟨3*n + i.val - j, by omega⟩, ?_⟩
    rw [fm_obliMem hj hj2, if_pos h4]
    simp only
    omega
  · rw [if_neg h4] at h1 h2
    refine ⟨⟨j - 4*n - 1 - i.val, by omega⟩, ?_⟩
    rw [fm_obliMem hj hj2, if_neg h4]
    simp only
    omega

/-- El tramo k es la intersección del intervalo k con el dominio de la oblicua. -/
theorem fm_segmento (m n j k : ℕ) (x : ℝ) :
    (segIni m n j k ≤ x ∧ x < segFin m n j k) ↔
      (extremo m k ≤ x ∧ x < extremo m (k+1)) ∧ (inicioOblicua n j ≤ x ∧ x < finOblicua n j) := by
  unfold segFin segIni
  simp only [max_le_iff, lt_max_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases h3 with (h3 | h3) | ⟨h4, h5⟩
    · exact absurd h1 (not_le.mpr h3)
    · exact absurd h2 (not_le.mpr h3)
    · exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩
    exact ⟨⟨h1, h2⟩, Or.inr ⟨h4, h5⟩⟩

theorem fm_segFinUno {m n j : ℕ} (hn : 0 < n) (hj : j ∈ lineas n) (k : Fin (m+1)) :
    segFin m n j k.val ≤ 1 := by
  have he : ∀ k' : ℕ, k' ≤ m + 1 → extremo m k' ≤ 1 := by
    intro k' hk
    unfold extremo
    rw [div_le_one (by positivity)]
    have h : ((k' : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at h
    exact h
  have hl := fm_lineas hj
  have hi : inicioOblicua n j ≤ 1 := by
    unfold inicioOblicua
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast (show idOblicua n j - n ≤ n by unfold idOblicua; split_ifs <;> omega)
  have hk := k.isLt
  unfold segFin segIni
  exact max_le (max_le (he _ (by omega)) hi) ((min_le_left _ _).trans (he _ (by omega)))

/-- Recuento de una oblicua: sus casillas con fila en el tramo k, por su fila. -/
theorem fm_cuentaOblicua {m n j : ℕ} (hn : 0 < n) (hj : j ∈ lineas n) (hj2 : 2*n ≤ j)
    (k : Fin (m+1)) :
    (indiceInicial (tramoD (1 : OrdenFila n) 0 id j)
      (fun S => tramoDe m (centroCasilla n (filaDe n S))) k).card =
      (centrosInicial n (segIni m n j k.val) (segFin m n j k.val)).card := by
  have hlt : ∀ S ∈ tramoD (1 : OrdenFila n) 0 id j, filaDe n S < n := by
    intro S hS
    obtain ⟨i, c, rfl, _⟩ := fm_memTramoD.mp hS
    rw [fm_filaDe]
    exact i.isLt
  have hrow : ∀ i : Fin n, i ∈ centrosInicial n (segIni m n j k.val) (segFin m n j k.val) ↔
      tramoDe m (centroCasilla n i.val) = k ∧
        (idOblicua n j - n ≤ i.val ∧ i.val < min n (idOblicua n j)) := by
    intro i
    have hc := fm_centro i.isLt
    have e1 : i ∈ centrosInicial n (segIni m n j k.val) (segFin m n j k.val) ↔
        segIni m n j k.val ≤ centroCasilla n i.val ∧
          centroCasilla n i.val < segFin m n j k.val := by
      simp [centrosInicial, centroCasilla]
    rw [e1, fm_segmento, fm_tramoDe hc.1.le hc.2, inicioOblicua, finOblicua, fm_centroEn hn,
      fm_centroLt hn]
  unfold indiceInicial
  refine card_bij (fun S hS => ⟨filaDe n S, hlt S (mem_filter.mp hS).1⟩) ?_ ?_ ?_
  · intro S hS
    have hS' := mem_filter.mp hS
    obtain ⟨i, c, rfl, hjS⟩ := fm_memTramoD.mp hS'.1
    have he : (⟨filaDe n (cuatro i c), hlt _ hS'.1⟩ : Fin n) = i := Fin.ext (fm_filaDe i c)
    show (⟨filaDe n (cuatro i c), hlt _ hS'.1⟩ : Fin n) ∈ _
    rw [he, hrow]
    refine ⟨?_, fm_obliFila hj hj2 hjS⟩
    have h2 := hS'.2
    simp only at h2
    rwa [fm_filaDe] at h2
  · intro S hS S' hS' h
    obtain ⟨i, c, rfl, hjS⟩ := fm_memTramoD.mp (mem_filter.mp hS).1
    obtain ⟨i', c', rfl, hjS'⟩ := fm_memTramoD.mp (mem_filter.mp hS').1
    have hii : i = i' := Fin.ext (by
      have h3 := congrArg Fin.val h
      simp only [fm_filaDe] at h3
      exact h3)
    subst hii
    rw [fm_obliUnica hj hj2 hjS hjS']
  · intro i hi
    rw [hrow] at hi
    obtain ⟨c, hc⟩ := fm_obliExiste hj hj2 hi.2.1 hi.2.2
    refine ⟨cuatro i c, mem_filter.mpr ⟨fm_memTramoD.mpr ⟨i, c, rfl, hc⟩, ?_⟩,
      Fin.ext (fm_filaDe i c)⟩
    show tramoDe m (centroCasilla n (filaDe n (cuatro i c))) = k
    rw [fm_filaDe]
    exact hi.1

/-! ## A1 y B2 -/

/-- A1. La partición física cumple la malla inicial con longitudes 1/(m+1). -/
theorem mallaFisica : LeyMallaFisica := by
  intro m n hn
  have hg := guardasFisicas m n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine fm_tramoUnidad k rfl ?_
    congr 1
    ext i
    simp only [indiceInicial, mem_filter, mem_univ, true_and]
    exact (fm_memCentros k i).symm
  · intro T u
    show referencia (cajaFis m T) 1 u = productoInicial (longitudFis m) u
    unfold referencia
    rw [hg.2.1 T]
    simp only [one_pow, mul_one, fm_sumaCaja, productoInicial, longitudFis]
    ring
  · intro k
    show TramoInicial n (indiceInicial (ejes n (vivas 1 0 id)) (ejeFis m n) k).card
      (referencia (margenFis m) 1 k)
    have hN : referencia (margenFis m) 1 k = 1/((m:ℝ)+1) := by
      unfold referencia
      rw [hg.1]
      simp only [one_pow, mul_one]
      exact fm_sumaMargen m k
    rw [hN, fm_ejesRaiz]
    exact fm_tramoUnidad k.2 rfl (fm_cuentaEjes m n k)
  · intro j _ hj k
    show TramoInicial n (indiceInicial (tramoD 1 0 id j) (indiceTramo m n j) k).card
      (referencia (axialFis m n j) 1 k)
    have hF : referencia (axialFis m n j) 1 k = 1/((m:ℝ)+1) := by
      unfold referencia
      rw [hg.2.2.1 j]
      simp only [one_pow, mul_one]
      exact fm_sumaAxial m n j k hj
    rw [hF]
    refine fm_tramoUnidad k rfl ?_
    by_cases h : j < n
    · exact fm_cuentaFila h k
    · exact fm_cuentaColumna (by omega) hj k
  · intro j _ _
    exact le_rfl
  · intro j hj hj2 k
    show TramoInicial n (indiceInicial (tramoD 1 0 id j) (oblicuaFis m n j).I k).card
      ((oblicuaFis m n j).l k)
    rw [(hg.2.2.2 j).1]
    exact ⟨segIni m n j k.val, segFin m n j k.val, le_max_of_le_left (fm_extremoPos _ _),
      le_max_left _ _, fm_segFinUno hn hj k, rfl, fm_cuentaOblicua hn hj hj2 k⟩

/-- B2. Con la partición fija, la discrepancia inicial baja de ρ para n grande
(`precioInicial` con A1). -/
theorem inicioFisico : LeyInicioFisico := by
  intro m ρ hρ
  obtain ⟨N, hN⟩ := exists_nat_gt ((6*((m:ℝ)+1) + 128*((m:ℝ)+1)^4 + 64) / ρ)
  refine ⟨N, fun n hnN hn => ?_⟩
  have h := precioInicial hn (mallaFisica m n hn)
  have hp : (((Dfis m n).p : ℕ) : ℝ) = (m:ℝ) + 1 := by
    show ((m+1 : ℕ) : ℝ) = _
    push_cast
    ring
  rw [hp] at h
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast hnN
  refine h.trans_lt ?_
  rw [div_lt_iff₀ hnR]
  rw [div_lt_iff₀ hρ] at hN
  calc 6*((m:ℝ)+1) + 128*((m:ℝ)+1)^4 + 64 < N * ρ := hN
    _ ≤ n * ρ := mul_le_mul_of_nonneg_right hNn hρ.le
    _ = ρ * n := mul_comm _ _

end
end ReinasFila.Fisico
