import ReinasContinuacion.ParcelaMeta
import ReinasFila.Suma
import ReinasDiscrepancia.Congela
import ReinasDiscrepancia.Ejes
import ReinasDiscrepancia.Masas
import ReinasTrayecto.Cambio
import ReinasTrayecto.Variacion
import ReinasTrayecto.Objetivo

/-!
# Parte 2. Máximo de las líneas congeladas

Pruebas de las leyes de la parte 2 de ParcelaMeta: encierro de los valores firmados,
dependencia sólo de la historia, lectura en la vista, inserción como vista de otro orden,
transiciones quietas, salto acotado por 6 y dominación del máximo de las líneas.
-/

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Signos -/

/-- Un signo de intervalo vale 1 o -1. -/
theorem lc_absSigno {m : ℕ} (s : Fin m → Bool) (k : ℕ) : |signoTramo s k| = 1 := by
  unfold signoTramo
  split_ifs <;> norm_num

/-- Una suma firmada no supera la suma de los valores absolutos. -/
theorem lc_sumaFirmada {m : ℕ} {ι : Type} [Fintype ι] (s : Fin m → Bool) (g : ι → ℕ)
    (a : ι → ℝ) : |∑ k, signoTramo s (g k) * a k| ≤ ∑ k, |a k| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  rw [abs_mul, lc_absSigno, one_mul]

/-- Con m ≤ p, los signos de p intervalos pueden seguir el signo de m términos. -/
theorem lc_eligeSigno {m p : ℕ} (hm : m ≤ p) (a : Fin m → ℝ) :
    ∃ s : Fin p → Bool, ∀ k : Fin m, signoTramo s k.val * a k = |a k| := by
  refine ⟨fun i => if h : i.val < m then decide (0 ≤ a ⟨i.val,h⟩) else true, fun k => ?_⟩
  have hk : k.val < p := lt_of_lt_of_le k.isLt hm
  unfold signoTramo
  rw [dif_pos hk]
  by_cases ha : 0 ≤ a k
  · simp [ha, abs_of_nonneg ha]
  · simp [ha, abs_of_neg (not_le.mp ha)]

theorem encierraActiva : LeyEncierraActiva := by
  intro n D π t z j
  constructor
  · intro s
    unfold activaFirmada activaTC
    split_ifs with hj
    · exact lc_sumaFirmada s _ _
    · exact lc_sumaFirmada s _ _
  · intro ho
    unfold activaFirmada activaTC
    by_cases hj : j < 2*n
    · simp only [if_pos hj]
      obtain ⟨s, hs⟩ := lc_eligeSigno le_rfl (fun k : Fin D.p =>
        observaOblicua (tramoD π t z j) (D.indice j) n k - referencia (D.F j) (fraccion n t) k)
      exact ⟨s, by unfold errorPart; exact sum_congr rfl fun k _ => hs k⟩
    · simp only [if_neg hj]
      obtain ⟨s, hs⟩ := lc_eligeSigno (ho (le_of_not_gt hj)) (fun k : Fin (D.oblicua j).p =>
        observaOblicua (tramoD π t z j) (D.oblicua j).I n k -
          objetivo (D.oblicua j) (fraccion n t) k)
      exact ⟨s, by unfold difLinea; exact sum_congr rfl fun k _ => hs k⟩

/-! ## Recursión de los valores congelados -/

theorem lc_congeladaCero {n : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) (π : OrdenFila n)
    (z : Posicion n) (j : ℕ) : congeladaFirmada D s π 0 z j = activaFirmada D s π 0 z j := rfl

theorem lc_congeladaSucc {n : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) (π : OrdenFila n)
    (t : ℕ) (z : Posicion n) (j : ℕ) :
    congeladaFirmada D s π (t+1) z j = if j ∈ vivas π (t+1) z then activaFirmada D s π (t+1) z j
      else congeladaFirmada D s π t (restringe π t z) j := rfl

/-- Con la línea viva, el valor firmado congelado es el activo. -/
theorem lc_estaViva {n t : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) {π : OrdenFila n}
    {z : Posicion n} {j : ℕ} (hv : j ∈ vivas π t z) :
    congeladaFirmada D s π t z j = activaFirmada D s π t z j := by
  cases t with
  | zero => rfl
  | succ t => rw [lc_congeladaSucc, if_pos hv]

/-- Las dos recursiones toman siempre la misma rama. -/
theorem encierraCongelada : LeyEncierraCongelada := by
  intro n D π t
  induction t with
  | zero =>
    intro z j
    simpa only [lc_congeladaCero, congelada] using encierraActiva D π 0 z j
  | succ t ih =>
    intro z j
    by_cases hv : j ∈ vivas π (t+1) z
    · simpa only [lc_congeladaSucc, congelada, if_pos hv] using encierraActiva D π (t+1) z j
    · simpa only [lc_congeladaSucc, congelada, if_neg hv] using ih (restringe π t z) j

/-- Misma prueba que historiaTC. -/
theorem historiaFirmada : LeyHistoriaFirmada := by
  intro n t D s π π' z z' hp hz
  have incl (σ τ : OrdenFila n) (h : ∀ i : Fin n, i.val < t → σ i = τ i)
      (u : ℕ) (hu : u ≤ t) : filasRuta σ u ⊆ filasRuta τ u := by
    intro i hi
    have hs : (σ.symm i).val < u := (mem_filter.mp hi).2
    have he : τ.symm i = σ.symm i := by
      apply τ.injective
      rw [τ.apply_symm_apply, ← h (σ.symm i) (hs.trans_le hu), σ.apply_symm_apply]
    exact mem_filter.mpr ⟨mem_univ _, by rw [he]; exact hs⟩
  have hf (u : ℕ) (hu : u ≤ t) : filasRuta π u = filasRuta π' u :=
    Subset.antisymm (incl π π' hp u hu) (incl π' π (fun i hi => (hp i hi).symm) u hu)
  have hv (u : ℕ) (hu : u ≤ t) (x y : Posicion n)
      (hx : ∀ i ∈ filasRuta π u, x i = y i) : vivas π u x = vivas π' u y := by
    have hb : (filasRuta π u).biUnion (fun i => cuatro i (x i)) =
        (filasRuta π u).biUnion (fun i => cuatro i (y i)) := by
      refine biUnion_congr rfl ?_
      intro i hi
      rw [hx i hi]
    unfold vivas libres
    rw [← hf u hu, hb]
  -- Se comparan todos los instantes anteriores, donde pudo congelarse la línea.
  have hc (u : ℕ) : u ≤ t → ∀ x y : Posicion n, (∀ i ∈ filasRuta π u, x i = y i) →
      congeladaFirmada D s π u x = congeladaFirmada D s π' u y := by
    induction u with
    | zero =>
      intro hu x y hx
      funext j
      simp only [lc_congeladaCero, activaFirmada, tramoD, hv 0 hu x y hx]
    | succ u ih =>
      intro hu x y hx
      have hu' := Nat.le_of_succ_le hu
      have hr : congeladaFirmada D s π u (restringe π u x) =
          congeladaFirmada D s π' u (restringe π' u y) := by
        apply ih hu'
        intro i hi
        have hi' : i ∈ filasRuta π' u := by rw [← hf u hu']; exact hi
        simp only [restringe, if_pos hi, if_pos hi']
        exact hx i (filasIncluidas π (Nat.le_succ u) hi)
      funext j
      simp only [lc_congeladaSucc, activaFirmada, tramoD, hv (u+1) hu x y hx, hr]
  intro j
  exact congrFun (hc t le_rfl z z' hz) j

/-! ## Lectura en la vista e inserción -/

theorem leyLineaVista : LeyLineaVista := by
  intro n D s j π a
  have h : ∃ σ, vista σ (vista π a).1 = vista π a := ⟨π, rfl⟩
  rw [lineaVista, dif_pos h]
  exact historiaFirmada D s (prefijoVista rfl h.choose_spec) (fun _ _ => rfl) j

/-- Se intercambia r con la fila t del orden; el prefijo no cambia. -/
theorem insertaVista : LeyInsertaVista := by
  intro n t π ht z r hr
  have hr' : r ∉ filasRuta π t := mem_compl.mp hr
  set σ : OrdenFila n := Equiv.swap r (π ⟨t,ht⟩) * π with hσ
  have h1 : ∀ i : Fin n, i.val < t → σ i = π i := by
    intro i hi
    have ha : π i ≠ r := by
      intro he
      apply hr'
      rw [← he]
      exact mem_filter.mpr ⟨mem_univ _, by simpa using hi⟩
    have hb : π i ≠ π ⟨t,ht⟩ := by
      intro he
      have := congrArg Fin.val (π.injective he)
      simp only at this
      omega
    simp only [hσ, Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_of_ne_of_ne ha hb
  have h2 : σ ⟨t,ht⟩ = r := by
    simp only [hσ, Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_right _ _
  refine ⟨σ, h1, h2, fun k => ?_⟩
  unfold ReinasFila.inserta vista coloca
  rw [h2]
  refine Prod.ext rfl ?_
  funext i
  dsimp only
  by_cases hi : i.val < t
  · rw [if_pos hi, if_pos (by omega : i.val < t+1), h1 i hi]
  by_cases hi' : i.val = t
  · have he : i = ⟨t,ht⟩ := Fin.ext hi'
    subst he
    simp [h2]
  · rw [if_neg hi, if_neg hi', if_neg (by omega : ¬ i.val < t+1)]

/-- Datos de una inserción leída con un orden σ del mismo prefijo y σ t = r. -/
theorem lc_hijo {n t : ℕ} {π : OrdenFila n} (ht : t < n) {z : Posicion n} {r : Fin n}
    {σ : OrdenFila n} (h1 : ∀ i : Fin n, i.val < t → σ i = π i) (h2 : σ ⟨t,ht⟩ = r)
    (k : Fin n) :
    vivas σ t z = vivas π t z ∧
    vivas σ (t+1) (coloca σ t ht z k) = vivas π t z \ cuatro r k ∧
    (∀ i ∈ filasRuta σ t, restringe σ t (coloca σ t ht z k) i = z i) := by
  have hf : filasRuta σ t = filasRuta π t := filasIguales h1
  refine ⟨?_, ?_, ?_⟩
  · unfold vivas libres
    rw [hf]
  · unfold vivas
    rw [ReinasTrayecto.inserta, h2]
    unfold libres
    rw [hf]
    ext x
    simp only [mem_sdiff]
    tauto
  · intro i hi
    have hi' : i ≠ σ ⟨t,ht⟩ := ReinasPaso.filaDistinta ht hi
    simp only [restringe, if_pos hi, coloca, Function.update_of_ne hi']

/-! ## Transiciones quietas y saltos -/

/-- Si la línea no sigue viva en el hijo, éste conserva el valor del padre. -/
theorem quietaLinea : LeyQuietaLinea := by
  intro n t D s π ht z _ r k j hr hj
  obtain ⟨σ, h1, h2, h3⟩ := insertaVista π ht z r hr
  obtain ⟨_, hviv, hres⟩ := lc_hijo ht h1 h2 k
  have hno : j ∉ vivas σ (t+1) (coloca σ t ht z k) := by
    rw [hviv]
    rcases hj with hj | hj
    · exact fun h => hj (mem_sdiff.mp h).1
    · exact fun h => (mem_sdiff.mp h).2 hj
  unfold ReinasFila.cambio
  rw [h3 k, leyLineaVista, leyLineaVista]
  dsimp only
  rw [lc_congeladaSucc, if_neg hno, historiaFirmada D s h1 hres j, sub_self, mul_zero]

/-- Versión firmada de variacion: se pierden a lo sumo tres casillas y se mueven los objetivos. -/
theorem lc_variacionFirmada {m l n : ℕ} {S T : Finset (Finset ℕ)} (s : Fin m → Bool)
    (I : Finset ℕ → Fin l) (F G : Fin l → ℝ) (hn : 0 < n) (h : T ⊆ S)
    (hc : (S \ T).card ≤ 3) :
    |(∑ k : Fin l, signoTramo s k.val * (observaOblicua T I n k - G k)) -
      ∑ k : Fin l, signoTramo s k.val * (observaOblicua S I n k - F k)| ≤
      3/(n:ℝ) + ∑ k, |F k - G k| := by
  have h3 : ((S \ T).card:ℝ) ≤ 3 := by exact_mod_cast hc
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ k : Fin l, |signoTramo s k.val * (observaOblicua T I n k - G k) -
          signoTramo s k.val * (observaOblicua S I n k - F k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin l, (|observaOblicua T I n k - observaOblicua S I n k| + |F k - G k|) := by
        refine sum_le_sum fun k _ => ?_
        rw [← mul_sub, abs_mul, lc_absSigno, one_mul]
        have he : observaOblicua T I n k - G k - (observaOblicua S I n k - F k) =
            (observaOblicua T I n k - observaOblicua S I n k) + (F k - G k) := by ring
        rw [he]
        exact abs_add_le _ _
    _ = ((S \ T).card:ℝ)/n + ∑ k, |F k - G k| := by
        rw [sum_add_distrib, ReinasTrayecto.saltoOblicua I hn h]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)) le_rfl

/-- Línea viva en el hijo: 3 casillas y 3/n de referencia. En otro caso, quietaLinea. -/
theorem saltoLinea : LeySaltoLinea := by
  intro n t D s π ht z hz r k j hr hk
  by_cases hq : j ∉ vivas π t z ∨ j ∈ cuatro r k
  · rw [quietaLinea D s π ht z hz r k j hr hq, abs_zero]
    norm_num
  obtain ⟨hv, hc⟩ : j ∈ vivas π t z ∧ j ∉ cuatro r k := by
    simpa only [not_or, not_not] using hq
  obtain ⟨σ, h1, h2, h3⟩ := insertaVista π ht z r hr
  obtain ⟨hvt, hviv, _⟩ := lc_hijo ht h1 h2 k
  have hf : filasRuta σ t = filasRuta π t := filasIguales h1
  have hv' : j ∈ vivas σ (t+1) (coloca σ t ht z k) := by
    rw [hviv]
    exact mem_sdiff.mpr ⟨hv, hc⟩
  have hzσ : ParcialLegal σ t z := by
    have he : restringe σ t z = restringe π t z := by
      funext i
      simp only [restringe, hf]
    refine ⟨he.trans hz.1, ?_⟩
    rw [hf]
    exact hz.2
  have hkσ : k ∈ columnas σ t ht z := by
    unfold columnas
    rw [hf, h2]
    exact hk
  have hn : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hpadre : activaFirmada D s π t z j = activaFirmada D s σ t z j := by
    unfold activaFirmada tramoD
    rw [hvt]
  unfold ReinasFila.cambio
  rw [h3 k, leyLineaVista, leyLineaVista]
  dsimp only
  rw [lc_estaViva D s hv', lc_estaViva D s hv, hpadre, abs_mul, abs_of_pos hnr]
  suffices hd : |activaFirmada D s σ (t+1) (coloca σ t ht z k) j - activaFirmada D s σ t z j| ≤
      3/(n:ℝ) + 3/(n:ℝ) by
    calc (n:ℝ) * _ ≤ (n:ℝ) * (3/(n:ℝ) + 3/(n:ℝ)) := mul_le_mul_of_nonneg_left hd hnr.le
      _ = 6 := by field_simp; ring
  unfold activaFirmada
  by_cases hj : j < 2*n
  · simp only [if_pos hj]
    obtain ⟨hsub, hcard⟩ := cambioEje ht hzσ hkσ rfl hj hv'
    refine (lc_variacionFirmada s (D.indice j) (referencia (D.F j) (fraccion n t))
      (referencia (D.F j) (fraccion n (t+1))) hn hsub hcard).trans (add_le_add le_rfl ?_)
    exact (mezcla (D.F j) ht).trans (le_of_eq (by norm_num))
  · simp only [if_neg hj]
    obtain ⟨hsub, hcard⟩ := ReinasTrayecto.cambio ht hzσ hkσ rfl (le_of_not_gt hj) hv'
    exact (lc_variacionFirmada s (D.oblicua j).I (objetivo (D.oblicua j) (fraccion n t))
      (objetivo (D.oblicua j) (fraccion n (t+1))) hn hsub hcard).trans
      (add_le_add le_rfl (pasoObjetivo (D.oblicua j) ht))

/-! ## Dominación del máximo -/

/-- El máximo se alcanza en una línea, pues lineas n no es vacía y congelada ≥ 0. -/
theorem dominaLineas : LeyDominaLineas := by
  intro n D hn ho π t z
  have hpos : ∀ j, 0 ≤ congelada D π t z j := fun j =>
    (abs_nonneg _).trans ((encierraCongelada D π t z j).1 (fun _ => true))
  have hpico := (picoLe (S := lineas n) (f := congelada D π t z)).mp le_rfl
  refine ⟨fun j hj s => ?_, ?_⟩
  · rw [leyLineaVista]
    exact ((encierraCongelada D π t z j).1 s).trans (hpico.2 j hj)
  · have hne : (lineas n).Nonempty := ⟨0, by
      unfold lineas
      simp only [mem_sdiff, mem_range, mem_insert, mem_singleton]
      omega⟩
    obtain ⟨j, hj, hmax⟩ := exists_max_image (lineas n) (congelada D π t z) hne
    have hp : pico (lineas n) (congelada D π t z) = congelada D π t z j :=
      le_antisymm (picoLe.mpr ⟨hpos j, hmax⟩) (hpico.2 j hj)
    obtain ⟨s, hs⟩ := (encierraCongelada D π t z j).2 (ho j hj)
    exact ⟨j, hj, s, by rw [leyLineaVista, hp]; exact hs⟩

end
end ReinasFila
