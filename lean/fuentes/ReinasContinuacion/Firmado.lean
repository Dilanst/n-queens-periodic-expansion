import ReinasContinuacion.ParcelaMeta
import ReinasContinuacion.Tolerancia
import ReinasContinuacion.Congeladas

/-!
# Pieza 3. Ensamblaje del resto firmado

Pruebas de las leyes de la parte 3 de ParcelaMeta. La coordenada del resto suma las 16 parcelas
firmadas y una línea firmada. Las tres leyes de la parte 1 que se usan (`LeyEncierraCaja`,
`LeySaltoCaja` y `LeyCotaCaja`) entran como hipótesis explícitas.

* `numeroResto`: número de coordenadas, sin hipótesis.
* `leyRestoFirmadoCond`: arranque, dominación, salto 16·24 + 6 = 390 y deriva.
* `firmadasCond`: constantes fijas con `zonaFija`, `umbrales`, `tolReindexa` y `Fintype.equivFin`.
* `cierreFirmadoCond`: criterio de cierre por `cierreRestoTol`.
-/

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-! ## Recuentos -/

theorem numeroResto : LeyNumeroResto := by
  intro n D
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_bool,
    Fintype.card_fin]
  ring

theorem rf_numeroPatrones : Fintype.card Patron = 16 := by
  simp [Fintype.card_finset]

/-- Patrones con algún vértice. -/
theorem rf_numeroLlenos : ((univ : Finset Patron).erase ∅).card = 15 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, rf_numeroPatrones]

/-! ## Linealidad de `cambio` y de `fila` -/

/-- El salto de una suma finita es la suma de los saltos. -/
theorem rf_cambioFin {ι : Type} (s : Finset ι) (g : ι → Vista n → ℝ) (x y : Vista n) :
    cambio (fun v => ∑ i ∈ s, g i v) x y = ∑ i ∈ s, cambio (g i) x y := by
  unfold cambio
  rw [← sum_sub_distrib, mul_sum]

/-- La deriva de una suma finita es la suma de las derivas. -/
theorem rf_filaFin {ι : Type} (s : Finset ι) (X : Proceso n) (π : OrdenFila n) (t : ℕ)
    (z : Posicion n) (g : ι → Vista n → ℝ) (x : Vista n) :
    (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (fun v => ∑ i ∈ s, g i v) x) r) =
      ∑ i ∈ s, ∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (g i) x) r := by
  calc _ = ∑ r ∈ (filasRuta π t)ᶜ, ∑ i ∈ s, fila X π t z (cambio (g i) x) r := by
        refine sum_congr rfl fun r _ => ?_
        unfold fila
        simp only [rf_cambioFin, mul_sum]
        exact sum_comm
    _ = _ := sum_comm

/-- Separación de la coordenada del resto en las parcelas y la línea. -/
theorem rf_resto (D : DatosTC n)
    (i : (Patron → Caja D.p → Bool) × Fin (6*n) × (Fin D.p → Bool)) :
    restoFirmado D i = fun v => (∑ T, cajaFirmada D T (i.1 T) v) +
      (if i.2.1.val ∈ lineas n then lineaVista D i.2.2 i.2.1.val v else 0) := rfl

/-- La parcela sin vértices no supera la discrepancia total, que no es negativa. -/
theorem rf_parcelaTotal (h₁ : LeyEncierraCaja) (D : DatosTC n) (π : OrdenFila n) (t : ℕ)
    (z : Posicion n) :
    parcela D π t z ∅ ≤ totalTC D π t z ∧ 0 ≤ totalTC D π t z := by
  have hpar : ∀ T, 0 ≤ parcela D π t z T := fun T =>
    (abs_nonneg _).trans ((h₁ D T π t z).1 (fun _ => true))
  have h1 : parcela D π t z ∅ ≤ ∑ T, parcela D π t z T :=
    single_le_sum (fun T _ => hpar T) (mem_univ ∅)
  have hpico := (picoLe (S := lineas n) (f := congelada D π t z)).mp le_rfl
  obtain ⟨hd, hm, hs⟩ := divide D π t z
  have h2 : sinMargen D π t z = (∑ T, parcela D π t z T) + pico (lineas n) (congelada D π t z) :=
    rfl
  constructor <;> linarith [hpico.1]

/-! ## El resto firmado cumple SinEjesTol -/

theorem leyRestoFirmadoCond (h₁ : LeyEncierraCaja) (h₂ : LeySaltoCaja) (h₃ : LeyCotaCaja) :
    LeyRestoFirmado := by
  intro n J X D b ρ C c γ U A ε hn hd hb hr hC hA he hz hcv hob hdc hdl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Arranque: la raíz es la vista del orden identidad en t = 0.
    intro i
    have hR : (tablero X b ρ).raiz = vista (1 : OrdenFila n) (0,id) := by
      simp [tablero, vista]
    rw [hR, rf_resto]
    unfold sinMargen
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => (h₁ D T 1 0 id).1 _)
    · split_ifs with hj
      · exact (dominaLineas D hn hob 1 0 id).1 _ hj _
      · rw [abs_zero]
        exact ((picoLe (S := lineas n) (f := congelada D 1 0 id)).mp le_rfl).1
  · -- Dominación: un signo por patrón y la línea que alcanza el máximo.
    intro π t _ z _ _
    have hc := fun T => (h₁ D T π t z).2
    choose s hs using hc
    obtain ⟨j, hj, s', hs'⟩ := (dominaLineas D hn hob π t z).2
    have hj6 : j < 6*n := by
      unfold lineas at hj
      exact mem_range.mp (mem_sdiff.mp hj).1
    refine ⟨(s, ⟨j, hj6⟩, s'), le_of_eq ?_⟩
    rw [rf_resto]
    unfold sinMargen
    dsimp only
    rw [if_pos hj, hs']
    simp only [hs]
  · -- Salto: 16 parcelas con salto ≤ 24 y una línea con salto ≤ 6.
    intro i π t ht z hl _ _ r hr k hk
    have hn' : t < n := ht.trans_le (Nat.sub_le _ _)
    rw [rf_resto, cambioSuma, rf_cambioFin]
    have h1 : |∑ T, cambio (cajaFirmada D T (i.1 T)) (vista π (t,z)) (inserta π t z r k)| ≤ 384 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _T : Patron, (24:ℝ) := sum_le_sum fun T _ => h₂ D T (i.1 T) π hn' z r k hr
        _ = 384 := by rw [sum_const, card_univ, rf_numeroPatrones]; norm_num
    have h2 : |cambio (fun v => if i.2.1.val ∈ lineas n then lineaVista D i.2.2 i.2.1.val v else 0)
        (vista π (t,z)) (inserta π t z r k)| ≤ 6 := by
      by_cases hj : i.2.1.val ∈ lineas n
      · simp only [if_pos hj]
        exact saltoLinea D i.2.2 π hn' z hl r k _ hr hk
      · simp only [if_neg hj]
        unfold cambio
        norm_num
    linarith [abs_add_le (∑ T, cambio (cajaFirmada D T (i.1 T)) (vista π (t,z)) (inserta π t z r k))
      (cambio (fun v => if i.2.1.val ∈ lineas n then lineaVista D i.2.2 i.2.1.val v else 0)
        (vista π (t,z)) (inserta π t z r k))]
  · -- Deriva: T = ∅ por LeyCotaCaja, los otros 15 patrones por DerivaCajas y la línea por
    -- DerivaLineas si está viva y por quietaLinea si no.
    intro i π t ht z hl hs ha
    have hn' : t < n := ht.trans_le (Nat.sub_le _ _)
    have hp := (hz.interior π t ht.le z hl (by rw [hd]; linarith)).1
    obtain ⟨hpt, htot⟩ := rf_parcelaTotal h₁ D π t z
    have hm : (0:ℝ) ≤ ((n-t : ℕ) : ℝ) := Nat.cast_nonneg _
    have hu : 0 ≤ A * totalTC D π t z + ε := add_nonneg (mul_nonneg hA htot) he
    rw [rf_resto, filaSuma, rf_filaFin]
    have hL : |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (fun v =>
        if i.2.1.val ∈ lineas n then lineaVista D i.2.2 i.2.1.val v else 0) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * (A * totalTC D π t z + ε) := by
      by_cases hj : i.2.1.val ∈ lineas n
      · simp only [if_pos hj]
        by_cases hv : i.2.1.val ∈ vivas π t z
        · exact hdl _ hj i.2.2 π t ht z hl hs ha hv
        · rw [sum_eq_zero, abs_zero]
          · exact mul_nonneg hm hu
          intro r hr
          unfold fila
          refine sum_eq_zero fun k _ => ?_
          rw [quietaLinea D i.2.2 π hn' z hl r k _ hr (Or.inl hv), mul_zero]
      · simp only [if_neg hj]
        rw [sum_eq_zero, abs_zero]
        · exact mul_nonneg hm hu
        intro r _
        unfold fila cambio
        simp
    have hV := h₃ hb ht hC hp D hcv (i.1 ∅)
    have hT : ∀ T ∈ (univ : Finset Patron).erase ∅,
        |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (cajaFirmada D T (i.1 T)) (vista π (t,z))) r| ≤
          ((n-t : ℕ) : ℝ) * (A * totalTC D π t z + ε) := fun T hT =>
      hdc T (ne_of_mem_erase hT) (i.1 T) π t ht z hl hs ha
    rw [← add_sum_erase _ _ (mem_univ (∅ : Patron))]
    have hS := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hT)
    rw [sum_const, rf_numeroLlenos, nsmul_eq_mul] at hS
    have hV' : ((n-t : ℕ) : ℝ) * ((4/b) * parcela D π t z ∅ + (4*C/b^2 + 7)/n) ≤
        ((n-t : ℕ) : ℝ) * ((4/b) * totalTC D π t z + (4*C/b^2 + 7)/n) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hpt (by positivity)) _) hm
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (hV.trans hV') hS)) hL).trans (le_of_eq ?_))
    push_cast
    ring

/-! ## Constantes fijas y criterio de cierre -/

/-- Con el acoplamiento estricto queda sitio para una tolerancia positiva más. -/
theorem rf_margen {ε E ρ : ℝ} (hE : 0 < E) (hc : 16 * ε * E < ρ / 4) :
    ∃ δ : ℝ, 0 < δ ∧ (16 * ε + δ) * E < ρ / 4 := by
  refine ⟨(ρ/4 - 16*ε*E) / (2*E), div_pos (by linarith) (by positivity), ?_⟩
  have h : (ρ/4 - 16*ε*E) / (2*E) * E = (ρ/4 - 16*ε*E) / 2 := by
    field_simp
    ring
  rw [add_mul, h]
  linarith

/-- El número de coordenadas es lineal en n, pues 6n ≤ 6 + 4(2n - 1). -/
theorem rf_cuenta {n p P : ℕ} (hn : 0 < n) (hp : p ≤ P) :
    ((2 ^ (16 * p ^ 4) * (6 * n * 2 ^ p) : ℕ) : ℝ) ≤
      (2:ℝ) ^ (16 * P ^ 4 + P) * (6 + 4 * (↑(2 * n - 1) : ℝ)) := by
  have h1 : 2 ^ (16 * p ^ 4) ≤ 2 ^ (16 * P ^ 4) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 4))
  have h2 : 2 ^ p ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hp
  have h3 : 6 * n ≤ 6 + 4 * (2 * n - 1) := by omega
  have h : 2 ^ (16 * p ^ 4) * (6 * n * 2 ^ p) ≤ 2 ^ (16 * P ^ 4 + P) * (6 + 4 * (2 * n - 1)) := by
    rw [pow_add]
    calc 2 ^ (16 * p ^ 4) * (6 * n * 2 ^ p) = 2 ^ (16 * p ^ 4) * 2 ^ p * (6 * n) := by ring
      _ ≤ 2 ^ (16 * P ^ 4) * 2 ^ P * (6 + 4 * (2 * n - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  exact_mod_cast h

/-- La tolerancia de orden 1/n se absorbe en una constante δ > 0 para n grande. La constante de
Perfil es la M > 0 de BaseTC y `(D.oblicua j).p ≤ D.p` sale de `MallaInicial.tamano`. -/
theorem firmadasCond (h₁ : LeyEncierraCaja) (h₂ : LeySaltoCaja) (h₃ : LeyCotaCaja) :
    LeyFirmadas := by
  intro X b ρ J lam cara fuera σ hf hx
  obtain ⟨hb,_,hr,η,C,d₀,E,L,M,ι,γ,α,U,N,_,_,_,_,_,hM,_,_,_,ha,hf⟩ := hf
  obtain ⟨A,ε,P,N₀,hA,he,hc,hx⟩ := hx
  obtain ⟨Z,hZ⟩ := umbrales (K:=388) hr ha
  obtain ⟨δ,hδ,hδE⟩ := rf_margen (Real.exp_pos (2 * (5/b + 16*A + 1))) hc
  obtain ⟨Z',hZ'⟩ := exists_nat_gt ((4*M/b^2 + 7) / δ)
  refine ⟨4/b + 16*A, 390, (2:ℝ) ^ (16 * P ^ 4 + P), 16*ε + δ, P, N+N₀+Z+Z', by positivity,
    by norm_num, by positivity, by positivity, ?_, ?_⟩
  · have h : 1/b + (4/b + 16*A) + 1 = 5/b + 16*A + 1 := by ring
    rw [h]
    exact hδE
  intro n hn hp
  obtain ⟨D₀,hh⟩ := hf n (by omega) hp
  obtain ⟨_,hk⟩ := hZ n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  obtain ⟨D,L',hd,hu,hi,hv,hc',hcv,hdc,hdl⟩ := hx n (by omega) hp
  have hs := leyRestoFirmadoCond h₁ h₂ h₃ hp hd hb hr hM.le hA he hz hcv hi.tamano hdc hdl
  have hn0 : (0:ℝ) < n := by exact_mod_cast hp
  have htol : 16*ε + (4*M/b^2 + 7)/n ≤ 16*ε + δ := by
    have h1 : (4*M/b^2 + 7)/δ < n := hZ'.trans_le (by exact_mod_cast (show Z' ≤ n by omega))
    rw [div_lt_iff₀ hδ] at h1
    have h2 : (4*M/b^2 + 7)/n ≤ δ := by
      rw [div_le_iff₀ hn0]
      linarith
    linarith
  refine ⟨D, L', _, fun i => restoFirmado D ((Fintype.equivFin _).symm i), hd, hu, hi, ?_, hv, hc',
    tolReindexa (Fintype.equivFin _).symm htol hs⟩
  rw [numeroResto D]
  exact rf_cuenta hp hu

section Cierre
open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

/-- Del resto sólo quedan las dos derivas físicas. -/
theorem cierreFirmadoCond (h₁ : LeyEncierraCaja) (h₂ : LeySaltoCaja) (h₃ : LeyCotaCaja) :
    LeyCierreFirmado := by
  intro X a ρ J lam cara fuera σ P det M₂ E L b 𝔠 c₂ α lado x F T T₀ hj hf hx hi h0 ho hr
  exact cierreRestoTol hj hf (firmadasCond h₁ h₂ h₃ hf hx) hi h0 ho hr

end Cierre

end
end ReinasFila
