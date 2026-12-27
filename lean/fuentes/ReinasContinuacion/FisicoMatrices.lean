import ReinasContinuacion.B3Meta
import ReinasMascara.Gap
import ReinasMascara.Axial
import ReinasDiscrepancia.Cuarta
import ReinasDiscrepancia.Signos
import ReinasDiscrepancia.Rectas
import ReinasDiscrepancia.Vacio
import ReinasTrayecto.Rayleigh
import ReinasTrayecto.Coerciva
import ReinasGanancia.InversaEstable

/-!
# Matrices

Pruebas de ocho leyes enunciadas en `B3Meta.lean`, todas incondicionales (no usan leyes de otras partes).

* G1. `doeblin : LeyDoeblin`. Prueba de Schur para V − a/m ≥ 0 con Cauchy–Schwarz con pesos.
* G3. `dieciseis : LeyDieciseis`. Desarrollo de ∏(P − V) en los dieciséis patrones de vértices.
* G4. `degenerados : LeyDegenerados`. Las cuaternas no ordinarias caen en cuatro familias de
  colisiones (`colision`, `sinChoque`), cada una con a lo sumo m³ cuadros; se obtiene 4τ⁴/m ≤ 8τ⁴/m.
* G7. `segundaPatrones : LeySegundaPatrones`. Las tres líneas de `reconstruyeTC`.
* G8. `gapAxialAprox : LeyGapAxialAprox`. `gapAxial` con sumas a distancia ε de 1; da incluso
  (γ − 2ε)Σx² + (γ − ε)Σy².
* G9. `gapCompletoAprox : LeyGapCompletoAprox`. `gapCompleto` con márgenes ≤ 1 + ε.
* N0. `coercivaBrecha : LeyCoercivaBrecha`. La prueba de `proyectada` sin `Banda`, con `rayleigh`.
* N1. `inversaLocal : LeyInversaLocal`. Y = D⁻¹ − D⁻¹TD⁻¹ + D⁻¹(TYT)D⁻¹ y coercividad en cada
  fila de T.

Se reutilizan de la biblioteca `cruzAxial`, `energiaSeparada`, `lecturaCuadratica`,
`margenPorCuadrados`, `rayleigh`, `segundaSuma`, `trazaSignos`, `colision`, `sinChoque`, `extDos` y
`contraccionFila`; `fz_proyectada`, `fz_familia` y `fz_energiaSuperior` adaptan `proyectada`,
`perdidaTC` y `energiaSuperior`.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## G1. Brecha de Doeblin -/

/-- Con U = V − a/m ≥ 0, las sumas de U son ≤ 1 + ε − a y, sobre vectores centrados, V y U actúan
igual. La prueba de Schur da ‖Uz‖² ≤ (1 + ε − a)²‖z‖². -/
theorem doeblin : LeyDoeblin := by
  intro m V a ε hm _ hV hr hc haε z hz
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let U : Fin m → Fin m → ℝ := fun i j => V i j - a / m
  have hU (i j : Fin m) : 0 ≤ U i j := sub_nonneg.mpr (hV i j)
  have hcte : (∑ _j : Fin m, a / (m:ℝ)) = a := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hUr (i : Fin m) : (∑ j, U i j) ≤ 1 + ε - a := by
    simp only [U, sum_sub_distrib, hcte]
    linarith [hr i]
  have hUc (j : Fin m) : (∑ i, U i j) ≤ 1 + ε - a := by
    simp only [U, sum_sub_distrib, hcte]
    linarith [hc j]
  have hVz (i : Fin m) : (∑ j, V i j * z j) = ∑ j, U i j * z j := by
    simp only [U, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  have hk : 0 ≤ 1 + ε - a := sub_nonneg.mpr haε
  -- Cauchy–Schwarz con los pesos U i j de la fila i.
  have hcs (i : Fin m) : (∑ j, U i j * z j)^2 ≤ (1 + ε - a) * ∑ j, U i j * (z j)^2 := by
    have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun j => U i j * z j)
      (f := fun j => U i j) (g := fun j => U i j * (z j)^2) (fun j _ => hU i j)
      (fun j _ => mul_nonneg (hU i j) (sq_nonneg _)) (fun j _ => by ring)
    exact h.trans (mul_le_mul_of_nonneg_right (hUr i)
      (sum_nonneg fun j _ => mul_nonneg (hU i j) (sq_nonneg _)))
  -- Las columnas cierran la prueba de Schur.
  have htot : (∑ i, ∑ j, U i j * (z j)^2) ≤ (1 + ε - a) * ∑ j, (z j)^2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hUc j) (sq_nonneg _)
  simp only [hVz]
  calc (∑ i, (∑ j, U i j * z j)^2) ≤ ∑ i, (1 + ε - a) * ∑ j, U i j * (z j)^2 :=
        sum_le_sum fun i _ => hcs i
    _ = (1 + ε - a) * ∑ i, ∑ j, U i j * (z j)^2 := by rw [mul_sum]
    _ ≤ (1 + ε - a) * ((1 + ε - a) * ∑ j, (z j)^2) := mul_le_mul_of_nonneg_left htot hk
    _ = (1 - (a - ε))^2 * ∑ j, (z j)^2 := by ring

/-! ## G3. Los dieciséis patrones -/

/-- Suma sobre los cuadros: dos filas (i, k) y dos columnas (j, l), en el orden de `cuatroTraza`. -/
theorem fz_sumaCuadro {m : ℕ} (f : Cuadro m → ℝ) :
    (∑ x : Cuadro m, f x) = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m,
      f ((Equiv.boolArrowEquivProd (Fin m)).symm (i, k),
        (Equiv.boolArrowEquivProd (Fin m)).symm (j, l)) := by
  rw [Fintype.sum_prod_type, ← (Equiv.boolArrowEquivProd (Fin m)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [← (Equiv.boolArrowEquivProd (Fin m)).symm.sum_comp, Fintype.sum_prod_type]

/-- La traza cuarta es la suma sobre los cuadros del producto de sus cuatro vértices. -/
theorem fz_trazaCuadro {m : ℕ} (E : Fin m → Fin m → ℝ) :
    cuatroTraza E = ∑ x : Cuadro m, ∏ p : Esquina, E (x.1 p.1) (x.2 p.2) := by
  rw [fz_sumaCuadro]
  unfold cuatroTraza
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Equiv.boolArrowEquivProd_symm_apply]
  ring

/-- (−1)^|Tᶜ| = (−1)^|T|, porque |T| + |Tᶜ| = 4. -/
theorem fz_signoCompl (T : Patron) : (-1:ℝ) ^ Tᶜ.card = ReinasDiscrepancia.signo T := by
  unfold ReinasDiscrepancia.signo
  have h4 : Fintype.card Esquina = 4 := rfl
  have hc := card_compl T
  rw [h4] at hc
  have hT : T.card ≤ 4 := (card_le_univ T).trans_eq h4
  rw [hc]
  interval_cases (T.card) <;> norm_num

/-- Desarrollo de un producto de cuatro diferencias: f en los vértices de T, g en los demás. -/
theorem fz_productoSignos (f g : Esquina → ℝ) :
    (∏ p : Esquina, (f p - g p)) =
      ∑ T : Patron, ReinasDiscrepancia.signo T * ∏ p : Esquina, (if p ∈ T then f p else g p) := by
  have h := Fintype.prod_add f (fun p => -g p)
  simp only [← sub_eq_add_neg] at h
  rw [h]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_neg, ← fz_signoCompl T, ← prod_mul_prod_compl T]
  rw [prod_congr rfl (fun p hp => if_pos hp),
    prod_congr rfl (fun p hp => if_neg (mem_compl.mp hp))]
  ring

/-- G3: identidad exacta, cuadro a cuadro. -/
theorem dieciseis : LeyDieciseis := by
  intro m P V
  rw [fz_trazaCuadro]
  simp only [valorPatron, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact fz_productoSignos (fun p => P (x.1 p.1) (x.2 p.2)) (fun p => V (x.1 p.1) (x.2 p.2))

/-! ## G4. Cuaternas degeneradas -/

/-- Cada familia de colisiones, leída a través de numeraciones inyectivas, tiene a lo sumo m³
cuadros: tres coordenadas determinan la cuarta (como en `perdidaTC`). -/
theorem fz_familia {n m : ℕ} (R G : Fin m → Fin n) (hR : Function.Injective R)
    (hG : Function.Injective G) (e : Bool × Bool) :
    ((univ : Finset (Cuadro m)).filter
      (fun x => colision ((R ∘ x.1, G ∘ x.2) : Cuadro n) e)).card ≤ m^3 := by
  have he (f : Cuadro m → Fin m × Fin m × Fin m)
      (h : ∀ x y : Cuadro m, colision ((R ∘ x.1, G ∘ x.2) : Cuadro n) e →
        colision ((R ∘ y.1, G ∘ y.2) : Cuadro n) e → f x = f y → x = y) :
      ((univ : Finset (Cuadro m)).filter
        (fun x => colision ((R ∘ x.1, G ∘ x.2) : Cuadro n) e)).card ≤ m^3 := by
    calc
      _ ≤ (univ : Finset (Fin m × Fin m × Fin m)).card := by
        apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
        exact fun x hx y hy => h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      _ = _ := by simp [pow_succ, mul_assoc]
  rcases e with ⟨a, b⟩
  cases a
  · cases b
    · -- Filas repetidas.
      apply he (fun x => (x.1 true, x.2 false, x.2 true))
      intro x y hx hy hf
      simp only [colision, Function.comp_apply, Prod.mk.injEq] at hx hy hf
      exact Prod.ext (extDos false (hR (hx.trans ((congrArg R hf.1).trans hy.symm))) hf.1)
        (extDos false hf.2.1 hf.2.2)
    · -- Columnas repetidas.
      apply he (fun x => (x.2 true, x.1 false, x.1 true))
      intro x y hx hy hf
      simp only [colision, Function.comp_apply, Prod.mk.injEq] at hx hy hf
      exact Prod.ext (extDos false hf.2.1 hf.2.2)
        (extDos false (hG (hx.trans ((congrArg G hf.1).trans hy.symm))) hf.1)
  · -- Choque de diferencias entre vértices opuestos: la primera fila queda determinada.
    apply he (fun x => (x.1 true, x.2 b, x.2 (!b)))
    intro x y hx hy hf
    simp only [Prod.mk.injEq] at hf
    refine Prod.ext (extDos false ?_ hf.1) (extDos b hf.2.1 hf.2.2)
    apply hR
    apply Fin.ext
    simp only [colision, Function.comp_apply] at hx hy
    rw [hf.1, hf.2.1, hf.2.2] at hx
    have hb := (G (y.2 b)).isLt
    simp only [ReinasEnergia.idD, Fin.ext_iff] at hx hy
    omega

/-- Todo conjunto de cuadros no ordinarios tiene a lo sumo 4m³ elementos. -/
theorem fz_cardDegenerados {n m : ℕ} (R G : Fin m → Fin n) (hR : Function.Injective R)
    (hG : Function.Injective G) (S : Finset (Cuadro m))
    (hS : ∀ x ∈ S, ¬ ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n)) : S.card ≤ 4 * m^3 := by
  let F := fun e => (univ : Finset (Cuadro m)).filter
    (fun x => colision ((R ∘ x.1, G ∘ x.2) : Cuadro n) e)
  have hsub : S ⊆ univ.biUnion F := by
    intro x hx
    by_contra h
    exact hS x hx (sinChoque fun e he =>
      h (mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩))
  apply (card_le_card hsub).trans
  simpa using card_biUnion_le_card_mul univ F (m^3) (fun e _ => fz_familia R G hR hG e)

/-- G4: cada término pesa ≤ (τ/m)⁴ y hay ≤ 4m³ términos. -/
theorem degenerados : LeyDegenerados := by
  intro n m R G W τ hm hτ hR hG hW
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hterm (x : Cuadro m) : |∏ p : Esquina, W p (x.1 p.1) (x.2 p.2)| ≤ (τ / m)^4 := by
    rw [abs_prod]
    calc ∏ p : Esquina, |W p (x.1 p.1) (x.2 p.2)| ≤ ∏ _p : Esquina, τ / (m:ℝ) :=
          prod_le_prod (fun p _ => abs_nonneg _) (fun p _ => hW p _ _)
      _ = (τ / m)^4 := by rw [prod_const]; rfl
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hterm x).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ 4 * (m:ℝ)^3) (by positivity)) ?_
  · exact_mod_cast fz_cardDegenerados R G hR hG _ (fun x hx => (mem_filter.mp hx).2)
  calc 4 * (m:ℝ)^3 * (τ / m)^4 = 4 * τ^4 / m := by field_simp; ring
    _ ≤ 8 * τ^4 / m := by
      apply div_le_div_of_nonneg_right _ hm'.le
      nlinarith [pow_nonneg hτ 4]

/-! ## G7. De `PorPatrones` a la segunda singular -/

/-- G7: las tres líneas de `reconstruyeTC` (`segundaSuma` y `trazaSignos`). -/
theorem segundaPatrones : LeySegundaPatrones := by
  intro n t D π z P γ h
  obtain ⟨V, E, v, c, w, δ, e, r, g, hP, hV, hg, hr, h1, he, hv, hw, hc⟩ := h
  rw [hP, hg]
  exact segundaSuma hV hr h1 (trazaSignos he hv hw hc)

/-! ## G8. Brecha axial con sumas aproximadas -/

/-- Desarrollo de la forma axial sin suponer sumas unidad (variante de `abreAxial`). -/
theorem fz_abreAxial {m : ℕ} (p : Fin m → Fin m → ℝ) (x y : Fin m → ℝ) :
    (∑ i, ∑ j, p i j * (x i + y j)^2) =
      (∑ i, (∑ j, p i j) * (x i)^2) + (∑ j, (∑ i, p i j) * (y j)^2) +
        2 * ∑ i, x i * ∑ j, p i j * y j := by
  have h (i j : Fin m) : p i j * (x i + y j)^2 =
      p i j * (x i)^2 + p i j * (y j)^2 + 2 * (x i * (p i j * y j)) := by ring
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [sum_comm (f := fun i j => p i j * (y j)^2)]
  simp only [← sum_mul]

/-- Término cruzado con la media: si |s − 1| ≤ ε, 2bx·s ≥ 2bx − ε(b² + x²). -/
theorem fz_cruceLineal {b x s ε : ℝ} (hs : |s - 1| ≤ ε) :
    2 * b * x - ε * (b^2 + x^2) ≤ 2 * b * x * s := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  have hA : 0 ≤ b^2 + x^2 + 2 * b * x := by nlinarith [sq_nonneg (b + x)]
  have hB : 0 ≤ b^2 + x^2 - 2 * b * x := by nlinarith [sq_nonneg (b - x)]
  nlinarith [mul_nonneg hA (show 0 ≤ ε + (s - 1) by linarith),
    mul_nonneg hB (show 0 ≤ ε - (s - 1) by linarith)]

/-- G8: se centra y con la media b de y, como en `gapAxial`; el cruce centrado es `cruzAxial` y el
resto pierde ε(mb² + Σx²). Si γ − 4ε ≤ 0 la cota es trivial. -/
theorem gapAxialAprox : LeyGapAxialAprox := by
  intro m p γ ε hm _ hγ1 hε hp hr hc hs x y he
  have hX0 : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ ∑ j, (y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ ∑ i, ∑ j, p i j * (x i + y j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hp i j) (sq_nonneg _)
  rcases le_or_lt (γ - 4*ε) 0 with hg | hg
  · exact (mul_nonpos_of_nonpos_of_nonneg hg (add_nonneg hX0 hY0)).trans hR
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (m:ℝ) * b = ∑ j, y j :=
    ⟨(∑ j, y j) / m, mul_div_cancel₀ _ hm'.ne'⟩
  let z : Fin m → ℝ := fun j => y j - b
  have hz : (∑ j, z j) = 0 := by
    simp only [z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hb,
      sub_self]
  have hZ : (∑ j, (z j)^2) = (∑ j, (y j)^2) - (m:ℝ) * b^2 := by
    have hyj (j : Fin m) : (z j)^2 = (y j)^2 - 2*b*y j + b^2 := by simp only [z]; ring
    simp only [hyj, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hb]
    ring
  -- Términos diagonales: las sumas son ≥ 1 − ε.
  have h1 : (1 - ε) * (∑ i, (x i)^2) ≤ ∑ i, (∑ j, p i j) * (x i)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by linarith [(abs_le.mp (hr i)).1]) (sq_nonneg _)
  have h2 : (1 - ε) * (∑ j, (y j)^2) ≤ ∑ j, (∑ i, p i j) * (y j)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (by linarith [(abs_le.mp (hc j)).1]) (sq_nonneg _)
  -- Término cruzado: parte centrada más parte de la media.
  have hd (i : Fin m) : (∑ j, p i j * y j) = (∑ j, p i j * z j) + b * ∑ j, p i j := by
    simp only [z, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have hcz := cruzAxial hγ1 hs x z hz
  have hcross : (∑ i, x i * ∑ j, p i j * y j) =
      (∑ i, x i * ∑ j, p i j * z j) + ∑ i, b * x i * (∑ j, p i j) := by
    simp only [hd, mul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring
  have hlin : 2 * (m:ℝ) * b^2 - ε * ((m:ℝ) * b^2 + ∑ i, (x i)^2) ≤
      2 * ∑ i, b * x i * (∑ j, p i j) := by
    have hsum := sum_le_sum (s := univ) fun i _ => fz_cruceLineal (b := b) (x := x i) (hr i)
    simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have hxy : (∑ i, x i) = (m:ℝ) * b := by rw [he, hb]
    rw [mul_sum]
    have e2 : (∑ i, 2 * b * x i * ∑ j, p i j) = ∑ i, 2 * (b * x i * ∑ j, p i j) :=
      sum_congr rfl fun i _ => by ring
    rw [hxy, e2] at hsum
    linarith only [hsum]
  have hmb : 0 ≤ (m:ℝ) * b^2 := by positivity
  rw [fz_abreAxial, hcross]
  rw [hZ] at hcz
  nlinarith [mul_nonneg hε hX0, mul_nonneg hε hY0,
    mul_nonneg (show 0 ≤ 3 - γ - ε by linarith) hmb]

/-! ## G9. Brecha completa con márgenes aproximados -/

/-- `energiaSuperior` con márgenes ≤ 1 + ε en lugar de iguales a 1. -/
theorem fz_energiaSuperior {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ} {ε : ℝ}
    (hq : ∀ i, 0 ≤ q i) (ht : ∀ i, (a i).card ≤ 4)
    (hm : ∀ j, ReinasMascara.margen a univ q j ≤ 1 + ε) (v : Fin r → ℝ) :
    ReinasMascara.energia a univ q v ≤ 4 * (1 + ε) * (∑ j, (v j)^2) := by
  calc
    _ ≤ 4 * (∑ i, q i * ∑ j ∈ a i, (v j)^2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (lecturaCuadratica v i (ht i)) (hq i)
    _ = 4 * ∑ j, ReinasMascara.margen a univ q j * (v j)^2 := by rw [margenPorCuadrados]
    _ ≤ 4 * ∑ j, (1 + ε) * (v j)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hm j) (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [← mul_sum, mul_assoc]

/-- G9: la prueba de `gapCompleto`, donde la igualdad de márgenes sólo entraba en la cota superior
de la energía, que pasa a 4(1 + ε)Σv². -/
theorem gapCompletoAprox : LeyGapCompletoAprox := by
  intro r s a q g O c γ ε hc hγ hε hq ht hm ho ha v hv
  have hsum : (∑ j, (v j)^2) =
      (∑ j, (ReinasMascara.parte Oᶜ v j)^2) + ∑ j, (ReinasMascara.parte O v j)^2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ O <;> simp [ReinasMascara.parte, hj]
  have hA := ha v hv
  have hO := ho v
  have h1 := energiaSeparada (a := a) hq O v
  have h2 := fz_energiaSuperior hq ht hm (ReinasMascara.parte O v)
  have h3 := mul_le_mul_of_nonneg_left hO (by linarith : (0:ℝ) ≤ 8 * (1 + ε))
  have hh : γ * (∑ j, (ReinasMascara.parte Oᶜ v j)^2) ≤
      2 * ReinasMascara.energia a univ q v +
        8 * (1 + ε) * (∑ j, (ReinasMascara.parte O v j)^2) := by
    linarith only [hA, h1, h2]
  rw [hsum, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*c + 8*(1+ε) + γ)]
  linarith only [mul_le_mul_of_nonneg_left hh hc.le, mul_le_mul_of_nonneg_left hO hγ.le, h3]

/-! ## N0. Coercividad desde la brecha -/

/-- `proyectada` sin la estructura `Banda`: sólo usa la lectura nula de g y la brecha. -/
theorem fz_proyectada {r s : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {g : Fin r → ℝ}
    {γ : ℝ} (hn : ∀ i, ReinasMascara.lectura a g i = 0)
    (hb : ReinasMascara.brecha a univ univ p g γ) (hg : (∑ i, g i ^ 2) ≠ 0) (v : Fin r → ℝ) :
    min γ 1 * (∑ i, v i ^ 2) ≤
      ReinasMascara.energia a univ p v + (∑ i, g i * v i)^2 / (∑ i, g i ^ 2) := by
  let q := ∑ i, g i ^ 2
  let u := ∑ i, g i * v i
  let t := u / q
  let w (i : Fin r) := v i - t * g i
  have ht : t * q = u := div_mul_cancel₀ u hg
  have hw : (∑ i, g i * w i) = 0 := by
    calc
      _ = ∑ i, (g i * v i - t * g i ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp only [w]
        ring
      _ = u - t * q := by rw [sum_sub_distrib, ← mul_sum]
      _ = 0 := by rw [ht, sub_self]
  have he : ReinasMascara.energia a univ p w = ReinasMascara.energia a univ p v := by
    unfold ReinasMascara.energia
    refine sum_congr rfl fun i _ => ?_
    have hl : ReinasMascara.lectura a w i =
        ReinasMascara.lectura a v i - t * ReinasMascara.lectura a g i := by
      unfold ReinasMascara.lectura
      dsimp only [w]
      rw [sum_sub_distrib, mul_sum]
    rw [hl, hn i, mul_zero, sub_zero]
  have hgap := hb w ⟨fun i hi => (hi (mem_univ i)).elim, hw⟩
  rw [he] at hgap
  have hq : t ^ 2 * q = u ^ 2 / q := by
    apply (eq_div_iff hg).mpr
    rw [← ht]
    ring
  have norma : (∑ i, v i ^ 2) = (∑ i, w i ^ 2) + u ^ 2 / q := by
    calc
      _ = ∑ i, (w i ^ 2 + (2*t) * (g i * w i) + t ^ 2 * g i ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp only [w]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hw, mul_zero, add_zero, ← hq]
  rw [norma, mul_add]
  refine add_le_add (le_trans ?_ hgap) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun i _ => sq_nonneg (w i))
  · have hq0 : 0 ≤ q := sum_nonneg fun i _ => sq_nonneg (g i)
    exact mul_le_of_le_one_left (div_nonneg (sq_nonneg u) hq0) (min_le_right _ _)

/-- N0: la forma de `corregida` es la de `rayleigh`. -/
theorem coercivaBrecha : LeyCoercivaBrecha := by
  intro r s a q g γ _ hn hg hb v
  have he : (∑ i, ∑ j, v i * ReinasTrayecto.corregida a q g i j * v j) =
      ∑ i, (∑ j, (ReinasMascara.cruce a univ q i j + g i * g j / (∑ k, g k ^ 2)) * v j) * v i := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold ReinasTrayecto.corregida
    ring
  rw [he, rayleigh]
  exact fz_proyectada hn hb hg v

/-! ## N1. Inversa local en norma de filas -/

/-- Forma cuadrática leída por columnas: Σ_a Σ_b w_a W_ab w_b = Σ_b (wW)_b w_b. -/
theorem fz_formaVec {r : ℕ} (W : Matrix (Fin r) (Fin r) ℝ) (w : Fin r → ℝ) :
    (∑ a, ∑ b, w a * W a b * w b) = ∑ b, (Matrix.vecMul w W) b * w b := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul]
  rfl

/-- Una matriz coerciva es invertible: xW = 0 obliga a κΣx² ≤ 0 (patrón de `inversionFinita`). -/
theorem fz_unidad {r : ℕ} {W : Matrix (Fin r) (Fin r) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ v : Fin r → ℝ, κ * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * W i j * v j) : IsUnit W := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y hxy
  have h0 : Matrix.vecMul (x - y) W = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hxy
  have hs := hc (x - y)
  rw [fz_formaVec, h0] at hs
  simp only [Pi.zero_apply, zero_mul, sum_const_zero] at hs
  have hs0 : (∑ i, ((x - y) i)^2) = 0 :=
    le_antisymm (by nlinarith [hs]) (sum_nonneg fun i _ => sq_nonneg _)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((x - y) i))).mp hs0 i (mem_univ i)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hi)

/-- N1 (`eq:inverse-local`). Con W = D + T, D la diagonal: Y = D⁻¹ − D⁻¹TD⁻¹ + D⁻¹(TYT)D⁻¹.
La fila i de TYT es wT con w = T_i Y, y wW = T_i; la coercividad da κ²Σw² ≤ ΣT_ik² ≤ τβ, luego
Σ|w| ≤ √(rτβ)/κ y Σ_j |(TYT)_ij| ≤ β√(rτβ)/κ. La simetría de W no hace falta. -/
theorem inversaLocal : LeyInversaLocal := by
  intro r W κ τ β hκ hτ hβ _ hc hd ht hb
  obtain ⟨u, hu⟩ := fz_unidad hκ hc
  set Y : Matrix (Fin r) (Fin r) ℝ := ↑u⁻¹ with hYdef
  have hYW : Y * W = 1 := by rw [hYdef, ← hu]; exact u.inv_val
  have hWY : W * Y = 1 := by rw [hYdef, ← hu]; exact u.val_inv
  refine ⟨Y, hYW, hWY, ?_⟩
  -- Parte diagonal D, su inversa Di y parte fuera de la diagonal T.
  set d : Fin r → ℝ := fun i => W i i with hddef
  set Di : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i => (d i)⁻¹) with hDidef
  set D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal d with hDdef
  set T : Matrix (Fin r) (Fin r) ℝ := W - D with hTdef
  have hd0 (i : Fin r) : 0 < d i := by have := (hd i).1; simp only [hddef]; linarith
  have hdi (i : Fin r) : |(d i)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (hd0 i)), inv_le_comm₀ (hd0 i) (by norm_num)]
    have := (hd i).1
    simp only [hddef]
    linarith
  have hDiD : Di * D = 1 := by
    rw [hDidef, hDdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ (hd0 i).ne')
  have hDDi : D * Di = 1 := by
    rw [hDidef, hDdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (hd0 i).ne')
  have hWDT : W = D + T := by rw [hTdef, add_sub_cancel]
  -- Las dos ecuaciones de la inversa y su combinación.
  have h1 : Y = Di - Di * T * Y := by
    have e : Di * (W * Y) = Di := by rw [hWY, mul_one]
    rw [hWDT, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hDiD, Matrix.one_mul,
      ← Matrix.mul_assoc] at e
    exact eq_sub_of_add_eq e
  have h2 : Y = Di - Y * T * Di := by
    have e : (Y * W) * Di = Di := by rw [hYW, Matrix.one_mul]
    rw [hWDT, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Y D Di, hDDi, Matrix.mul_one] at e
    exact eq_sub_of_add_eq e
  have hY : Y = Di - Di * T * Di + Di * (T * Y * T) * Di := by
    have e : Di - Di * T * Di + Di * (T * Y * T) * Di = Di - Di * T * (Di - Y * T * Di) := by
      noncomm_ring
    rw [e, ← h2]
    exact h1
  -- Entradas y filas de Di · A · Di.
  have hent (A : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
      (Di * A * Di) i j = (d i)⁻¹ * A i j * (d j)⁻¹ := by
    rw [hDidef, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hfila (A : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
      (∑ j, |(Di * A * Di) i j|) ≤ 4 * ∑ j, |A i j| := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [hent, abs_mul, abs_mul]
    have h3 := mul_le_mul (hdi i) (le_refl |A i j|) (abs_nonneg _) (by norm_num)
    have h4 := mul_le_mul h3 (hdi j) (abs_nonneg _) (by positivity)
    linarith only [h4]
  have hDi (i : Fin r) : (∑ j, |Di i j|) ≤ 2 := by
    have e : (∑ j, |Di i j|) = |(d i)⁻¹| := by
      rw [hDidef]
      simp only [Matrix.diagonal_apply]
      rw [sum_congr rfl (fun j _ => show |(if i = j then (d i)⁻¹ else 0)| =
        (if i = j then |(d i)⁻¹| else 0) by split_ifs <;> simp)]
      rw [sum_ite_eq univ i (fun _ => |(d i)⁻¹|), if_pos (mem_univ i)]
    rw [e]
    exact hdi i
  -- Entradas de T: nula en la diagonal, la de W fuera de ella.
  have hTii (i : Fin r) : T i i = 0 := by
    rw [hTdef, Matrix.sub_apply, hDdef, Matrix.diagonal_apply_eq, hddef, sub_self]
  have hTij (i j : Fin r) (h : i ≠ j) : T i j = W i j := by
    rw [hTdef, Matrix.sub_apply, hDdef, Matrix.diagonal_apply_ne _ h, sub_zero]
  have hTe (i k : Fin r) : |T i k| ≤ τ := by
    by_cases h : i = k
    · rw [← h, hTii, abs_zero]
      exact hτ
    · rw [hTij i k h]
      exact ht i k h
  have hTf : ReinasGanancia.Filas T β := by
    intro i
    rw [← add_sum_erase univ (fun j => |T i j|) (mem_univ i), hTii, abs_zero, zero_add]
    rw [sum_congr rfl (fun j hj => by rw [hTij i j (Ne.symm (ne_of_mem_erase hj))])]
    exact hb i
  have hT2 (i : Fin r) : (∑ k, (T i k)^2) ≤ τ * β := by
    calc (∑ k, (T i k)^2) ≤ ∑ k, τ * |T i k| := by
          refine sum_le_sum fun k _ => ?_
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hTe i k) (abs_nonneg _)
      _ = τ * ∑ k, |T i k| := by rw [mul_sum]
      _ ≤ τ * β := mul_le_mul_of_nonneg_left (hTf i) hτ
  -- El término T·Y·T, con la coercividad en w = T_i Y.
  have hM (i : Fin r) : (∑ j, |(T * Y * T) i j|) ≤ β * (Real.sqrt ((r:ℝ) * τ * β) / κ) := by
    set w : Fin r → ℝ := Matrix.vecMul (T i) Y with hwdef
    have hrow (j : Fin r) : (T * Y * T) i j = Matrix.vecMul w T j := by
      rw [hwdef, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      rfl
    have hwW : Matrix.vecMul w W = T i := by
      rw [hwdef, Matrix.vecMul_vecMul, hYW, Matrix.vecMul_one]
    set N := ∑ l, (w l)^2 with hNdef
    have hN0 : 0 ≤ N := sum_nonneg fun l _ => sq_nonneg (w l)
    have hcoer := hc w
    rw [fz_formaVec, hwW] at hcoer
    have hP : (∑ b, T i b * w b)^2 ≤ (∑ b, (T i b)^2) * N :=
      sum_mul_sq_le_sq_mul_sq univ (T i) w
    have hN : κ^2 * N ≤ τ * β := by
      rcases hN0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact mul_nonneg hτ hβ
      · have hQ : (κ * N)^2 ≤ (τ * β) * N := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ κ * N) hcoer 2
          exact this.trans (hP.trans (mul_le_mul_of_nonneg_right (hT2 i) h0.le))
        have h5 : κ^2 * N * N ≤ τ * β * N := by nlinarith [hQ]
        exact le_of_mul_le_mul_right h5 h0
    have hS2 : (∑ l, |w l|)^2 ≤ (r:ℝ) * N := by
      have h6 := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun l => |w l|)
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, sq_abs] at h6
      exact h6
    have hS : (∑ l, |w l|) ≤ Real.sqrt ((r:ℝ) * τ * β) / κ := by
      rw [le_div_iff₀ hκ]
      have h0 : 0 ≤ (∑ l, |w l|) * κ := mul_nonneg (sum_nonneg fun l _ => abs_nonneg _) hκ.le
      rw [← abs_of_nonneg h0]
      apply Real.abs_le_sqrt
      have h7 := mul_le_mul_of_nonneg_left hS2 (sq_nonneg κ)
      have h8 := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg r : (0:ℝ) ≤ r)
      nlinarith [h7, h8]
    calc (∑ j, |(T * Y * T) i j|) = ∑ j, |Matrix.vecMul w T j| := by simp only [hrow]
      _ ≤ (∑ l, |w l|) * β := ReinasGanancia.contraccionFila hTf w
      _ ≤ (Real.sqrt ((r:ℝ) * τ * β) / κ) * β := mul_le_mul_of_nonneg_right hS hβ
      _ = _ := mul_comm _ _
  -- Cota de las filas de Y.
  intro i
  have hYe (j : Fin r) :
      |Y i j| ≤ |Di i j| + |(Di * T * Di) i j| + |(Di * (T * Y * T) * Di) i j| := by
    have e := congrFun (congrFun hY i) j
    rw [Matrix.add_apply, Matrix.sub_apply] at e
    rw [e]
    have k1 := neg_abs_le (Di i j)
    have k2 := le_abs_self (Di i j)
    have k3 := neg_abs_le ((Di * T * Di) i j)
    have k4 := le_abs_self ((Di * T * Di) i j)
    have k5 := neg_abs_le ((Di * (T * Y * T) * Di) i j)
    have k6 := le_abs_self ((Di * (T * Y * T) * Di) i j)
    rw [abs_le]
    constructor <;> linarith
  calc (∑ j, |Y i j|)
      ≤ ∑ j, (|Di i j| + |(Di * T * Di) i j| + |(Di * (T * Y * T) * Di) i j|) :=
        sum_le_sum fun j _ => hYe j
    _ = (∑ j, |Di i j|) + (∑ j, |(Di * T * Di) i j|) +
          ∑ j, |(Di * (T * Y * T) * Di) i j| := by
        rw [sum_add_distrib, sum_add_distrib]
    _ ≤ 2 + 4 * β + 4 * (β * (Real.sqrt ((r:ℝ) * τ * β) / κ)) := by
        have h9 := hfila T i
        have h10 := hfila (T * Y * T) i
        have h11 := mul_le_mul_of_nonneg_left (hTf i) (by norm_num : (0:ℝ) ≤ 4)
        have h12 := mul_le_mul_of_nonneg_left (hM i) (by norm_num : (0:ℝ) ≤ 4)
        linarith only [hDi i, h9, h10, h11, h12]
    _ = 2 + 4 * β + 4 * β * Real.sqrt ((r:ℝ) * τ * β) / κ := by ring

end
end ReinasFila.Fisico
