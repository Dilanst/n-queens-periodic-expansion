import ReinasContinuacion.ParcelaMeta
import ReinasFila.Atomos
import ReinasFila.Columna

/-!
# Parcelas firmadas: pruebas de la parte 1

* Lectura de las líneas vivas en la vista y tras una inserción.
* Cuadros sin vértices tras una jugada, dominación y salto de las parcelas firmadas.
* Intercambio de sumas del patrón vacío, masa de los vértices legales y resto de Taylor.
* Ley exacta de la deriva del patrón vacío y su cota antes del corte.
-/

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-! ## Lectura en la vista -/

theorem leyVivasVista : LeyVivasVista := by
  intro n π a
  unfold vivasVista vivas libres
  rw [leidasVista]
  rfl

theorem vivasInserta : LeyVivasInserta := by
  intro n t π ht z r k hr
  have hr' : r ∉ filasRuta π t := mem_compl.mp hr
  have e1 : (inserta π t z r k).1.2 = Function.update z r k := rfl
  have e2 : (filasRuta π t).biUnion (fun i => cuatro i (Function.update z r k i)) =
      (filasRuta π t).biUnion (fun i => cuatro i (z i)) := by
    refine biUnion_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (fun e : i = r => hr' (e ▸ hi))]
  unfold vivasVista vivas libres
  rw [leidasInserta π ht z r k, biUnion_insert, e1, Function.update_self, e2]
  ext j
  simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, mem_range]
  tauto

theorem pc_leeCaja (D : DatosTC n) (T : Patron) (s : Caja D.p → Bool) (π : OrdenFila n)
    (t : ℕ) (z : Posicion n) :
    cajaFirmada D T s (vista π (t,z)) = ∑ u, signoCaja s u *
      (observaOblicua (cuadros n (vivas π t z) T) (caja D) (n^4) u -
        referencia (D.R T) (fraccion n t) u) := by
  unfold cajaFirmada
  rw [leyVivasVista]
  rfl

theorem pc_leeInserta (D : DatosTC n) (T : Patron) (s : Caja D.p → Bool) {t : ℕ}
    (π : OrdenFila n) (ht : t < n) (z : Posicion n) (r k : Fin n) (hr : r ∈ (filasRuta π t)ᶜ) :
    cajaFirmada D T s (inserta π t z r k) = ∑ u, signoCaja s u *
      (observaOblicua (cuadros n (vivas π t z \ cuatro r k) T) (caja D) (n^4) u -
        referencia (D.R T) (fraccion n (t+1)) u) := by
  unfold cajaFirmada
  rw [vivasInserta π ht z r k hr]
  rfl

/-! ## Cuadros sin vértices, dominación y salto -/

theorem cuadrosVacio : LeyCuadrosVacio := by
  intro n L r k
  ext x
  simp only [cuadros, mem_filter, mem_univ, true_and, mem_sdiff, filasOriginales, colOriginal]
  constructor
  · rintro ⟨ho, h1, h2, -⟩
    exact ⟨⟨ho, fun a => (h1 a).1, fun b => (h2 b).1, fun p hp => by simp at hp⟩,
      fun a => (h1 a).2, fun b => (h2 b).2⟩
  · rintro ⟨⟨ho, h1, h2, -⟩, h3, h4⟩
    exact ⟨ho, fun a => ⟨h1 a, h3 a⟩, fun b => ⟨h2 b, h4 b⟩, fun p hp => by simp at hp⟩

theorem pc_absSigno {p : ℕ} (s : Caja p → Bool) (u : Caja p) : |signoCaja s u| = 1 := by
  unfold signoCaja
  split <;> simp

theorem encierraCaja : LeyEncierraCaja := by
  intro n D T π t z
  constructor
  · intro s
    rw [pc_leeCaja]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold parcela errorPart
    apply sum_le_sum
    intro u _
    rw [abs_mul, pc_absSigno, one_mul]
  · let f : Caja D.p → ℝ := fun u =>
      observaOblicua (cuadros n (vivas π t z) T) (caja D) (n^4) u -
        referencia (D.R T) (fraccion n t) u
    refine ⟨fun u => decide (0 ≤ f u), ?_⟩
    rw [pc_leeCaja]
    unfold parcela errorPart
    apply sum_congr rfl
    intro u _
    change signoCaja (fun u => decide (0 ≤ f u)) u * f u = |f u|
    by_cases h : 0 ≤ f u
    · simp only [signoCaja, decide_eq_true h, if_true, one_mul, abs_of_nonneg h]
    · simp only [signoCaja, decide_eq_false h, Bool.false_eq_true, if_false,
        abs_of_neg (lt_of_not_ge h)]
      ring

theorem pc_totalCajas (D : DatosTC n) (R : Finset (Cuadro n)) :
    (∑ u, observaOblicua R (caja D) (n^4) u) = (R.card:ℝ)/((n^4:ℕ):ℝ) := by
  have hp : (R : Set (Cuadro n)).MapsTo (caja D) (univ : Finset (Caja D.p)) :=
    fun _ _ => mem_univ _
  unfold observaOblicua
  rw [card_eq_sum_card_fiberwise hp, Nat.cast_sum, sum_div]

theorem saltoCaja : LeySaltoCaja := by
  intro n t D T s π ht z r k hr
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN : (0:ℝ) < ((n^4:ℕ):ℝ) := by exact_mod_cast pow_pos (show 0 < n by omega) 4
  set S := cuadros n (vivas π t z) T
  set S' := cuadros n (vivas π t z \ cuatro r k) T
  have hsub : S' ⊆ S := (rectas (vivas π t z) T r k).1
  have hcard : ((S \ S').card : ℝ) ≤ 12 * (n:ℝ)^3 := by
    exact_mod_cast (rectas (vivas π t z) T r k).2
  have mono (u : Caja D.p) :
      observaOblicua S' (caja D) (n^4) u ≤ observaOblicua S (caja D) (n^4) u :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub)))
      (Nat.cast_nonneg _)
  have hm := mezcla (D.R T) ht
  norm_num at hm
  have hdif : (∑ u, (observaOblicua S (caja D) (n^4) u - observaOblicua S' (caja D) (n^4) u))
      ≤ 12 / n := by
    rw [sum_sub_distrib, pc_totalCajas, pc_totalCajas, ← sub_div,
      ← Nat.cast_sub (card_le_card hsub), ← card_sdiff hsub]
    rw [div_le_div_iff₀ hN hn]
    push_cast
    nlinarith
  unfold cambio
  rw [pc_leeInserta D T s π ht z r k hr, pc_leeCaja, ← sum_sub_distrib, abs_mul, abs_of_pos hn]
  have hterm (u : Caja D.p) :
      |signoCaja s u * (observaOblicua S' (caja D) (n^4) u -
          referencia (D.R T) (fraccion n (t+1)) u) -
        signoCaja s u * (observaOblicua S (caja D) (n^4) u - referencia (D.R T) (fraccion n t) u)|
      ≤ (observaOblicua S (caja D) (n^4) u - observaOblicua S' (caja D) (n^4) u) +
        |referencia (D.R T) (fraccion n t) u - referencia (D.R T) (fraccion n (t+1)) u| := by
    rw [← mul_sub, abs_mul, pc_absSigno, one_mul]
    calc _ = |(observaOblicua S' (caja D) (n^4) u - observaOblicua S (caja D) (n^4) u) +
          (referencia (D.R T) (fraccion n t) u - referencia (D.R T) (fraccion n (t+1)) u)| := by
            ring_nf
      _ ≤ _ := abs_add _ _
      _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr (mono u))]; ring
  calc (n:ℝ) * |∑ u, _| ≤ (n:ℝ) * ∑ u, ((observaOblicua S (caja D) (n^4) u -
        observaOblicua S' (caja D) (n^4) u) +
        |referencia (D.R T) (fraccion n t) u - referencia (D.R T) (fraccion n (t+1)) u|) :=
        mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => hterm u))
          hn.le
    _ ≤ (n:ℝ) * (12 / n + 12 / n) := by
        rw [sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add hdif hm) hn.le
    _ = 24 := by field_simp; ring

/-! ## Resto de Taylor de x⁴ -/

theorem cuartaPaso : LeyCuartaPaso := by
  intro n t ht w hw
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (1:ℝ) ≤ ((n-t:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n - t by omega)
  have hmn : ((n-t:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
  have e0 : fraccion n t = ((n-t:ℕ):ℝ)/n := rfl
  have e1 : fraccion n (t+1) = (((n-t:ℕ):ℝ) - 1)/n := by
    unfold fraccion
    rw [show n - (t+1) = (n - t) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n - t), Nat.cast_one]
  set m : ℝ := ((n-t:ℕ):ℝ)
  have key : (n:ℝ) * (w * fraccion n (t+1) ^ 4 - w * fraccion n t ^ 4) +
      4 * w * fraccion n t ^ 3 = w * (6*m^2 - 4*m + 1) / (n:ℝ)^3 := by
    rw [e0, e1]
    field_simp
    ring
  rw [key]
  have hpos : 0 ≤ 6*m^2 - 4*m + 1 := by nlinarith [sq_nonneg (2*m-1)]
  have hle : 6*m^2 - 4*m + 1 ≤ 7*(n:ℝ)^2 := by nlinarith
  constructor
  · exact div_nonneg (mul_nonneg hw hpos) (by positivity)
  · calc w * (6*m^2 - 4*m + 1) / (n:ℝ)^3 ≤ w * (7*(n:ℝ)^2) / (n:ℝ)^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hw) (by positivity)
      _ = 7 * w / n := by field_simp; ring

/-! ## Intercambio de sumas del patrón vacío -/

theorem pc_filaLibre {π : OrdenFila n} {t : ℕ} {z : Posicion n} {i : Fin n}
    (h : i.val ∈ vivas π t z) : i ∈ (filasRuta π t)ᶜ := by
  rw [mem_compl]
  intro hi
  exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_biUnion.mpr ⟨i, hi, by simp [cuatro]⟩)

theorem pc_colLibre {π : OrdenFila n} {t : ℕ} {z : Posicion n} {k : Fin n}
    (h : n + k.val ∈ vivas π t z) : k ∈ ((filasRuta π t).image z)ᶜ := by
  rw [mem_compl]
  intro hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_biUnion.mpr ⟨i, hi, by simp [cuatro]⟩)

/-- Las filas y columnas de un cuadro vivo son libres. -/
theorem pc_ejesCuadro {π : OrdenFila n} {t : ℕ} {z : Posicion n} {x : Cuadro n} {T : Patron}
    (hx : x ∈ cuadros n (vivas π t z) T) :
    ordinario x ∧ (∀ a, x.1 a ∈ (filasRuta π t)ᶜ) ∧
      ∀ e, x.2 e ∈ ((filasRuta π t).image z)ᶜ := by
  obtain ⟨ho, h1, h2, -⟩ := (mem_filter.mp hx).2
  exact ⟨ho, fun a => pc_filaLibre (h1 a), fun e => pc_colLibre (h2 e)⟩

/-- Indicador de un cuadro que pierde su fila o su columna. -/
theorem pc_indicador (x : Cuadro n) (hx : ordinario x) (r k : Fin n) :
    (1:ℝ) - (if (∀ a, x.1 a ≠ r) ∧ ∀ e, x.2 e ≠ k then 1 else 0) =
      (∑ a : Bool, if x.1 a = r then (1:ℝ) else 0) +
        (∑ e : Bool, if x.2 e = k then (1:ℝ) else 0) -
      ∑ a : Bool, ∑ e : Bool, (if x.1 a = r then (1:ℝ) else 0) * (if x.2 e = k then 1 else 0) := by
  obtain ⟨h1, h2, -, -⟩ := hx
  have a1 : ¬ (x.1 true = r ∧ x.1 false = r) := fun h =>
    Bool.noConfusion (h1 (h.1.trans h.2.symm))
  have a2 : ¬ (x.2 true = k ∧ x.2 false = k) := fun h =>
    Bool.noConfusion (h2 (h.1.trans h.2.symm))
  clear h1 h2
  simp only [Fintype.sum_bool, Bool.forall_bool]
  by_cases p1 : x.1 true = r <;> by_cases p2 : x.1 false = r <;>
    by_cases p3 : x.2 true = k <;> by_cases p4 : x.2 false = k <;>
    simp [p1, p2, p3, p4] at a1 a2 ⊢

/-- La diferencia de recuentos de una caja como suma de indicadores. -/
theorem pc_resta (D : DatosTC n) (L : Finset ℕ) (u : Caja D.p) (r k : Fin n) :
    ((((cuadros n L ∅).filter (fun x => caja D x = u)).card : ℝ) -
      (((cuadros n (L \ cuatro r k) ∅).filter (fun x => caja D x = u)).card : ℝ)) =
    ∑ x ∈ (cuadros n L ∅).filter (fun x => caja D x = u),
      ((∑ a : Bool, if x.1 a = r then (1:ℝ) else 0) +
        (∑ e : Bool, if x.2 e = k then (1:ℝ) else 0) -
      ∑ a : Bool, ∑ e : Bool, (if x.1 a = r then (1:ℝ) else 0) * (if x.2 e = k then 1 else 0)) := by
  rw [cuadrosVacio, filter_comm]
  set S := (cuadros n L ∅).filter (fun x => caja D x = u)
  have h1 : ((S.filter (fun x => (∀ a, x.1 a ≠ r) ∧ ∀ e, x.2 e ≠ k)).card : ℝ) =
      ∑ x ∈ S, if (∀ a, x.1 a ≠ r) ∧ ∀ e, x.2 e ≠ k then (1:ℝ) else 0 := by
    rw [card_filter]
    push_cast
    rfl
  have h2 : (S.card : ℝ) = ∑ x ∈ S, (1:ℝ) := by simp
  rw [h1, h2, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have ho : ordinario x := ((mem_filter.mp (mem_filter.mp hx).1).2).1
  exact pc_indicador x ho r k

section Margenes
variable {π : OrdenFila n} {z : Posicion n} {q : Peso}

theorem pc_filaUno (hp : Perfil π t z q C c γ) (i : Fin n) (hi : i ∈ (filasRuta π t)ᶜ) :
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r,
      q (cuatro r k) * (if i = r then (1:ℝ) else 0)) = 1 := by
  have h := margenFila hp (fun r => if i = r then (1:ℝ) else 0)
  simp only at h
  rw [h, sum_ite_eq, if_pos hi]

theorem pc_colUno (hp : Perfil π t z q C c γ) (j : Fin n) (hj : j ∈ ((filasRuta π t).image z)ᶜ) :
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r,
      q (cuatro r k) * (if j = k then (1:ℝ) else 0)) = 1 := by
  have h := margenCol hp (fun k => if j = k then (1:ℝ) else 0)
  simp only at h
  rw [h, sum_ite_eq, if_pos hj]

theorem pc_cruceUno (i j : Fin n) (hi : i ∈ (filasRuta π t)ᶜ) :
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r,
      q (cuatro r k) * ((if i = r then (1:ℝ) else 0) * (if j = k then 1 else 0))) =
    if j ∈ columnasDe π t z i then q (cuatro i j) else 0 := by
  have h (r : Fin n) : (∑ k ∈ columnasDe π t z r,
      q (cuatro r k) * ((if i = r then (1:ℝ) else 0) * (if j = k then 1 else 0))) =
      if i = r then (if j ∈ columnasDe π t z r then q (cuatro r j) else 0) else 0 := by
    by_cases e : i = r
    · subst e
      simp only [if_true, one_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
    · simp [e]
  rw [sum_congr rfl (fun r _ => h r), sum_ite_eq, if_pos hi]

/-- Cuenta de un cuadro: sus dos filas y sus dos columnas pesan uno cada una. -/
theorem pc_porCuadro (hp : Perfil π t z q C c γ) (x : Cuadro n)
    (hr : ∀ a, x.1 a ∈ (filasRuta π t)ᶜ) (hk : ∀ e, x.2 e ∈ ((filasRuta π t).image z)ᶜ) :
    (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k) *
      ((∑ a : Bool, if x.1 a = r then (1:ℝ) else 0) +
        (∑ e : Bool, if x.2 e = k then (1:ℝ) else 0) -
      ∑ a : Bool, ∑ e : Bool, (if x.1 a = r then (1:ℝ) else 0) * (if x.2 e = k then 1 else 0))) =
    4 - ∑ a : Bool, ∑ e : Bool,
      if x.2 e ∈ columnasDe π t z (x.1 a) then q (cuatro (x.1 a) (x.2 e)) else 0 := by
  simp only [Fintype.sum_bool, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [pc_filaUno hp _ (hr true), pc_filaUno hp _ (hr false), pc_colUno hp _ (hk true),
    pc_colUno hp _ (hk false), pc_cruceUno _ _ (hr true), pc_cruceUno _ _ (hr true),
    pc_cruceUno _ _ (hr false), pc_cruceUno _ _ (hr false)]
  ring

end Margenes

theorem perdidaCaja : LeyPerdidaCaja := by
  intro n t π z X C c γ hp D u
  set q := X.masas π t z
  set S := (cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)
  have h1 : (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k) *
      ((S.card : ℝ) - (((cuadros n (vivas π t z \ cuatro r k) ∅).filter
        (fun x => caja D x = u)).card : ℝ))) =
      ∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, ∑ x ∈ S, q (cuatro r k) *
      ((∑ a : Bool, if x.1 a = r then (1:ℝ) else 0) +
        (∑ e : Bool, if x.2 e = k then (1:ℝ) else 0) -
      ∑ a : Bool, ∑ e : Bool, (if x.1 a = r then (1:ℝ) else 0) * (if x.2 e = k then 1 else 0)) := by
    refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => ?_
    rw [pc_resta, mul_sum]
  rw [h1, sum_congr rfl (fun r _ => sum_comm), sum_comm]
  rw [sum_congr rfl (fun x hx => pc_porCuadro hp x
    (pc_ejesCuadro (mem_filter.mp hx).1).2.1 (pc_ejesCuadro (mem_filter.mp hx).1).2.2)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold cruceCaja
  ring

theorem leyCruceCaja : LeyCruceCaja := by
  intro n t π z X C c γ hp D u
  set q := X.masas π t z
  set S := (cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)
  have hC : ∀ r ∈ (filasRuta π t)ᶜ, ∀ k ∈ columnasDe π t z r,
      0 < q (cuatro r k) ∧ q (cuatro r k) ≤ C / ((n-t:ℕ):ℝ) := by
    intro r hr k hk
    have hA := (atomoCelda r k).mpr ⟨hr, hk⟩
    exact ⟨hp.pos _ hA, hp.dif _ _ ((ReinasTrayecto.celda _ _).mp hA)⟩
  -- Si hay un cuadro, su primera fila tiene masa uno y la constante no es negativa.
  have hCm : ∀ x ∈ S, 0 ≤ C / ((n-t:ℕ):ℝ) := by
    intro x hx
    by_contra hneg
    push_neg at hneg
    have h1 := pc_filaUno hp (x.1 true) ((pc_ejesCuadro (mem_filter.mp hx).1).2.1 true)
    have h0 : (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r,
        q (cuatro r k) * (if x.1 true = r then (1:ℝ) else 0)) = 0 := by
      apply sum_eq_zero
      intro r hr
      apply sum_eq_zero
      intro k hk
      exact absurd ((hC r hr k hk).1.trans_le (hC r hr k hk).2) (not_lt.mpr hneg.le)
    linarith
  have hterm : ∀ x ∈ S, ∀ a e : Bool,
      0 ≤ (if x.2 e ∈ columnasDe π t z (x.1 a) then q (cuatro (x.1 a) (x.2 e)) else 0) ∧
      (if x.2 e ∈ columnasDe π t z (x.1 a) then q (cuatro (x.1 a) (x.2 e)) else 0) ≤
        C / ((n-t:ℕ):ℝ) := by
    intro x hx a e
    have hr := (pc_ejesCuadro (mem_filter.mp hx).1).2.1 a
    split_ifs with h
    · exact ⟨(hC _ hr _ h).1.le, (hC _ hr _ h).2⟩
    · exact ⟨le_rfl, hCm x hx⟩
  unfold cruceCaja
  constructor
  · exact sum_nonneg fun x hx => sum_nonneg fun a _ => sum_nonneg fun e _ => (hterm x hx a e).1
  · calc _ ≤ ∑ x ∈ S, ∑ a : Bool, ∑ e : Bool, C / ((n-t:ℕ):ℝ) :=
          sum_le_sum fun x hx => sum_le_sum fun a _ => sum_le_sum fun e _ => (hterm x hx a e).2
      _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          push_cast
          ring

/-! ## Deriva del patrón vacío -/

theorem pc_obs (D : DatosTC n) (S : Finset (Cuadro n)) (u : Caja D.p) :
    observaOblicua S (caja D) (n^4) u =
      ((S.filter (fun x => caja D x = u)).card : ℝ) / (n:ℝ)^4 := by
  unfold observaOblicua
  push_cast
  rfl

/-- Con CuartaVacia, la referencia del patrón vacío es un monomio de grado cuatro. -/
theorem pc_refCuarta {D : DatosTC n} (hD : CuartaVacia D) (x : ℝ) (u : Caja D.p) :
    referencia (D.R ∅) x u = (D.R ∅).w u 4 * x^4 := by
  unfold referencia
  rw [sum_eq_single (4 : Fin (12+1))]
  · rfl
  · intro k _ hk
    rw [hD u k (fun h => hk (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem mediaCaja : LeyMediaCaja := by
  intro n t π z X C c γ ht hp D hD s
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set q := X.masas π t z with hq
  have hM : (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, q (cuatro r k)) =
      ((n-t:ℕ):ℝ) := by
    have h := margenFila hp (fun _ => (1:ℝ))
    simp only [mul_one] at h
    rw [h, sum_const, card_compl, Fintype.card_fin, tarjetaRuta π ht.le, nsmul_eq_mul, mul_one]
  -- Cambio de la coordenada en una jugada, caja a caja.
  have hA : ∀ r ∈ (filasRuta π t)ᶜ, ∀ k, q (cuatro r k) *
      cambio (cajaFirmada D ∅ s) (vista π (t,z)) (inserta π t z r k) =
      ∑ u, (signoCaja s u * (-(1/(n:ℝ)^3)) * (q (cuatro r k) *
        ((((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ) -
          (((cuadros n (vivas π t z \ cuatro r k) ∅).filter (fun x => caja D x = u)).card : ℝ))) +
        signoCaja s u * (-((n:ℝ) * (referencia (D.R ∅) (fraccion n (t+1)) u -
          referencia (D.R ∅) (fraccion n t) u))) * q (cuatro r k)) := by
    intro r hr k
    unfold cambio
    rw [pc_leeInserta D ∅ s π ht z r k hr, pc_leeCaja, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [pc_obs, pc_obs]
    field_simp
    ring
  -- Suma sobre las jugadas e intercambio con la suma sobre las cajas.
  have hL : (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z
      (cambio (cajaFirmada D ∅ s) (vista π (t,z))) r) =
      ∑ u, (signoCaja s u * (-(1/(n:ℝ)^3)) *
        (4 * (((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ) -
          cruceCaja D X π t z u) +
        signoCaja s u * (-((n:ℝ) * (referencia (D.R ∅) (fraccion n (t+1)) u -
          referencia (D.R ∅) (fraccion n t) u))) * ((n-t:ℕ):ℝ)) := by
    unfold fila
    refine (sum_congr rfl fun r hr => sum_congr rfl fun k _ => hA r hr k).trans ?_
    rw [sum_congr rfl (fun r _ => sum_comm), sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl fun r _ => sum_add_distrib, sum_add_distrib]
    simp only [← mul_sum]
    rw [perdidaCaja hp D u, hM]
  rw [hL, pc_leeCaja, mul_sum, sum_div, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [pc_obs, pc_refCuarta hD (fraccion n t)]
  simp only [fraccion]
  field_simp
  ring

/-- El número total de cuadros es a lo sumo n⁴. -/
theorem pc_sumaCajas (D : DatosTC n) (L : Finset ℕ) :
    (∑ u : Caja D.p, (((cuadros n L ∅).filter (fun x => caja D x = u)).card : ℝ)) ≤ (n:ℝ)^4 := by
  have hp : ((cuadros n L ∅ : Finset (Cuadro n)) : Set (Cuadro n)).MapsTo (caja D)
      (univ : Finset (Caja D.p)) := fun _ _ => mem_univ _
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise hp]
  have h : (cuadros n L ∅).card ≤ n^4 := by
    calc _ ≤ (univ : Finset (Cuadro n)).card := card_le_univ _
      _ = n^4 := by simp [Fintype.card_prod, Fintype.card_fun]; ring
  exact_mod_cast h

theorem cotaCaja : LeyCotaCaja := by
  intro n t π z X C c γ b hb ht hC hp D hD s
  have htn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht' : ⌈b*(n:ℝ)⌉₊ ≤ n-t := by unfold parada at ht; omega
  have hbn : b * (n:ℝ) ≤ ((n-t:ℕ):ℝ) := (Nat.le_ceil (b*(n:ℝ))).trans (Nat.cast_le.mpr ht')
  have hm : (0:ℝ) < ((n-t:ℕ):ℝ) := by exact_mod_cast (show 0 < n - t by omega)
  have hP : 0 ≤ parcela D π t z ∅ := by
    unfold parcela errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hG : |cajaFirmada D ∅ s (vista π (t,z))| ≤ parcela D π t z ∅ :=
    (encierraCaja D ∅ π t z).1 s
  set m : ℝ := ((n-t:ℕ):ℝ) with hm_def
  -- Masa de los vértices legales.
  have hI : |∑ u, signoCaja s u * cruceCaja D X π t z u| ≤ 4 * (C/m) * (n:ℝ)^4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u, |signoCaja s u * cruceCaja D X π t z u| = ∑ u, cruceCaja D X π t z u := by
          refine sum_congr rfl fun u _ => ?_
          rw [abs_mul, pc_absSigno, one_mul, abs_of_nonneg (leyCruceCaja hp D u).1]
      _ ≤ ∑ u, 4 * (C/m) *
          (((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ) :=
          sum_le_sum fun u _ => (leyCruceCaja hp D u).2
      _ = 4 * (C/m) * ∑ u : Caja D.p,
          (((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ) := by
          rw [mul_sum]
      _ ≤ 4 * (C/m) * (n:ℝ)^4 :=
          mul_le_mul_of_nonneg_left (pc_sumaCajas D _) (by positivity)
  -- Resto de Taylor de la referencia.
  have hR : |∑ u, signoCaja s u * ((n:ℝ) * (referencia (D.R ∅) (fraccion n (t+1)) u -
        referencia (D.R ∅) (fraccion n t) u) + 4 * (D.R ∅).w u 4 * fraccion n t ^ 3)| ≤
      7 / (n:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hw : (∑ u : Caja D.p, (D.R ∅).w u 4) ≤ 1 := by
      refine le_trans ?_ (D.R ∅).total
      exact sum_le_sum fun u _ => single_le_sum (fun k _ => (D.R ∅).positiva u k) (mem_univ 4)
    calc _ ≤ ∑ u : Caja D.p, 7 * (D.R ∅).w u 4 / n := by
          refine sum_le_sum fun u _ => ?_
          rw [abs_mul, pc_absSigno, one_mul, pc_refCuarta hD, pc_refCuarta hD]
          have h := cuartaPaso htn ((D.R ∅).w u 4) ((D.R ∅).positiva u 4)
          rw [abs_of_nonneg h.1]
          exact h.2
      _ = 7 * (∑ u : Caja D.p, (D.R ∅).w u 4) / n := by rw [mul_sum, sum_div]
      _ ≤ 7 * 1 / n := div_le_div_of_nonneg_right (by linarith) hn.le
      _ = 7 / n := by ring
  rw [mediaCaja htn hp D hD s]
  set G := cajaFirmada D ∅ s (vista π (t,z))
  set Is := ∑ u, signoCaja s u * cruceCaja D X π t z u
  set Rs := ∑ u, signoCaja s u * ((n:ℝ) * (referencia (D.R ∅) (fraccion n (t+1)) u -
        referencia (D.R ∅) (fraccion n t) u) + 4 * (D.R ∅).w u 4 * fraccion n t ^ 3)
  have b1 : |-4 * (n:ℝ) * G| ≤ 4 * n * parcela D π t z ∅ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hn]
    norm_num
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  have b2 : |Is / (n:ℝ)^3| ≤ 4 * C * n / m := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)^3)]
    calc |Is| / (n:ℝ)^3 ≤ 4 * (C/m) * (n:ℝ)^4 / (n:ℝ)^3 :=
          div_le_div_of_nonneg_right hI (by positivity)
      _ = 4 * C * n / m := by field_simp; ring
  have b3 : |m * Rs| ≤ m * (7 / n) := by
    rw [abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left hR hm.le
  -- Antes del corte, b·n ≤ n − t.
  have b4 : 4 * n * parcela D π t z ∅ ≤ m * ((4/b) * parcela D π t z ∅) := by
    have hnb : (n:ℝ) ≤ m / b := (le_div_iff₀ hb).mpr (by linarith)
    calc 4 * n * parcela D π t z ∅ ≤ 4 * (m / b) * parcela D π t z ∅ := by
          gcongr
      _ = m * ((4/b) * parcela D π t z ∅) := by ring
  have b5 : 4 * C * n / m ≤ m * (4 * C / b^2) / n := by
    rw [div_le_div_iff₀ hm hn]
    have hsq : (b * n)^2 ≤ m^2 := pow_le_pow_left₀ (by positivity) hbn 2
    have hb2 : (0:ℝ) < b^2 := by positivity
    rw [show m * (4 * C / b^2) * m = 4 * C * m^2 / b^2 by ring, le_div_iff₀ hb2]
    calc 4 * C * n * n * b^2 = 4 * C * (b * n)^2 := by ring
      _ ≤ 4 * C * m^2 := mul_le_mul_of_nonneg_left hsq (by linarith)
  calc |-4 * (n:ℝ) * G + Is / (n:ℝ)^3 - m * Rs|
      ≤ |-4 * (n:ℝ) * G| + |Is / (n:ℝ)^3| + |m * Rs| :=
        (abs_sub _ _).trans (add_le_add_right (abs_add _ _) _)
    _ ≤ m * ((4/b) * parcela D π t z ∅) + m * (4 * C / b^2) / n + m * (7 / n) := by
        linarith
    _ = m * ((4/b) * parcela D π t z ∅ + (4*C/b^2 + 7)/n) := by ring

end
end ReinasFila

#print axioms ReinasFila.leyVivasVista
#print axioms ReinasFila.vivasInserta
#print axioms ReinasFila.cuadrosVacio
#print axioms ReinasFila.encierraCaja
#print axioms ReinasFila.saltoCaja
#print axioms ReinasFila.perdidaCaja
#print axioms ReinasFila.leyCruceCaja
#print axioms ReinasFila.cuartaPaso
#print axioms ReinasFila.mediaCaja
#print axioms ReinasFila.cotaCaja
