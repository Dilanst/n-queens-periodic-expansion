import ReinasCoste.CotaMeta
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Prueba: el recuento de lem:cost

El vector de coordenadas de una posición que cumple las identidades es ortogonal a todas las ecuaciones.
Esos vectores viven en un subespacio W de dimensión a lo sumo 2q − 𝔯, porque W no corta al espacio de las
ecuaciones. Las funciones coordenada restringidas a W generan su dual; una base entre ellas da a lo sumo
dim W coordenadas que determinan cada vector de W. La posición se inyecta así en (Fin n)^{dim W}.
-/

namespace ReinasCoste

open Finset Diagrama

/-! ## Álgebra lineal -/

/-- El ortogonal de un subespacio para el producto escalar usual. -/
def ct_W {ι : Type} [Fintype ι] (U : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {y | ∀ v ∈ U, ∑ a, v a * y a = 0}
  add_mem' := by
    intro y y' hy hy' v hv
    simp only [Set.mem_setOf_eq] at hy hy'
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hy v hv, hy' v hv, add_zero]
  zero_mem' := by
    intro v _
    simp
  smul_mem' := by
    intro c y hy v hv
    simp only [Set.mem_setOf_eq] at hy
    have h : ∑ a, v a * (c • y) a = c * ∑ a, v a * y a := by
      rw [mul_sum]
      exact sum_congr rfl (fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    rw [h, hy v hv, mul_zero]

/-- Pertenencia al ortogonal. -/
theorem ct_mem_W {ι : Type} [Fintype ι] {U : Submodule ℝ (ι → ℝ)} {y : ι → ℝ} :
    y ∈ ct_W U ↔ ∀ v ∈ U, ∑ a, v a * y a = 0 := Iff.rfl

/-- El ortogonal no corta al subespacio. -/
theorem ct_W_inf {ι : Type} [Fintype ι] (U : Submodule ℝ (ι → ℝ)) : ct_W U ⊓ U = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_inf] at hy
  have h := (ct_mem_W.mp hy.1) y hy.2
  have h' := (sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (y a))).mp h
  rw [Submodule.mem_bot]
  funext a
  exact mul_self_eq_zero.mp (h' a (mem_univ a))

/-- dim W + dim U ≤ número de coordenadas. -/
theorem ct_W_dim {ι : Type} [Fintype ι] (U : Submodule ℝ (ι → ℝ)) :
    Module.finrank ℝ (ct_W U) + Module.finrank ℝ U ≤ Fintype.card ι := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ct_W U) U
  rw [ct_W_inf, finrank_bot, add_zero] at h
  have h2 := Submodule.finrank_le (ct_W U ⊔ U)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- A lo sumo dim W coordenadas determinan cada vector de W. -/
theorem ct_coord {ι : Type} [Fintype ι] (W : Submodule ℝ (ι → ℝ)) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ι), Fintype.card κ ≤ Module.finrank ℝ W ∧
      ∀ y ∈ W, (∀ t, y (a t) = 0) → y = 0 := by
  classical
  let v : ι → Module.Dual ℝ W := fun i => W.dualRestrict (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    obtain ⟨φ, rfl⟩ := Subspace.dualRestrict_surjective (W := W) ψ
    have hφ : W.dualRestrict φ = ∑ i, φ (fun j => if i = j then 1 else 0) • v i := by
      refine LinearMap.ext fun x => ?_
      rw [Submodule.dualRestrict_apply, LinearMap.pi_apply_eq_sum_univ φ (x : ι → ℝ),
        LinearMap.coeFn_sum, Finset.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      simp only [LinearMap.smul_apply, v, Submodule.dualRestrict_apply, LinearMap.proj_apply,
        smul_eq_mul]
      ring
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ v
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, a, ?_, ?_⟩
  · have := hli.fintype_card_le_finrank
    rwa [Subspace.dual_finrank_eq] at this
  · intro y hy h0
    have hle : Submodule.span ℝ (Set.range (v ∘ a)) ≤
        LinearMap.ker (Module.Dual.eval ℝ W ⟨y, hy⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      simp [v, h0 t]
    rw [hsp, hspan] at hle
    have hz : (⟨y, hy⟩ : W) = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
      intro φ
      have := hle (Submodule.mem_top (x := φ))
      simpa using this
    simpa using congrArg Subtype.val hz

/-! ## Coordenadas de una posición -/

/-- La coordenada `c` de una casilla: fila (0) o columna (1). -/
def ct_c {n : ℕ} (e : Fin n × Fin n) (c : Fin 2) : Fin n := if c = 0 then e.1 else e.2

/-- El vector real de las coordenadas de los sitios. -/
noncomputable def ct_Y {q n : ℕ} (pos : Fin q → Fin n × Fin n) : Fin q × Fin 2 → ℝ :=
  fun a => ((ct_c (pos a.1) a.2 : ℕ) : ℝ)

/-- Sumar contra una forma que sólo ve el sitio `i`. -/
theorem ct_suma_sitio {q : ℕ} (i : Fin q) (h : Fin 2 → ℝ) (g : Fin q × Fin 2 → ℝ) :
    ∑ a, (if a.1 = i then h a.2 else 0) * g a = h 0 * g (i, 0) + h 1 * g (i, 1) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- Una ecuación evaluada en las coordenadas: la diferencia de los índices de las dos líneas. -/
theorem ct_ecu_Y (D : Diagrama) {n : ℕ} (pos : Fin D.q → Fin n × Fin n) (F : Fam) (i i' : Fin D.q) :
    ∑ a, ecu D F i i' a * ct_Y pos a =
      ((idx F ((pos i).1 : ℤ) ((pos i).2 : ℤ) : ℤ) : ℝ) -
        ((idx F ((pos i').1 : ℤ) ((pos i').2 : ℤ) : ℤ) : ℝ) := by
  simp only [ecu, sub_mul, sum_sub_distrib]
  rw [ct_suma_sitio i (cf F) (ct_Y pos), ct_suma_sitio i' (cf F) (ct_Y pos)]
  simp only [ct_Y, ct_c, if_pos rfl, show (1 : Fin 2) ≠ 0 from by decide, if_false]
  cases F <;> simp [cf, idx, sub_eq_add_neg]

/-- Las coordenadas de una posición que cumple las identidades son ortogonales a las ecuaciones. -/
theorem ct_Y_mem (D : Diagrama) {n : ℕ} (pos : Fin D.q → Fin n × Fin n)
    (h : ∀ (F : Fam) (i i' : Fin D.q), D.Unido F i i' →
      idx F ((pos i).1 : ℤ) ((pos i).2 : ℤ) = idx F ((pos i').1 : ℤ) ((pos i').2 : ℤ)) :
    ct_Y pos ∈ ct_W (Submodule.span ℝ D.Ecu) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, i, i', hu, rfl⟩ := hx
    rw [ct_ecu_Y, h F i i' hu, sub_self]
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, hx, mul_zero]

/-- La coordenada 0 es la fila. -/
theorem ct_c0 {n : ℕ} (e : Fin n × Fin n) : ct_c e 0 = e.1 := by simp [ct_c]

/-- La coordenada 1 es la columna. -/
theorem ct_c1 {n : ℕ} (e : Fin n × Fin n) : ct_c e 1 = e.2 := by simp [ct_c]

/-! ## El recuento -/

/-- Las posiciones que cumplen las identidades son a lo sumo n^{2q−𝔯}. -/
theorem conteo : LeyConteo := by
  classical
  intro D n
  -- Sin casillas: sólo cabe la posición vacía, y sólo si no hay sitios.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans (Nat.cast_le.mpr (card_le_univ _)) ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos D.q with hq | hq
    · have h0 : 2 * D.q - D.rango = 0 := by omega
      rw [h0, hq]
      simp
    · rw [mul_zero, zero_pow (by omega)]
      simp
  obtain ⟨κ, hκ, a, hcard, hsep⟩ := ct_coord (ct_W (Submodule.span ℝ D.Ecu))
  have hdim := ct_W_dim (Submodule.span ℝ D.Ecu)
  have hc : Fintype.card D.Coord = 2 * D.q := by
    simp only [Coord, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hc] at hdim
  let g : (Fin D.q → Fin n × Fin n) → (κ → Fin n) := fun pos t => ct_c (pos (a t).1) (a t).2
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn (t := univ) g (fun _ _ => mem_univ _) ?_)) ?_
  · intro pos hpos pos' hpos' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hpos hpos'
    have hy : ct_Y pos - ct_Y pos' ∈ ct_W (Submodule.span ℝ D.Ecu) :=
      Submodule.sub_mem _ (ct_Y_mem D pos hpos) (ct_Y_mem D pos' hpos')
    have h0 : ∀ t, (ct_Y pos - ct_Y pos') (a t) = 0 := by
      intro t
      have ht := congrFun heq t
      simp only [g] at ht
      simp only [Pi.sub_apply, ct_Y, ht, sub_self]
    have hY := sub_eq_zero.mp (hsep _ hy h0)
    funext i
    have e0 := congrFun hY (i, 0)
    have e1 := congrFun hY (i, 1)
    simp only [ct_Y, ct_c0, ct_c1, Nat.cast_inj] at e0 e1
    exact Prod.ext (Fin.ext e0) (Fin.ext e1)
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    have hle : Fintype.card κ ≤ 2 * D.q - D.rango := by
      unfold rango
      omega
    exact_mod_cast Nat.pow_le_pow_right hn hle

end ReinasCoste
