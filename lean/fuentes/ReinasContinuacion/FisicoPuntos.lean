import ReinasContinuacion.FisicoMeta
import ReinasMascara.Unica
import ReinasTrayecto.Soporte
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# Puntos estacionarios y fórmula física

* U1. `puntoUnico : LeyPuntoUnico`, por monotonía estricta y emparejamiento con el equilibrio.
* U2. `puntoElegido : LeyPuntoElegido` y `bethePerfil : LeyBethePerfil`.
* U3. `accionPoisson : LeyAccionPoisson`, con `unicaAccion` y doble conteo.
* B4f. `formulaFisica : LeyFormulaFisica`, con U1, U2 y el teorema espectral.

No usa leyes de otras piezas.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## U1. Unicidad del punto a toda escala -/

/-- Con s = a + b < 1/2, el cociente de diferencias de t(1−t)³ es positivo:
B = ½(½ − s)(2 − s)² + ¼(a − b)²(3 − 2s). -/
theorem fp_factor (a b : ℝ) (hs : a + b < 1/2) :
    0 < 1 - 3*(a+b) + 3*(a^2+a*b+b^2) - (a+b)*(a^2+b^2) := by
  have e : 1 - 3*(a+b) + 3*(a^2+a*b+b^2) - (a+b)*(a^2+b^2) =
      (1/2)*(1/2 - (a+b))*(2-(a+b))^2 + (1/4)*(a-b)^2*(3-2*(a+b)) := by ring
  rw [e]
  have h1 : 0 < (1/2)*(1/2 - (a+b))*(2-(a+b))^2 :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos (by linarith) 2)
  have h2 : 0 ≤ (1/4)*(a-b)^2*(3-2*(a+b)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  linarith

/-- t ↦ t(1−θt)³ crece estrictamente donde 4θt < 1, para todo signo de θ. -/
theorem fp_cubica {θ x y : ℝ} (hx : 4 * θ * x < 1) (hy : 4 * θ * y < 1) (hxy : x < y) :
    x * (1 - θ * x) ^ 3 < y * (1 - θ * y) ^ 3 := by
  have hB := fp_factor (θ * x) (θ * y) (by linarith)
  have e : y * (1 - θ * y) ^ 3 - x * (1 - θ * x) ^ 3 = (y - x) * (1 - 3*(θ*x+θ*y) +
      3*((θ*x)^2+(θ*x)*(θ*y)+(θ*y)^2) - (θ*x+θ*y)*((θ*x)^2+(θ*y)^2)) := by ring
  have := mul_pos (sub_pos.mpr hxy) hB
  linarith

/-- Lado izquierdo de la ecuación estacionaria de un átomo: estrictamente creciente. -/
theorem fp_crece {P : Prop} [Decidable P] {θ x y : ℝ} (hx : P → 4 * θ * x < 1)
    (hy : P → 4 * θ * y < 1) (hxy : x < y) :
    (if P then x * (1 - θ * x) ^ 3 else x) < (if P then y * (1 - θ * y) ^ 3 else y) := by
  split_ifs with h
  · exact fp_cubica (hx h) (hy h) hxy
  · exact hxy

/-- Término del emparejamiento: no negativo y nulo sólo si las masas coinciden. -/
theorem fp_termino {P : Prop} [Decidable P] {θ x y u v : ℝ} (hx : P → 4 * θ * x < 1)
    (hy : P → 4 * θ * y < 1)
    (hu : (if P then x * (1 - θ * x) ^ 3 else x) = Real.exp u)
    (hv : (if P then y * (1 - θ * y) ^ 3 else y) = Real.exp v) :
    0 ≤ (x - y) * (u - v) ∧ ((x - y) * (u - v) = 0 → x = y) := by
  rcases lt_trichotomy x y with h | h | h
  · have h1 := fp_crece hx hy h
    rw [hu, hv, Real.exp_lt_exp] at h1
    have h2 : 0 < (x - y) * (u - v) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact ⟨h2.le, fun h0 => absurd h0 h2.ne'⟩
  · exact ⟨by rw [h, sub_self, zero_mul], fun _ => h⟩
  · have h1 := fp_crece hy hx h
    rw [hu, hv, Real.exp_lt_exp] at h1
    have h2 : 0 < (x - y) * (u - v) := mul_pos (by linarith) (by linarith)
    exact ⟨h2.le, fun h0 => absurd h0 h2.ne'⟩

/-- U1. Σ_a (q_a − q′_a)(lectura w a − lectura w′ a) = Σ_j (w_j − w′_j)(1 − 1) = 0 y cada término
es no negativo; luego todos son nulos y q = q′. -/
theorem puntoUnico : LeyPuntoUnico := by
  intro n L θ q q' hq hq'
  obtain ⟨w, hw⟩ := hq.estacion
  obtain ⟨w', hw'⟩ := hq'.estacion
  have ht : ∀ a, 0 ≤ (q a - q' a) *
      (ReinasMascara.lectura (inc n L) w a - ReinasMascara.lectura (inc n L) w' a) ∧
      ((q a - q' a) * (ReinasMascara.lectura (inc n L) w a -
        ReinasMascara.lectura (inc n L) w' a) = 0 → q a = q' a) :=
    fun a => fp_termino (hq.rango a) (hq'.rango a) (hw a) (hw' a)
  have hs : ∑ a, (q a - q' a) *
      (ReinasMascara.lectura (inc n L) w a - ReinasMascara.lectura (inc n L) w' a) = 0 := by
    have e : ∀ a, ReinasMascara.lectura (inc n L) w a - ReinasMascara.lectura (inc n L) w' a =
        ReinasMascara.lectura (inc n L) (w - w') a := by
      intro a
      simp only [ReinasMascara.lectura, Pi.sub_apply, sum_sub_distrib]
    simp_rw [e]
    have hp := ReinasMascara.parMargen (a := inc n L) (I := univ) (J := univ)
      (fun _ _ => subset_univ _) (q - q') (w - w')
    simp only [Pi.sub_apply] at hp
    rw [hp]
    apply sum_eq_zero
    intro j _
    have hm : ReinasMascara.margen (inc n L) univ (q - q') j = 0 := by
      simp only [ReinasMascara.margen, Pi.sub_apply, sum_sub_distrib]
      rw [hq.eq j (mem_univ _), hq'.eq j (mem_univ _), sub_self]
    rw [hm, zero_mul]
  have h0 := (sum_eq_zero_iff_of_nonneg (fun a _ => (ht a).1)).mp hs
  funext a
  exact (ht a).2 (h0 a (mem_univ _))

/-! ## U2. El punto elegido y las ecuaciones de `Perfil` -/

/-- U2. Si hay un punto, el elegido lo es. -/
theorem puntoElegido : LeyPuntoElegido := by
  intro n L θ h
  unfold puntoEscala
  rw [dif_pos h]
  exact h.choose_spec

/-- La masa de un átomo enumerado es la de su índice. -/
theorem fp_pesoEnumera (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) (a : Ind n L) :
    pesoAtomos n L q (enumera (atomos n L) a) = q a := by
  have hm : enumera (atomos n L) a ∈ atomos n L := enum_mem _ a
  unfold pesoAtomos
  rw [dif_pos hm]
  have e : (⟨enumera (atomos n L) a, hm⟩ : {x // x ∈ atomos n L}) =
      (atomos n L).equivFin.symm a := Subtype.ext rfl
  rw [e, Equiv.apply_symm_apply]

/-- Suma sobre los átomos filtrados, leída en los índices. -/
theorem fp_sumaFiltro (n : ℕ) (L : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (g : Finset ℕ → ℝ) :
    ∑ S ∈ (atomos n L).filter P, g S =
      ∑ a ∈ univ.filter (fun a => P (enumera (atomos n L) a)), g (enumera (atomos n L) a) := by
  rw [← enum_filtro (atomos n L) P, sum_image (fun x _ y _ h => enum_iny _ h)]

/-- Potencial de una línea enumerada, leído en ℕ. -/
theorem fp_lineaEnumera (L : Finset ℕ) (w₀ : Fin L.card → ℝ) (j : Fin L.card) :
    (if h : enumera L j ∈ L then w₀ (L.equivFin ⟨enumera L j, h⟩) else 0) = w₀ j := by
  rw [dif_pos (enum_mem L j)]
  have e : (⟨enumera L j, enum_mem L j⟩ : {x // x ∈ L}) = L.equivFin.symm j := Subtype.ext rfl
  rw [e, Equiv.apply_symm_apply]

/-- U2. Los pesos de Bethe elegidos cumplen `pos`, `eq` y `bethe`, con w extendido por cero. -/
theorem bethePerfil : LeyBethePerfil := by
  intro n L h
  have hp := puntoElegido h
  have hm : ∀ a, masaBethe n L (enumera (atomos n L) a) = puntoEscala n L 1 a :=
    fun a => fp_pesoEnumera n L _ a
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨a, rfl⟩ := enum_ex hS
    rw [hm]
    exact hp.pos a
  · intro j hj
    obtain ⟨j', rfl⟩ := enum_ex hj
    rw [fp_sumaFiltro]
    simp_rw [hm]
    have e : univ.filter (fun a => enumera L j' ∈ enumera (atomos n L) a) =
        univ.filter (fun a => j' ∈ inc n L a) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, reduce_mem]
    rw [e]
    exact hp.eq j' (mem_univ _)
  · obtain ⟨w₀, hw₀⟩ := hp.estacion
    refine ⟨fun j => if h : j ∈ L then w₀ (L.equivFin ⟨j, h⟩) else 0, ?_⟩
    intro S hS
    obtain ⟨a, rfl⟩ := enum_ex hS
    rw [hm, ← original n L a, sum_image (fun x _ y _ h => enum_iny _ h),
      card_image_of_injective _ (enum_iny _)]
    simp only [fp_lineaEnumera]
    have := hw₀ a
    simp only [one_mul] at this
    exact this

/-! ## U3. Acción en el punto de Poisson -/

/-- U3. `valor` es la acción canónica del punto (`unicaAccion`); Σ_j w_j = Σ_a q log q por el
emparejamiento y L.card = Σ_a q·|a| = Σ q + 3 Σ_casillas q por doble conteo. -/
theorem accionPoisson : LeyAccionPoisson := by
  intro n L h
  have hp := puntoElegido h
  obtain ⟨w, hw⟩ := hp.estacion
  have hq : ∀ a, puntoEscala n L 0 a = Real.exp (ReinasMascara.lectura (inc n L) w a) := by
    intro a
    have := hw a
    simp only [zero_mul, sub_zero, one_pow, mul_one, ite_self] at this
    exact this
  have hA : ReinasMascara.esAccion (inc n L) univ univ
      (ReinasMascara.canon (inc n L) univ univ w) := by
    refine ⟨w, fun j hj => ?_, rfl⟩
    exact (sum_congr rfl fun a _ => (hq a).symm).trans (hp.eq j hj)
  have hv : ReinasTrayecto.valor n L = ReinasMascara.canon (inc n L) univ univ w := by
    unfold ReinasTrayecto.valor
    exact unicaAccion (fun _ _ => subset_univ _) (realiza hA) hA
  have hpar : ∀ v : Fin L.card → ℝ,
      ∑ a, puntoEscala n L 0 a * ReinasMascara.lectura (inc n L) v a = ∑ j, v j := by
    intro v
    rw [ReinasMascara.parMargen (a := inc n L) (I := univ) (J := univ)
      (fun _ _ => subset_univ _) (puntoEscala n L 0) v]
    refine sum_congr rfl fun j _ => ?_
    rw [ReinasMascara.margen, hp.eq j (mem_univ _), one_mul]
  have h1 := hpar w
  have h2 := hpar (fun _ => 1)
  have hl : ∀ a, ReinasMascara.lectura (inc n L) w a = Real.log (puntoEscala n L 0 a) :=
    fun a => by rw [hq a, Real.log_exp]
  have hc : ∀ a, ReinasMascara.lectura (inc n L) (fun _ => (1:ℝ)) a = ((inc n L a).card : ℝ) := by
    intro a
    simp [ReinasMascara.lectura]
  simp only [hl] at h1
  simp only [hc] at h2
  have hexp : ∑ i, Real.exp (ReinasMascara.lectura (inc n L) w i) = ∑ a, puntoEscala n L 0 a :=
    sum_congr rfl fun a _ => (hq a).symm
  have hcard : ((univ : Finset (Fin L.card)).card : ℝ) = ∑ j : Fin L.card, (1:ℝ) := by simp
  rw [hv, ReinasMascara.canon, hexp, hcard, ← h2, ← h1, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (soporte n L a).2.1 with hk | hk
  · rw [hk]
    norm_num
  · rw [hk]
    norm_num
    ring

/-! ## B4f. Fórmula del potencial físico -/

/-- La matriz corregida es simétrica (`cruce` lo es por `and_comm`). -/
theorem fp_simetrica {r s : ℕ} (a : Fin s → Finset (Fin r)) (p : Fin s → ℝ) (g : Fin r → ℝ)
    (i j : Fin r) : ReinasTrayecto.corregida a p g i j = ReinasTrayecto.corregida a p g j i := by
  unfold ReinasTrayecto.corregida ReinasMascara.cruce
  rw [mul_comm (g i) (g j)]
  congr 2
  ext k
  simp only [mem_filter, mem_univ, true_and, and_comm]

/-- Teorema espectral: una matriz real simétrica cumple `espectro` con valores propios cuyo
producto es el determinante. Columnas de U: base ortonormal de vectores propios. -/
theorem fp_espectro {r : ℕ} (W : Fin r → Fin r → ℝ) (hW : ∀ i j, W i j = W j i) :
    ∃ x : Fin r → ℝ, ReinasTrayecto.espectro W x ∧ ∏ i, x i = Matrix.det (Matrix.of W) := by
  have hA : (Matrix.of W).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simp only [Matrix.of_apply, star_trivial]
    exact hW j i
  refine ⟨hA.eigenvalues, ⟨fun i k => hA.eigenvectorBasis k i, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    have hU := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2) i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.one_apply] at hU
    exact hU
  · intro k
    have hU := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2) k) k
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.one_apply_eq] at hU
    simpa [sq] using hU
  · intro i k
    have h := congrFun (hA.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mulVec, dotProduct] using h
  · rw [hA.det_eq_prod_eigenvalues]
    simp

/-- B4f. Todo p equilibrado de forma producto es un punto de escala 0; por U1 y U2 es el elegido,
y `potencialMascara − valor` tiene la forma de `Formula` con B_i las diferencias de lazos. -/
theorem formulaFisica : LeyFormulaFisica := by
  intro Λ J n L m U hU p w hp heq
  have hP : EsPunto n L 0 p := by
    refine ⟨fun a => by rw [hp a]; exact Real.exp_pos _, heq, fun a _ => by simp, ⟨w, fun a => ?_⟩⟩
    split_ifs <;> simp [hp a]
  have he : puntoEscala n L 0 = p := puntoUnico (puntoElegido ⟨p, hP⟩) hP
  obtain ⟨x, hx, hdet⟩ :=
    fp_espectro (ReinasTrayecto.corregida (inc n L) p (polar n L)) (fp_simetrica _ _ _)
  refine ⟨x, fun i => Λ.F (i.val + 1) (Λ.residual n L (masaPoisson n L)) -
    Λ.F (i.val + 1) (Λ.torres m), hx, hU, ?_⟩
  unfold potencialMascara detPoisson
  rw [he, ← hdet]
  ring

end
end ReinasFila.Fisico
