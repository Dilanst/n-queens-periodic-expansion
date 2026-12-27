import ReinasCatalogo
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.ContinuousMap.Units

/-! Resolvente en las etiquetas originales. Los módulos de la masa sólo
entran en las estimaciones, incluso cuando desaparecen algunas etiquetas. -/
namespace ReinasNudos.Disco
open ReinasCatalogo ReinasCatalogo.Masa ReinasFisica.Coordenadas
open ReinasEtiquetas.Integral Finset Metric Filter
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300

abbrev Mat (s : ℕ) := Matrix (Lado s) (Lado s) ℂ
abbrev Vec (s : ℕ) := EuclideanSpace ℂ (Lado s)

variable {s : ℕ} {C ρ R : ℝ} {x : E s} {A : Mat s} {z : ℂ}

def izq (x : E s) (i : Lado s) : ℂ := Real.sqrt ‖viva x i‖
def der (x : E s) (i : Lado s) : ℂ := viva x i / izq x i

theorem parte (x : E s) (i : Lado s) : izq x i * der x i = viva x i := by
  by_cases h : viva x i = 0
  · simp [der,h]
  have hp := norm_pos_iff.mpr h
  have hz : izq x i ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hp).ne'
  exact mul_div_cancel₀ _ hz

theorem pesoI (x : E s) (i : Lado s) : ‖izq x i‖ ^ 2 = ‖viva x i‖ := by
  rw [izq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]

theorem pesoD (x : E s) (i : Lado s) : ‖der x i‖ ^ 2 = ‖viva x i‖ := by
  rw [der,norm_div,div_pow,pesoI,sq,mul_self_div_self]

def sim (x : E s) (A : Mat s) : Mat s :=
  Matrix.diagonal (der x) * (A * Matrix.diagonal (izq x))

def base (x : E s) (A : Mat s) := A * Matrix.diagonal (viva x)
def den (x : E s) (A : Mat s) (z : ℂ) := 1 + z • base x A
def K (x : E s) (A : Mat s) (z : ℂ) := (den x A z)⁻¹ * (z • A)

theorem intercambio (x : E s) (A : Mat s) (z : ℂ) :
    (den x A z).det = (1 + z • sim x A).det := by
  have he : base x A =
      (A * Matrix.diagonal (izq x)) * Matrix.diagonal (der x) := by
    rw [mul_assoc,Matrix.diagonal_mul_diagonal,funext (parte x)]
    rfl
  rw [den,he,← smul_mul_assoc,Matrix.det_one_add_mul_comm,mul_smul_comm]
  rfl

theorem unidad (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R) :
    IsUnit (den x A z) := by
  have hn : ‖-(z • sim x A)‖ < 1 := by
    rw [norm_neg,norm_smul]
    exact (mul_le_mul hz hop (norm_nonneg _) ((norm_nonneg _).trans hz)).trans_lt hg
  have hu : IsUnit (1 + z • sim x A) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hn
  rw [Matrix.isUnit_iff_isUnit_det, intercambio, ← Matrix.isUnit_iff_isUnit_det]
  exact hu

theorem ecuacion (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R)
    (i j : Lado s) :
    K x A z i j = z * (A i j - ∑ t, A i t * viva x t * K x A z t j) := by
  have he : den x A z * K x A z = z • A := by
    rw [K, ← mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (unidad hop hg hz)), one_mul]
  rw [den,add_mul,one_mul,smul_mul_assoc] at he
  have hh := congrArg (fun Y : Mat s => Y i j) he
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply] at hh
  simp only [base, Matrix.mul_diagonal] at hh
  linear_combination hh

theorem germen (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hr : 0 < R) (i j : Lado s) :
    ∀ᶠ z : ℂ in 𝓝 0,
      K x A z i j = z * (A i j - ∑ t, A i t * viva x t * K x A z t j) := by
  filter_upwards [closedBall_mem_nhds (0:ℂ) hr] with z hz
  exact ecuacion hop hg (mem_closedBall_zero_iff.mp hz) i j

def vector (v : Lado s → ℂ) : Vec s := (EuclideanSpace.equiv _ _).symm v

theorem peso (h : ∑ t, ‖viva x t‖ ≤ 3*s) (hC : 0 ≤ C)
    (u v : Lado s → ℂ) (hu : ∀ t, ‖u t‖^2 = ‖viva x t‖)
    (hv : ∀ t, ‖v t‖ ≤ C/s) :
    ‖vector (fun t => u t * v t)‖ ≤ Real.sqrt (3*s) * (C/s) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro t _
  change ‖u t * v t‖^2 ≤ _
  rw [norm_mul,mul_pow,hu]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv t) 2) (norm_nonneg _)

theorem columna (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R)
    (j : Lado s) :
    ‖vector (fun i => der x i * K x A z i j)‖ ≤
      R * ‖vector (fun i => der x i * A i j)‖ / (1-R*ρ) := by
  let u := vector (fun i => der x i * A i j)
  let v := vector (fun i => der x i * K x A z i j)
  let w := vector ((sim x A).mulVec v)
  have he : v = z • (u - w) := by
    ext i
    change der x i * K x A z i j =
      z * (der x i * A i j - (sim x A).mulVec v i)
    rw [ecuacion hop hg hz,Matrix.mulVec,dotProduct]
    have hc : (∑ t, sim x A i t * v t) =
        der x i * ∑ t, A i t * viva x t * K x A z t j := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      change sim x A i t * (der x t * K x A z t j) = _
      rw [sim,Matrix.diagonal_mul,Matrix.mul_diagonal,← parte x t]
      ring
    rw [hc]
    ring
  have hlo : ‖w‖ ≤ ρ * ‖v‖ :=
    ((sim x A).l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have hv : ‖v‖ ≤ R * (‖u‖ + ρ * ‖v‖) := by
    calc
      ‖v‖ = ‖z‖ * ‖u - w‖ := by rw [he,norm_smul]
      _ ≤ _ := mul_le_mul hz ((norm_sub_le _ _).trans (add_le_add le_rfl hlo))
        (norm_nonneg _) ((norm_nonneg _).trans hz)
  change ‖v‖ ≤ R * ‖u‖ / (1-R*ρ)
  rw [le_div_iff₀ (sub_pos.mpr hg)]
  linarith only [hv]

theorem conecta (i j : Lado s) :
    ‖∑ t, A i t * viva x t * K x A z t j‖ ≤
    ‖vector (fun t => izq x t * A i t)‖ * ‖vector (fun t => der x t * K x A z t j)‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum ?_) (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun t => ‖izq x t * A i t‖) (fun t => ‖der x t * K x A z t j‖))
  intro t _
  rw [← norm_mul, ← parte x t]
  exact le_of_eq (congrArg norm (by ring))

def precio (R C ρ : ℝ) := R*C + 3*R^2*C^2/(1-R*ρ)

theorem precioUno (hr : 1 ≤ R) (hC : 1 ≤ C) (hg : R*ρ < 1) : 1 ≤ precio R C ρ := by
  have hd := sub_pos.mpr hg
  exact (one_le_mul_of_one_le_of_one_le hr hC).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ 3*R^2*C^2/(1-R*ρ)))

theorem entrada (hs : 0 < s) (hC : 0 ≤ C)
    (h : ∑ t, ‖viva x t‖ ≤ 3*s) (ha : ∀ i j, ‖A i j‖ ≤ C/s)
    (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (hz : ‖z‖ ≤ R)
    (i j : Lado s) : ‖K x A z i j‖ ≤ precio R C ρ / s := by
  have hr := (norm_nonneg _).trans hz
  have hd := sub_pos.mpr hg
  have hI := peso h hC (izq x) (A i) (pesoI x) (ha i)
  have hD := peso h hC (der x) (fun t => A t j) (pesoD x) (fun t => ha t j)
  have hcol := (columna hop hg hz j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hr) hd.le)
  have hm := (conecta (A := A) (x := x) (z := z) i j).trans
    (mul_le_mul hI hcol (norm_nonneg _) ((norm_nonneg _).trans hI))
  rw [ecuacion hop hg hz,norm_mul]
  refine (mul_le_mul hz ((norm_sub_le _ _).trans (add_le_add (ha i j) hm))
    (norm_nonneg _) hr).trans_eq ?_
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hroot : Real.sqrt (3*(s:ℝ)) ^ 2 = 3*s := Real.sq_sqrt (by positivity)
  have aux (t u v : ℝ) : t * (C/s) * (u * (t * (C/s)) / v) =
      u * t^2 * (C/s)^2 / v := by ring
  rw [aux, hroot]
  unfold precio
  field_simp
  ring

section Regularidad

variable {X F I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedCommRing F] [NormedAlgebra ℂ F] [CompleteSpace F]
  [Fintype I] [DecidableEq I] {D B : X → Matrix I I F} {p : X}

omit [CompleteSpace F] in
theorem determinante (hd : ∀ i j, AnalyticAt ℂ (fun y => D y i j) p) :
    AnalyticAt ℂ (fun y => (D y).det) p := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_prod
  exact fun _ _ => hd _ _

theorem cociente (hd : ∀ i j, AnalyticAt ℂ (fun y => D y i j) p)
    (hb : ∀ i j, AnalyticAt ℂ (fun y => B y i j) p) (hu : IsUnit (D p).det) (i j : I) :
    AnalyticAt ℂ (fun y => ((D y)⁻¹ * B y) i j) p := by
  have hi : AnalyticAt ℂ (fun y => Ring.inverse (D y).det) p :=
    AnalyticAt.comp' (f := fun y : X => (D y).det) (x := p)
      (analyticOnNhd_inverse (𝕜 := ℂ) (D p).det hu) (determinante (D := D) hd)
  simp only [Matrix.mul_apply,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply Finset.analyticAt_sum
  intro t _
  refine AnalyticAt.fun_mul (AnalyticAt.fun_mul hi ?_) (hb t j)
  apply determinante
  intro u v
  by_cases h : u = t
  · subst u
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  simp only [Matrix.updateRow_ne h]
  exact hd _ _

end Regularidad

theorem analitica (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) (i j : Lado s) :
    AnalyticOnNhd ℂ (fun z => K x A z i j) (closedBall (0:ℂ) R) := by
  intro z hz
  have hu := unidad hop hg (mem_closedBall_zero_iff.mp hz)
  refine cociente (D := den x A) (B := fun y : ℂ => y • A) ?_ ?_
    ((Matrix.isUnit_iff_isUnit_det _).mp hu) i j
  · intro u v
    simp only [den, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  · intro u v
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact analyticAt_id.fun_mul analyticAt_const

section Ventana

variable {b a : ℝ}

abbrev Cuadro (s : ℕ) (b a : ℝ) := Matrix (Lado s) (Lado s) (Banda b a)

def variableB (b a : ℝ) : Banda b a :=
  ⟨fun y => y.val, Complex.continuous_ofReal.comp continuous_subtype_val⟩

def escalaB (b a : ℝ) (A : Mat s) : Cuadro s b a :=
  Matrix.of (fun i j => variableB b a * algebraMap ℂ (Banda b a) (A i j))

def denB (b a : ℝ) (x : E s) (A : Mat s) : Cuadro s b a :=
  1 + escalaB b a (base x A)

def KB (b a : ℝ) (x : E s) (A : Mat s) : Cuadro s b a :=
  (denB b a x A)⁻¹ * escalaB b a A

def punto (y : ↥(Set.Icc b a)) := ContinuousMap.evalAlgHom ℂ ℂ y

theorem evalEscala (A : Mat s) (y : ↥(Set.Icc b a)) :
    (punto y).mapMatrix (escalaB b a A) = (y.val:ℂ) • A := by
  ext i j
  rfl

theorem evalDen (x : E s) (A : Mat s) (y : ↥(Set.Icc b a)) :
    (punto y).mapMatrix (denB b a x A) = den x A y.val := by
  rw [denB,map_add,map_one,evalEscala]
  rfl

theorem unidadB (hb : 0 < b) (ha : a ≤ R) (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1) :
    IsUnit (denB b a x A).det := by
  apply (ContinuousMap.isUnit_iff_forall_isUnit _).mpr
  intro y
  change IsUnit (punto y (denB b a x A).det)
  rw [AlgHom.map_det,evalDen,← Matrix.isUnit_iff_isUnit_det]
  apply unidad hop hg
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hb.trans_le y.property.1)]
  exact y.property.2.trans ha

theorem evaluacion (hb : 0 < b) (ha : a ≤ R) (hop : ‖sim x A‖ ≤ ρ) (hg : R*ρ < 1)
    (i j : Lado s) (y : ↥(Set.Icc b a)) :
    KB b a x A i j y = K x A y.val i j := by
  have hd := unidadB hb ha hop hg
  have hmap : (punto y).mapMatrix (denB b a x A)⁻¹ = (den x A y.val)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← evalDen,← map_mul,Matrix.nonsing_inv_mul _ hd,map_one]
  change ((punto y).mapMatrix (KB b a x A)) i j = _
  rw [KB,map_mul,hmap,evalEscala]
  rfl

theorem regularEscala {F : E s → Mat s} (b a : ℝ)
    (h : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (i j : Lado s) :
    AnalyticAt ℂ (fun y => escalaB b a (F y) i j) x := by
  simp only [escalaB,Matrix.of_apply,Algebra.algebraMap_eq_smul_one]
  exact analyticAt_const.fun_mul ((h i j).fun_smul analyticAt_const)

theorem regularBase {F : E s → Mat s} (b a : ℝ)
    (h : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (i j : Lado s) :
    AnalyticAt ℂ (fun y => denB b a y (F y) i j) x := by
  simp only [denB,Matrix.add_apply]
  apply AnalyticAt.fun_add analyticAt_const
  refine regularEscala (F := fun y => base y (F y)) b a ?_ i j
  intro u v
  simp only [base,Matrix.mul_diagonal]
  exact (h u v).fun_mul (Masa.regular v x)

theorem regla {F : E s → Mat s} (hb : 0 < b) (ha : a ≤ R)
    (h : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x)
    (hop : ‖sim x (F x)‖ ≤ ρ) (hg : R*ρ < 1) (i j : Lado s) :
    AnalyticAt ℂ (fun y => KB b a y (F y) i j) x :=
  cociente (D := fun y => denB b a y (F y)) (B := fun y => escalaB b a (F y))
    (regularBase b a h) (regularEscala b a h) (unidadB hb ha hop hg) i j

end Ventana

section Fuente

variable {b a c L : ℝ}

/-- Datos del bloque centrado antes de aplicar la inversa. -/
structure BloqueBase (s : ℕ) (c C ρ : ℝ) where
  A : E s → Mat s
  nula : ∀ x ∈ ball (0:E s) (c*s), ∀ i, A x i i = 0
  regular : ∀ i j, AnalyticOnNhd ℂ (fun x => A x i j) (ball 0 (c*s))
  tam : ∀ x ∈ ball (0:E s) (c*s), ∀ i j, ‖A x i j‖ ≤ C/s
  operador : ∀ x ∈ ball (0:E s) (c*s), ‖sim x (A x)‖ ≤ ρ

/-- La rama del determinante queda separada del propagador. -/
structure Rama (s : ℕ) (b a c L R : ℝ) where
  det : E s → ℂ → ℂ
  W : E s → ℂ
  DB : E s → Banda b a
  det1 : ∀ x ∈ ball (0:E s) (c*s), det x 1 = Complex.exp (W x)
  limite : ∀ x ∈ ball (0:E s) (c*s), ‖W x‖ ≤ L
  logDet : AnalyticOnNhd ℂ W (ball 0 (c*s))
  evaluacionD : ∀ x ∈ ball (0:E s) (c*s), ∀ y : ↥(Set.Icc b a), DB x y = det x y.val
  reglaD : AnalyticOnNhd ℂ DB (ball 0 (c*s))
  enD : ∀ x ∈ ball (0:E s) (c*s), AnalyticOnNhd ℂ (det x) (closedBall 0 R)
  precioD : ∀ x ∈ ball (0:E s) (c*s), ∀ y ∈ closedBall (0:ℂ) R, ‖det x y‖ ≤ Real.exp L

variable (hs : 0 < s) (hc : c ≤ 1/2) (hC : 0 ≤ C) (hb : 0 < b)
    (ha : a ≤ R) (hg : R*ρ < 1) (P : BloqueBase s c C ρ) (D : Rama s b a c L R)

def construye (hs : 0 < s) (hc : c ≤ 1/2) (hC : 0 ≤ C) (hb : 0 < b)
    (ha : a ≤ R) (hg : R*ρ < 1) (P : BloqueBase s c C ρ) (D : Rama s b a c L R) :
    Fuente.Datos s b a c L (precio R C ρ) R where
  det := D.det
  W := D.W
  DB := D.DB
  K := fun x z => K x (P.A x) z
  KB := fun x i j => KB b a x (P.A x) i j
  det1 := D.det1
  limite := D.limite
  logDet := D.logDet
  evaluacionD := D.evaluacionD
  evaluacionK := fun x hx => evaluacion hb ha (P.operador x hx) hg
  reglaD := D.reglaD
  reglaK := fun i j x hx => regla (F := P.A) hb ha
    (fun u v => P.regular u v x hx) (P.operador x hx) hg i j
  enD := D.enD
  enK := fun x hx => analitica (P.operador x hx) hg
  precioD := D.precioD
  precioK := fun x hx _ hz => entrada hs hC (Masa.mayorante hc x hx)
    (P.tam x hx) (P.operador x hx) hg (mem_closedBall_zero_iff.mp hz)

theorem resuelve (hr : 0 < R) (hx : x ∈ ball (0:E s) (c*s)) :
    Enlace.Resuelve (construye hs hc hC hb ha hg P D) x :=
  ⟨P.A x, P.nula x hx, germen (P.operador x hx) hg hr⟩

theorem coincide {k : ℕ} {Y : Fin k → Fin k → ℝ} {e : Lado k → Lado s}
    (hr : 0 < R) (hx : x ∈ ball (0:E s) (c*s))
    (hd : D.det x = ReinasDiscos.Ancla.raiz Y)
    (he : ∀ i j, P.A x (e i) (e j) = Canonico.axial Y i j) :
    Enlace.Coincide (construye hs hc hC hb ha hg P D) x Y e :=
  ⟨hd, P.A x, he, germen (P.operador x hx) hg hr⟩

open ReinasFisica ReinasExtraccion ReinasFisica.Fisico

/-- Para Espectral basta construir el bloque sin propagar y la rama de
determinante. La inversa y sus cotas ya no son hipótesis. -/
theorem espectral {T : Finset (Sit s)} {M : Fin s → Fin s → ℝ} {ζ δ : ℝ}
    (hs : 0 < s) (hc : c ≤ 1/2) (hC : 0 ≤ C) (hb : 0 < b)
    (ha : a ≤ R) (hg : R*ρ < 1) (hr : 0 < R) (hc' : 0 < c) (hz : ζ ≤ c)
    (h : ∀ u v : Campo s, Equilibrado M u v c δ →
      ∃ (P : BloqueBase s c C ρ) (D : Rama s b a c L R),
      (D.det 0 = ReinasDiscos.Ancla.raiz M ∧ P.A 0 = Canonico.axial M) ∧
      ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
        D.det (borra U) = ReinasDiscos.Ancla.raiz (Vivos.matriz M u v hu) ∧
        ∀ i j, P.A (borra U) (Bloque.vivo hu i) (Bloque.vivo hu j) =
          Canonico.axial (Vivos.matriz M u v hu) i j) :
    ReinasCatalogo.Enlace.Espectral T M ζ c δ b a R L (precio R C ρ) := by
  intro u v he
  obtain ⟨P,D,⟨hd,hA⟩,hU⟩ := h u v he
  refine ⟨construye hs hc hC hb ha hg P D,fun _ hx =>
    resuelve hs hc hC hb ha hg P D hr hx,?_,?_⟩
  · exact coincide hs hc hC hb ha hg P D hr (mem_ball_self (by positivity)) hd
      (fun i j => by simp only [hA,id_eq])
  intro U ht hu hh
  obtain ⟨hd',hA'⟩ := hU U ht hu hh
  have hx : borra U ∈ ball (0:E s) (c*s) :=
    mem_ball_zero_iff.mpr ((ReinasFisica.Coordenadas.tam U).trans_lt
      (hh.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))))
  exact coincide hs hc hC hb ha hg P D hr hx hd' hA'

end Fuente

end
end ReinasNudos.Disco
