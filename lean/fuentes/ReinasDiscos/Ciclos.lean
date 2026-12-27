import ReinasDiscos.Resolvente
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Rama del logaritmo regular en el origen. Para una matriz M fija se
introduce la variable escalar t y se prueba que det(I-tM) exp(L(t)) es
constante en un disco que contiene [0,1]. Se evita toda elección de rama
para autovalores individuales. -/
namespace ReinasDiscos
open ReinasComponentes ReinasExtraccion ReinasCorrespondencia ReinasUnica
open Filter Topology Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)

theorem derivadaEnUno :
    HasDerivAt (fun t : ℂ => (1 + t • M).det) M.trace 0 := by
  let p := Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
  have h : (fun t : ℂ => (1 + t • M).det) =
      fun t => 1 + M.trace * t + p.divX.divX.eval t * t^2 :=
    funext fun t => Matrix.det_one_add_smul t M
  rw [h]
  have ha := ((hasDerivAt_id' (0:ℂ)).const_mul M.trace).const_add 1
  have hb := (p.divX.divX.hasDerivAt (0:ℂ)).mul (hasDerivAt_pow 2 (0:ℂ))
  simpa using ha.add hb

theorem derivadaDet (t : ℂ) (ht : ‖t • M‖ < 1) :
    HasDerivAt (fun w : ℂ => (1 - w • M).det)
      ((1 - t • M).det * (-(Matrix.trace ((1 - t • M)⁻¹ * M)))) t := by
  let A := 1 - t • M
  let D := A⁻¹ * M
  have hu : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_sub_of_norm_lt_one ht)
  have h : (fun w : ℂ => (1 - w • M).det) =
      fun w => A.det * (1 + (t-w) • D).det := by
    funext w
    rw [← Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul,
      show A * D = M from A.mul_nonsing_inv_cancel_left M hu,sub_smul]
    unfold A
    congr 1
    abel
  rw [h]
  have h₀ : HasDerivAt (fun u : ℂ => (1 + u • D).det) D.trace (t-t) := by
    rw [sub_self]
    exact derivadaEnUno D
  exact (h₀.comp_const_sub t t).const_mul A.det

theorem normaTraza : ‖M.trace‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ := by
  calc
    _ ≤ ∑ i, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖M‖ := by
      refine sum_le_sum fun i hi => ?_
      have h : ‖M i i‖₊ ≤ ‖M‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact (single_le_sum (f:=fun j => ‖M i j‖₊) (fun _ _ => bot_le) hi).trans
          (Finset.le_sup (f:=fun k => ∑ j, ‖M k j‖₊) hi)
      exact h
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

def monTraza (l : ℕ) (t : ℂ) :=
  t^(l+1) * (Matrix.trace (M^(l+1)) / ((l:ℂ)+1))

def logTraza (t : ℂ) := ∑' l, monTraza M l t

theorem derivadaMonTraza (l : ℕ) (t : ℂ) :
    HasDerivAt (monTraza M l) (Matrix.trace ((t • M)^l * M)) t := by
  have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  have h := (hasDerivAt_pow (l+1) t).mul_const (Matrix.trace (M^(l+1)) / ((l:ℂ)+1))
  have he : Matrix.trace ((t • M)^l * M) =
      (↑(l+1:ℕ) * t^(l+1-1)) * (Matrix.trace (M^(l+1)) / ((l:ℂ)+1)) := by
    rw [smul_pow,Matrix.smul_mul,← pow_succ,Matrix.trace_smul,smul_eq_mul,
      Nat.cast_succ,Nat.add_sub_cancel]
    field_simp
    ring
  rw [he]
  exact h

def interiorT := Metric.ball (0:ℂ) (3/2)

theorem normalT (hm : ‖M‖ ≤ 1/2) {t : ℂ} (ht : t ∈ interiorT) :
    ‖t • M‖ ≤ 3/4 := by
  have h : ‖t‖ < 3/2 := by simpa [interiorT,Metric.mem_ball] using ht
  rw [norm_smul]
  exact (mul_le_mul h.le hm (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem precioMonTraza (hm : ‖M‖ ≤ 1/2) (l : ℕ) (t : ℂ) (ht : t ∈ interiorT) :
    ‖monTraza M l t‖ ≤ (Fintype.card ι : ℝ) * (3/4:ℝ)^l := by
  have hp : 1 ≤ ‖(l:ℂ)+1‖ := by
    rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have eq : monTraza M l t = Matrix.trace ((t • M)^(l+1)) / ((l:ℂ)+1) := by
    rw [monTraza,smul_pow,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]
  rw [eq,norm_div]
  refine (div_le_self (norm_nonneg _) hp).trans ((normaTraza _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_pow_le' _ (Nat.succ_pos l)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (normalT M hm ht) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ l)))

theorem derivadaLogTraza (hm : ‖M‖ ≤ 1/2) (t : ℂ) (ht : t ∈ interiorT) :
    HasDerivAt (logTraza M) (Matrix.trace ((1 - t • M)⁻¹ * M)) t := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left (Fintype.card ι : ℝ)
  have ha (l : ℕ) : DifferentiableOn ℂ (monTraza M l) interiorT :=
    fun u _ => (derivadaMonTraza M l u).differentiableAt.differentiableWithinAt
  have hu : IsOpen interiorT := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (logTraza M) interiorT :=
    Complex.differentiableOn_tsum_of_summable_norm hs ha hu (precioMonTraza M hm)
  have h₁ : HasSum (fun l => Matrix.trace ((t • M)^l * M)) (deriv (logTraza M) t) := by
    have h := Complex.hasSum_deriv_of_summable_norm hs ha hu (precioMonTraza M hm) ht
    simpa only [(fun l => (derivadaMonTraza M l t).deriv),logTraza] using h
  have ht' := (normalT M hm ht).trans_lt (by norm_num : (3:ℝ)/4 < 1)
  have h₂ : HasSum (fun l : ℕ => Matrix.trace ((t • M)^l * M))
      (Matrix.trace ((1 - t • M)⁻¹ * M)) := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    have hc : Continuous (Matrix.traceAddMonoidHom ι ℂ) :=
      (show Continuous (fun A : Matrix ι ι ℂ => A.trace) from continuous_id.matrix_trace)
    exact ((hasSum_geom_series_inverse (t • M) ht').mul_right M).map
      (Matrix.traceAddMonoidHom ι ℂ) hc
  rw [← h₁.unique h₂]
  exact (hd.differentiableAt (hu.mem_nhds ht)).hasDerivAt

/-- Fórmula de Jacobi integrada desde cero, sin hipótesis sobre elección
de logaritmos ni multiplicidad de los autovalores. -/
theorem exponencialTraza (hm : ‖M‖ ≤ 1/2) :
    Complex.exp (-logTraza M 1) = (1 - M).det := by
  let f : ℂ → ℂ := fun t => (1 - t • M).det * Complex.exp (logTraza M t)
  have hf (t : ℂ) (ht : t ∈ interiorT) : HasDerivAt f 0 t := by
    have h := (derivadaDet M t ((normalT M hm ht).trans_lt (by norm_num : (3:ℝ)/4 < 1))).mul
      (derivadaLogTraza M hm t ht).cexp
    convert h using 1
    ring
  have h₁ : (1:ℂ) ∈ interiorT := by norm_num [interiorT,Metric.mem_ball]
  have h₀ : (0:ℂ) ∈ interiorT := by norm_num [interiorT,Metric.mem_ball]
  have hc : f 1 = f 0 := IsOpen.is_const_of_deriv_eq_zero
    (show IsOpen interiorT from Metric.isOpen_ball)
    (convex_ball (0:ℂ) (3/2)).isPreconnected
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hf _ ht).deriv) h₁ h₀
  have hz : logTraza M 0 = 0 := by simp [logTraza,monTraza]
  simp only [f,hz,one_smul,zero_smul,sub_zero,Matrix.det_one,Complex.exp_zero,one_mul] at hc
  rw [Complex.exp_neg]
  apply mul_right_cancel₀ (Complex.exp_ne_zero (logTraza M 1))
  rw [inv_mul_cancel₀ (Complex.exp_ne_zero _),hc]

end

theorem logCiclosFisico {S : Finset Linea} {B : MatPaq} {β : TramosB B} {H : AristasZ}
    {z : ℂ} (hb : FondoDos β) (hh : Cuarto S H z) :
    Complex.exp (-2 * ciclosSerie S β H z) = (1 - pasoM S β H z).det := by
  have h : 2 * ciclosSerie S β H z = logTraza (pasoM S β H z) 1 := by
    rw [ciclosSerie,← tsum_mul_left,logTraza]
    refine tsum_congr fun l => ?_
    rw [piezaTraza,monTraza,one_pow,one_mul]
    have hn : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    field_simp
    ring
  rw [neg_mul,h]
  exact exponencialTraza _ (contraccionM hb hh)



/-! El fondo corregido de torres y la dirección axial. -/
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def proyUno (u : ι → ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  fun i j => u i * (u j / (2*(s:ℂ)))

theorem propiedadesUno {u : ι → ℂ} {s : ℝ} (hs : 0 < s)
    (hu : ∑ k, u k * u k = 2*(s:ℂ)) :
    (1 + proyUno u s).det = 2 ∧
    (1 + proyUno u s)⁻¹ = 1 - (1/2:ℂ) • proyUno u s := by
  let v := fun j => u j / (2*(s:ℂ))
  have h : ∑ k, v k * u k = 1 := by
    simp only [v, div_mul_eq_mul_div,← sum_div,hu]
    have h₂ : (2:ℂ)*s ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs.ne')
    exact div_self h₂
  have hl : proyUno u s * proyUno u s = proyUno u s := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change (∑ k, u i * v k * (u k * v j)) = u i * v j
    calc
      _ = u i * (∑ k, v k * u k) * v j := by
        rw [mul_sum,sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h,mul_one]
  constructor
  · have e : proyUno u s = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
      ext i j
      rw [Matrix.mul_apply,Fintype.sum_unique]
      rfl
    rw [e,Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct,h]
    norm_num
  · apply Matrix.inv_eq_right_inv
    rw [add_mul,one_mul,mul_sub,mul_one,Matrix.mul_smul,hl]
    have he : (1/2:ℂ) • proyUno u s + (1/2:ℂ) • proyUno u s = proyUno u s := by
      rw [← add_smul,show (1/2:ℂ)+1/2=1 by norm_num,one_smul]
    calc
      _ = 1 + proyUno u s - ((1/2:ℂ) • proyUno u s + (1/2:ℂ) • proyUno u s) := by abel
      _ = _ := by rw [he,add_sub_cancel_right]

omit [DecidableEq ι] in
/-- Cada columna de incidencia tiene suma axial firmada cero. Esto incluye
la vacante, con ambas sumas vacías. Las masas pueden ser complejas. -/
theorem anulaGram {κ : Type} (I : Finset κ) (v : κ → ι → ℂ) (w : κ → ℂ)
    (u : ι → ℂ) (s : ℝ) (M : Matrix ι ι ℂ)
    (hm : ∀ i j, M i j = ∑ a ∈ I, v a i * w a * v a j)
    (hu : ∀ a ∈ I, ∑ k, u k * v a k = 0) :
    proyUno u s * M = 0 ∧ M * proyUno u s = 0 := by
  constructor
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,proyUno,hm,mul_sum,Matrix.zero_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro a ha
    calc
      _ = u i / (2*(s:ℂ)) * w a * v a j * (∑ k, u k * v a k) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hu a ha,mul_zero]
  · apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,proyUno,hm,sum_mul,Matrix.zero_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro a ha
    calc
      _ = v a i * w a * (u j / (2*(s:ℂ))) * (∑ k, u k * v a k) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hu a ha,mul_zero]

end

section
variable (S A D : Finset Linea)

def unidadEjes (i : S) : ℂ := if i.val ∈ A ∪ D then 1 else 0
def signoEjes (i : S) : ℂ := if i.val ∈ A then 1 else if i.val ∈ D then -1 else 0

def matrizBase (s : ℝ) := 1 + proyUno (unidadEjes S A D) s
def proyeccion (s : ℝ) := proyUno (signoEjes S A D) s

theorem normaEjes {s : ℝ} (ha : A ⊆ S) (hd : D ⊆ S) (had : Disjoint A D)
    (hc : (A.card:ℝ) = s) (hc' : (D.card:ℝ) = s) :
    ∑ i : S, unidadEjes S A D i * unidadEjes S A D i = 2*(s:ℂ) := by
  have h : S.filter (fun i => i ∈ A ∪ D) = A ∪ D := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => union_subset ha hd hi)
  have h₁ : (A.card:ℂ) = (s:ℂ) := by exact_mod_cast hc
  have h₂ : (D.card:ℂ) = (s:ℂ) := by exact_mod_cast hc'
  rw [univ_eq_attach]
  unfold unidadEjes
  rw [sum_attach S (fun i => (if i ∈ A ∪ D then (1:ℂ) else 0) *
    (if i ∈ A ∪ D then 1 else 0))]
  have eq (i : Linea) : (if i ∈ A ∪ D then (1:ℂ) else 0) *
      (if i ∈ A ∪ D then 1 else 0) = if i ∈ A ∪ D then 1 else 0 := by
    split <;> simp
  simp only [eq]
  rw [← sum_filter,h,sum_const,card_union_of_disjoint had,nsmul_eq_mul,mul_one,
    Nat.cast_add,h₁,h₂,two_mul]

theorem fondoTorresCompleto {s : ℝ} (hs : 0 < s)
    (ha : A ⊆ S) (hd : D ⊆ S) (had : Disjoint A D)
    (hc : (A.card:ℝ) = s) (hc' : (D.card:ℝ) = s) :
    (matrizBase S A D s).det = 2 ∧
      fondoM S (tramosTorres A D s) =
        (matrizBase S A D s)⁻¹ - proyeccion S A D s := by
  have h := propiedadesUno hs (normaEjes S A D ha hd had hc hc')
  refine ⟨h.1,?_⟩
  rw [matrizBase,h.2]
  have he : matrizDe S (fun i j => totalPaq (eTorres A D s i j)) =
      (1/2:ℂ) • proyUno (unidadEjes S A D) s + proyeccion S A D s := by
    apply Matrix.ext
    intro i j
    have hi (h : i.val ∈ A) (h' : i.val ∈ D) := disjoint_left.mp had h h'
    have hj (h : j.val ∈ A) (h' : j.val ∈ D) := disjoint_left.mp had h h'
    have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [matrizDe,totalPaq,eTorres,atomoPaq,sum_singleton,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,proyeccion,proyUno,signoEjes,unidadEjes,dTorres,
      filaT,mem_union]
    by_cases h₁ : i.val ∈ A <;> by_cases h₂ : i.val ∈ D <;>
      by_cases h₃ : j.val ∈ A <;> by_cases h₄ : j.val ∈ D <;>
      first | exact (hi h₁ h₂).elim | exact (hj h₃ h₄).elim |
        simp [h₁,h₂,h₃,h₄] <;> field_simp <;> ring
  have ht := matrizTorres S A D s
  rw [he] at ht
  calc
    _ = 1 - ((1/2:ℂ) • proyUno (unidadEjes S A D) s + proyeccion S A D s) :=
      eq_sub_of_add_eq ((add_comm _ _).trans ht)
    _ = _ := by abel

end

open ReinasCoste in
/-- No se presuponen las aproximaciones de `LimiteCircular`. Ambas series
se evalúan a toda longitud en un disco local común. Se identifica también
la rama del logaritmo y el campo en las líneas del soporte. -/
theorem campoNeumann {s : ℕ} {K r : ℝ} {ι κ : Type} {S R₀ C₀ : Finset Linea} {R B : ℝ}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) ≤ T.s)
    (hc₀ : (C₀.card:ℝ) ≤ T.s)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ)
    (h : Incidencias S I Y R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N J : ℕ) (w : ℂ → ℂ) :
    let M := desdeCampos T he hs hn hl hk ha hr₀ hc₀ hr hp hh hb hu hk' I Y h O X hd hx N
    let β := tramosTorres R₀ C₀ T.s
    let H : AristasZ := fun i j z => ∑ a ∈ I, (Y i j a z - Y i j a 0)
    let x : SitiosZ M.T := fun F i j z => ∑ a ∈ O, (X F i j a z - X F i j a 0)
    let d := campoSerie S β (eTorres R₀ C₀ T.s) H
    let c := ciclosSerie S β H
    CampoConexo M (potencialZ s J w c x d) w r J N ∧ c 0 = 0 ∧
    ∀ W P : Matrix S S ℂ, IsUnit W.det → fondoM S β = W⁻¹ - P →
      ∀ᶠ z in 𝓝 (0:ℂ), P * deltaM S H z = 0 → deltaM S H z * P = 0 →
        let V := W + deltaM S H z
        IsUnit V.det ∧ matrizDe S (fun i j => d i j z) = 1 - V⁻¹ + P ∧
          V.det = W.det * Complex.exp (-2 * c z) := by
  intro M β H x d c
  have h₀ (i j : Linea) : H i j 0 = 0 := by simp [H]
  have hH (i j : Linea) : DifferentiableOn ℂ (H i j) (Metric.closedBall 0 R) :=
    DifferentiableOn.sum (A:=fun a z => Y i j a z - Y i j a 0)
      fun a ha => (h.regular i j a ha).sub (differentiableOn_const _)
  have hβ : FondoDos β := torresDos (zero_lt_one.trans_le hs) ha hr₀ hc₀
  have hlim := circulosComunes S (eTorres R₀ C₀ T.s) hr hβ hH h₀
  refine ⟨campoPorConvergencia T he hs hn hl hk ha hr₀ hc₀ hr hp hh hb hu hk' I Y h O X hd hx
    N J w d c hlim.1 hlim.2,?_,?_⟩
  · simp only [c,ciclosSerie,piezaCiclo,h₀,mul_zero,sum_const_zero,tsum_zero]
  · intro W P hw hp'
    obtain ⟨ρ,hρ,_,hQ⟩ := circuloCuarto S hr hH h₀
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hρ] with z hz
    intro hp₁ hp₂
    obtain ⟨he',hv,hd'⟩ := resolventeFisico hβ (hQ z hz) W P hw hp' hp₁ hp₂
    exact ⟨hv,hd',he'.trans (congrArg (W.det * ·) (logCiclosFisico hβ (hQ z hz)).symm)⟩


/-- Identificación del germen de la máscara por columnas de incidencia.
La rama principal sólo se usa en una vecindad del origen. -/
theorem mascaraPorIncidencias {κ : Type} {S A D : Finset Linea} {H : AristasZ} {R s : ℝ}
    (hs : 0 < s) (ha : A ⊆ S) (hd : D ⊆ S) (had : Disjoint A D)
    (hc : (A.card:ℝ) = s) (hc' : (D.card:ℝ) = s)
    (hr : 0 < R) (hH : ∀ i j, DifferentiableOn ℂ (H i j) (Metric.closedBall 0 R))
    (hz : ∀ i j, H i j 0 = 0)
    (I : Finset κ) (v : κ → S → ℂ) (w : κ → ℂ → ℂ)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i j : S, H i j z = ∑ a ∈ I, v a i * w a z * v a j)
    (hu : ∀ a ∈ I, ∑ k, signoEjes S A D k * v a k = 0) :
    let β := tramosTorres A D s
    let d := campoSerie S β (eTorres A D s) H
    let c := ciclosSerie S β H
    ∀ᶠ z in 𝓝 (0:ℂ),
      let W := matrizBase S A D s + deltaM S H z
      IsUnit W.det ∧ matrizDe S (fun i j => d i j z) = 1 - W⁻¹ + proyeccion S A D s ∧
      c z = -Complex.log (W.det / 2) / 2 := by
  intro β d c
  obtain ⟨hw,hb⟩ := fondoTorresCompleto S A D hs ha hd had hc hc'
  have hw' : IsUnit (matrizBase S A D s).det := by rw [hw]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hβ : FondoDos β := torresDos hs had hc.le hc'.le
  obtain ⟨r,hr',_,hQ⟩ := circuloCuarto S hr hH hz
  obtain ⟨u,hu',ha',_⟩ := (circulosComunes S (eTorres A D s) hr hβ hH hz).2
  have hcc : ContinuousAt c 0 := (ha'.differentiableAt (Metric.closedBall_mem_nhds _ hu')).continuousAt
  have h₀ : c 0 = 0 := by
    simp only [c,ciclosSerie,piezaCiclo,hz,mul_zero,sum_const_zero,tsum_zero]
  have hmod : ∀ᶠ z in 𝓝 (0:ℂ), ‖-2 * c z‖ < Real.pi := by
    have h : ContinuousAt (fun z => ‖-2 * c z‖) 0 := (continuousAt_const.mul hcc).norm
    exact h.eventually (gt_mem_nhds (show ‖-2 * c 0‖ < Real.pi by simp [h₀,Real.pi_pos]))
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr',hm,hmod] with z h₁ h₂ h₃
  obtain ⟨hp,hp'⟩ := anulaGram I v (fun a => w a z) (signoEjes S A D) s
    (deltaM S H z) h₂ hu
  obtain ⟨he,hi,he'⟩ := resolventeFisico hβ (hQ z h₁) (matrizBase S A D s)
    (proyeccion S A D s) hw' hb hp hp'
  refine ⟨hi,he',?_⟩
  have hl := abs_lt.mp ((Complex.abs_im_le_norm (-2 * c z)).trans_lt h₃)
  have e : (matrizBase S A D s + deltaM S H z).det / 2 = Complex.exp (-2 * c z) := by
    have hec : Complex.exp (-2 * c z) = (1 - pasoM S β H z).det := logCiclosFisico hβ (hQ z h₁)
    rw [he,hw,hec]
    ring
  rw [e,Complex.log_exp hl.1 hl.2.le]
  ring


/-- Fuera de las líneas vivas desaparecen todos los caminos. En la
longitud cero del campo se usa E y no la identidad. -/
theorem fueraDeLineas {S A D : Finset Linea} (ha : A ⊆ S) (hd : D ⊆ S)
    (s : ℝ) (H : AristasZ) (z : ℂ) (i j : Linea) (hf : i ∉ S ∨ j ∉ S) :
    campoSerie S (tramosTorres A D s) (eTorres A D s) H i j z = 0 := by
  let β := tramosTorres A D s
  have he (u v) (h : u ∉ S ∨ v ∉ S) : dTorres A D s u v = 0 := by
    rcases h with h | h
    · simp [dTorres,show u ∉ A from fun e => h (ha e),show u ∉ D from fun e => h (hd e)]
    · simp [dTorres,filaT,show v ∉ A from fun e => h (ha e),show v ∉ D from fun e => h (hd e)]
  have hb (u v) (hne : u ≠ v) (h : u ∉ S ∨ v ∉ S) : valorB β 1 u v = 0 := by
    change valorB (tramosTorres A D s) 1 u v = 0
    rw [valorTorres,he u v h]
    simp [hne]
  have ht (l : ℕ) : caminoZ S β H (l+1) i j z = 0 := by
    rcases hf with hi | hj
    · have h₀ (n : ℕ) (v : Linea) (hv : v ∈ S) : caminoZ S β H n i v z = 0 := by
        induction n generalizing v with
        | zero => exact hb i v (fun h => hi (h.symm ▸ hv)) (Or.inl hi)
        | succ n ih =>
          rw [caminoZ]
          refine sum_eq_zero fun k _ => mul_eq_zero.mpr (Or.inl ?_)
          exact sum_eq_zero fun u hu => by rw [ih u hu,zero_mul]
      rw [caminoZ]
      refine sum_eq_zero fun k _ => mul_eq_zero.mpr (Or.inl ?_)
      exact sum_eq_zero fun u hu => by rw [h₀ l u hu,zero_mul]
    · rw [caminoZ]
      exact sum_eq_zero fun k hk => by
        rw [hb k j (fun h => hj (h ▸ hk)) (Or.inr hj),mul_zero]
  change campoSerie S β (eTorres A D s) H i j z = 0
  simp only [campoSerie,eTorres,totalPaq,atomoPaq,sum_singleton,he i j hf,Complex.ofReal_zero,
    ht,mul_zero,tsum_zero,add_zero]

def extiendeCero (S : Finset Linea) (K : Matrix S S ℂ) (i j : Linea) : ℂ :=
  if hi : i ∈ S then if hj : j ∈ S then K ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

/-- Primero se cancela la diagonal por la identidad de márgenes. Sumar los
módulos por átomo en esa diagonal perdería la cota de cada par de líneas. -/
def columnasGram {ι : Type} (v : ι → Linea → ℂ) (m : ι → ℂ → ℂ)
    (i j : Linea) (a : ι) (z : ℂ) : ℂ :=
  if i = j then 0 else v a i * m a z * v a j

/-- La variación total es la de Gram, aunque el paquete de los jets
sólo se haya formado fuera de la diagonal. -/
theorem variacionGram {ι : Type} (S : Finset Linea) (I : Finset ι)
    (v : ι → Linea → ℂ) (m : ι → ℂ → ℂ)
    (hmar : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S, ∑ a ∈ I, v a i * m a z * v a i = 1) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ i j : S,
      (∑ a ∈ I, (columnasGram v m i j a z - columnasGram v m i j a 0)) =
      ∑ a ∈ I, v a i * (m a z - m a 0) * v a j := by
  have h₀ := hmar.self_of_nhds
  filter_upwards [hmar] with z hz
  intro i j
  by_cases hij : i.val = j.val
  · have e : i = j := Subtype.ext hij
    subst j
    simp [columnasGram,mul_sub,sub_mul,sum_sub_distrib,hz i,h₀ i]
  · simp only [columnasGram,if_neg hij,mul_sub,sub_mul]

def gramCorregida {ι : Type} (S A D : Finset Linea) (s : ℝ) (I : Finset ι)
    (v : ι → Linea → ℂ) (m : ι → ℂ → ℂ) (z : ℂ) : Matrix S S ℂ :=
  (show Matrix S S ℂ from fun i j => ∑ a ∈ I, v a i * m a z * v a j) + proyeccion S A D s

theorem trasladaGram {ι : Type} (S A D : Finset Linea) (s : ℝ) (I : Finset ι)
    (v : ι → Linea → ℂ) (m : ι → ℂ → ℂ)
    (hmar : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S, ∑ a ∈ I, v a i * m a z * v a i = 1)
    (hbase : gramCorregida S A D s I v m 0 = matrizBase S A D s) :
    let Y := columnasGram v m
    let H : AristasZ := fun i j z => ∑ a ∈ I, (Y i j a z - Y i j a 0)
    ∀ᶠ z in 𝓝 (0:ℂ), gramCorregida S A D s I v m z = matrizBase S A D s + deltaM S H z := by
  intro Y H
  filter_upwards [variacionGram S I v m hmar] with z hz
  rw [← hbase]
  apply Matrix.ext
  intro i j
  have he : deltaM S H z i j = ∑ a ∈ I, v a i * (m a z - m a 0) * v a j := hz i j
  simp only [gramCorregida,Matrix.add_apply,he,mul_sub,sub_mul,sum_sub_distrib]
  abel

theorem conservaRadio {f g : ℂ → ℂ} {r : ℝ} {N : ℕ} {A : SerieUna}
    (h : AlRadio r N f A) (he : f =ᶠ[𝓝 0] g) : AlRadio r N g A := by
  refine ⟨h.1.congr he,?_⟩
  intro k hk
  rw [← jetCongr he,h.2 k hk]

open ReinasCoste in
/-- El potencial de la máscara usa el inverso de W y el logaritmo
normalizado, con columnas de incidencia de suma axial firmada cero. -/
theorem campoDesdeGram {s : ℕ} {K r : ℝ} {ι κ : Type} {S R₀ C₀ : Finset Linea} {R B : ℝ}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) = T.s)
    (hc₀ : (C₀.card:ℝ) = T.s) (hR : R₀ ⊆ S) (hC : C₀ ⊆ S)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (v : ι → Linea → ℂ) (m : ι → ℂ → ℂ)
    (hv : ∀ a ∈ I, ∑ k : S, signoEjes S R₀ C₀ k * v a k = 0)
    (hmar : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S, ∑ a ∈ I, v a i * m a z * v a i = 1)
    (hbase : gramCorregida S R₀ C₀ T.s I v m 0 = matrizBase S R₀ C₀ T.s)
    (h : Incidencias S I (columnasGram v m) R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N J : ℕ) (w : ℂ → ℂ) :
    let Y := columnasGram v m
    let M := desdeCampos T he hs hn hl hk ha hr₀.le hc₀.le hr hp hh hb hu hk' I Y h O X hd hx N
    let x : SitiosZ M.T := fun F i j z => ∑ a ∈ O, (X F i j a z - X F i j a 0)
    let W := gramCorregida S R₀ C₀ T.s I v m
    let d : AristasZ := fun i j z => extiendeCero S (1 - (W z)⁻¹ + proyeccion S R₀ C₀ T.s) i j
    let c : ℂ → ℂ := fun z => -Complex.log ((W z).det / 2) / 2
    CampoConexo M (potencialZ s J w c x d) w r J N := by
  intro Y M x W d c
  let H : AristasZ := fun i j z => ∑ a ∈ I, (Y i j a z - Y i j a 0)
  let β := tramosTorres R₀ C₀ T.s
  let δ : GradosH (hPaq (2*r) N I Y) := fun _ _ q => q.1
  have h₀ (i j : Linea) : H i j 0 = 0 := by simp [H]
  have hH (i j : Linea) : DifferentiableOn ℂ (H i j) (Metric.closedBall 0 R) :=
    DifferentiableOn.sum (A:=fun a z => Y i j a z - Y i j a 0)
      fun a ha => (h.regular i j a ha).sub (differentiableOn_const _)
  have ha' (i j : Linea) : Ajuste r N (H i j) (fun z => valorH δ z i j) :=
    ajusteJets (F:=Y i j) (I:=I) (fun a ha =>
      (h.regular i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  have hβ : FondoDos β := torresDos (zero_lt_one.trans_le hs) ha hr₀.le hc₀.le
  have hlim := circulosComunes S (eTorres R₀ C₀ T.s) hr hβ hH h₀
  have hmask := mascaraPorIncidencias (zero_lt_one.trans_le hs) hR hC ha hr₀ hc₀
    hr hH h₀ I (fun a i => v a i) (fun a z => m a z - m a 0)
    (variacionGram S I v m hmar) hv
  have hW : ∀ᶠ z in 𝓝 (0:ℂ), W z = matrizBase S R₀ C₀ T.s + deltaM S H z :=
    trasladaGram S R₀ C₀ T.s I v m hmar hbase
  refine campoPorEntradas M w J ?_ ?_ ?_
  · intro F i j
    exact ajusteJets (F:=X F i j) (I:=O) (fun a ha =>
      (hd F i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  · intro i j
    have ht := limiteAristaZ S β δ ha' (eTorres R₀ C₀ T.s) i j (hlim.1 i j)
    refine ⟨ht.1,conservaRadio ht.2 ?_⟩
    filter_upwards [hmask,hW] with z h₁ h₂
    change campoSerie S β (eTorres R₀ C₀ T.s) H i j z =
      extiendeCero S (1 - (W z)⁻¹ + proyeccion S R₀ C₀ T.s) i j
    rw [h₂]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [extiendeCero,dif_pos hi,dif_pos hj]
        exact congrArg (fun A : Matrix S S ℂ => A ⟨i,hi⟩ ⟨j,hj⟩) h₁.2.1
      · rw [extiendeCero,dif_pos hi,dif_neg hj]
        exact fueraDeLineas hR hC T.s H z i j (Or.inr hj)
    · rw [extiendeCero,dif_neg hi]
      exact fueraDeLineas hR hC T.s H z i j (Or.inl hi)
  · refine conservaRadio (limiteCiclosZ S β δ ha' hlim.2) ?_
    filter_upwards [hmask,hW] with z h₁ h₂
    change ciclosSerie S β H z = -Complex.log ((W z).det / 2) / 2
    rw [h₂]
    exact h₁.2.2

end
end ReinasDiscos
