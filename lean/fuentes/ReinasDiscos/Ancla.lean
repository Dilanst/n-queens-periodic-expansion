import ReinasComponentes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace ReinasDiscos
open Finset Metric Filter Topology ReinasComponentes.Llegada ReinasInserta ReinasRecorte
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2500000

namespace Ancla

variable {s n J : ℕ} {C R r ρ E W B b A lam : ℝ}

/-- La misma matriz centrada del polinomio de torres, en el espacio
    euclídeo complejo. El adjunto es la traspuesta por ser real. -/
def axial (D : Fin s → Fin s → ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  Matrix.of fun i j => (centrada D (i,j):ℂ)

def modo (D : Fin s → Fin s → ℝ) (i : Fin s) : ℝ :=
  (Matrix.isHermitian_transpose_mul_self (axial D)).eigenvalues i

def determinante (D : Fin s → Fin s → ℝ) (z : ℂ) : ℂ :=
  Matrix.det (1 - z^2 • ((axial D)ᴴ * axial D))

def logRaiz (D : Fin s → Fin s → ℝ) (z : ℂ) : ℂ :=
  -(∑ i, Complex.log (1 - z^2 * (modo D i:ℂ)))/2

def raiz (D : Fin s → Fin s → ℝ) (z : ℂ) := Complex.exp (logRaiz D z)

def techo (C R ρ : ℝ) := (R^2*C^2)*(1-R^2*ρ^2)⁻¹/2

variable {D : Fin s → Fin s → ℝ}

/-- Cotas físicas de la clase de torres. Para las cotas del determinante
    no hacen falta las ecuaciones de margen. -/
structure Clase (D : Fin s → Fin s → ℝ) (C ρ : ℝ) : Prop where
  tam : 0 < s
  uno : 1 ≤ C
  entrada : ∀ i j, 0 ≤ D i j ∧ (s:ℝ)*D i j ≤ C
  operador : ‖axial D‖ ≤ ρ

theorem modoNoNeg (D : Fin s → Fin s → ℝ) (i : Fin s) : 0 ≤ modo D i :=
  Matrix.eigenvalues_conjTranspose_mul_self_nonneg _ _

theorem modoLe (h : Clase D C ρ) (i : Fin s) : modo D i ≤ ρ^2 := by
  letI : Nonempty (Fin s) := ⟨i⟩
  have hh := Matrix.isHermitian_transpose_mul_self (axial D)
  have hm : ‖modo D i‖ ≤ ‖(axial D)ᴴ * axial D‖ :=
    spectrum.norm_le_norm_of_mem (hh.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs,abs_of_nonneg (modoNoNeg _ _),Matrix.l2_opNorm_conjTranspose_mul_self,
    ← sq] at hm
  exact hm.trans (pow_le_pow_left₀ (norm_nonneg _) h.operador 2)

/-- El presupuesto para la suma de los modos es el de Hilbert-Schmidt. -/
theorem trazaModos (D : Fin s → Fin s → ℝ) :
    (∑ i, modo D i) = ∑ j, ∑ i, (centrada D (i,j))^2 := by
  have hh := Matrix.isHermitian_transpose_mul_self (axial D)
  have ht : Matrix.trace ((axial D)ᴴ * axial D) = ∑ i, (modo D i:ℂ) := by
    conv_lhs => rw [hh.spectral_theorem]
    rw [Matrix.trace_mul_cycle,unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← ht,Complex.ofReal_sum,Matrix.trace]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [axial,sq]

theorem totalModos (h : Clase D C ρ) : (∑ i, modo D i) ≤ C^2 := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast h.tam
  have hc (i j) : |centrada D (i,j)| ≤ C/s := by
    obtain ⟨h0,h1⟩ := h.entrada i j
    rw [le_div_iff₀ hs,mul_comm,← abs_of_pos hs,← abs_mul]
    rw [centrada,mul_sub,mul_inv_cancel₀ hs.ne']
    exact abs_le.mpr ⟨by linarith [h.uno,mul_nonneg hs.le h0],by linarith⟩
  rw [trazaModos]
  calc
    _ ≤ ∑ _j : Fin s, ∑ _i : Fin s, (C/s)^2 := by
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      rw [← sq_abs (centrada D _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i j) 2
    _ = C^2 := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

theorem productoModos (D : Fin s → Fin s → ℝ) (z : ℂ) :
    determinante D z = ∏ i, (1 - z^2 * (modo D i:ℂ)) := by
  have hh := Matrix.isHermitian_transpose_mul_self (axial D)
  let U := hh.eigenvectorUnitary
  let Q : Matrix (Fin s) (Fin s) ℂ := U
  let G := (axial D)ᴴ * axial D
  have hu : star Q * Q = 1 := unitary.coe_star_mul_self U
  have hd : star Q * G * Q = Matrix.diagonal (fun i => (modo D i:ℂ)) :=
    hh.star_mul_self_mul_eq_diagonal
  have he : star Q * (1 - z^2 • G) * Q =
      Matrix.diagonal (fun i => 1 - z^2 * (modo D i:ℂ)) := by
    rw [mul_sub,sub_mul,mul_one,hu,Matrix.mul_smul,Matrix.smul_mul,hd,
      ← Matrix.diagonal_smul,← Matrix.diagonal_one,← Matrix.diagonal_sub]
    rfl
  calc
    _ = Matrix.det (star Q * (1 - z^2 • G) * Q) := by
      rw [Matrix.det_mul_right_comm,hu,one_mul]
      rfl
    _ = _ := by rw [he,Matrix.det_diagonal]

theorem modoPonderado (h : Clase D C ρ) {z : ℂ} (hz : ‖z‖ ≤ R) (i : Fin s) :
    ‖z^2 * (modo D i:ℂ)‖ ≤ R^2 * modo D i ∧ R^2 * modo D i ≤ R^2*ρ^2 := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (modoNoNeg D i)]
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (modoNoNeg _ _),
    mul_le_mul_of_nonneg_left (modoLe h i) (sq_nonneg _)⟩

theorem modoEnRama (h : Clase D C ρ) (hg : R^2*ρ^2 < 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) (i : Fin s) :
    1 - z^2 * (modo D i:ℂ) ∈ Complex.slitPlane := by
  obtain ⟨h1,h2⟩ := modoPonderado h hz i
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact (h1.trans h2).trans_lt hg)

theorem logRaizAnalitico (h : Clase D C ρ) (hg : R^2*ρ^2 < 1) :
    DifferentiableOn ℂ (logRaiz D) (closedBall 0 R) := by
  unfold logRaiz
  apply DifferentiableOn.div_const
  apply DifferentiableOn.neg
  refine DifferentiableOn.sum (fun i _ => ?_)
  apply DifferentiableOn.clog
  · fun_prop
  · intro z hz
    exact modoEnRama h hg (by simpa using hz) i

theorem raizInicio (D : Fin s → Fin s → ℝ) : raiz D 0 = 1 := by
  simp [raiz,logRaiz]

theorem raizCuadrada (h : Clase D C ρ) (hg : R^2*ρ^2 < 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) : (raiz D z)^2 * determinante D z = 1 := by
  have he : determinante D z =
      Complex.exp (∑ i, Complex.log (1-z^2 * (modo D i:ℂ))) := by
    rw [productoModos,Complex.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    exact (Complex.exp_log (Complex.mem_slitPlane_iff_arg.mp (modoEnRama h hg hz i)).2).symm
  rw [raiz,he,sq,← Complex.exp_add,← Complex.exp_add,logRaiz]
  ring_nf
  exact Complex.exp_zero

theorem cotaLogModo {u : ℂ} {q : ℝ} (hu : ‖u‖ ≤ q) (hq : q < 1) :
    ‖Complex.log (1-u)‖ ≤ ‖u‖ * (1-q)⁻¹ := by
  have ht := Complex.norm_log_sub_logTaylor_le 0
    (show ‖-u‖ < 1 by rw [norm_neg]; exact hu.trans_lt hq)
  have h : ‖Complex.log (1-u)‖ ≤ ‖u‖ * (1-‖u‖)⁻¹ := by
    simpa [Complex.logTaylor,sub_eq_add_neg] using ht
  exact h.trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left hu 1)) (norm_nonneg _))

theorem cotaLogRaiz (h : Clase D C ρ) (hg : R^2*ρ^2 < 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖logRaiz D z‖ ≤ techo C R ρ := by
  rw [logRaiz,norm_div,norm_neg,RCLike.norm_two,techo]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by norm_num)
  have hq : 0 ≤ (1-R^2*ρ^2)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hg.le)
  calc
    _ ≤ ∑ i, (R^2 * modo D i) * (1-R^2*ρ^2)⁻¹ := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨h1,h2⟩ := modoPonderado h hz i
      exact (cotaLogModo (h1.trans h2) hg).trans (mul_le_mul_of_nonneg_right h1 hq)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (totalModos h) (sq_nonneg _)) hq

/-- Discrepancia aditiva de la ecuación gamma-disk en el polinomio
    normalizado. El parámetro E no incorpora el potencial de la hoja. -/
def GammaDisco (D : Fin s → Fin s → ℝ) (R E : ℝ) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) R, ‖polDisco D z - raiz D z‖ ≤ E/s

theorem dosCotas (h : Clase D C ρ) (hg : R^2*ρ^2 < 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    Real.exp (-(techo C R ρ)) ≤ ‖raiz D z‖ ∧ ‖raiz D z‖ ≤ Real.exp (techo C R ρ) := by
  have hi := (Complex.abs_re_le_norm (logRaiz D z)).trans (cotaLogRaiz h hg hz)
  rw [raiz,Complex.norm_exp,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp hi

theorem cotaPolDisco (h : Clase D C ρ) (hg : R^2*ρ^2 < 1)
    (hγ : GammaDisco D R E) (hE : 0 ≤ E) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) R) :
    ‖polDisco D z‖ ≤ E + Real.exp (techo C R ρ) := by
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast h.tam
  have ht := norm_add_le (polDisco D z - raiz D z) (raiz D z)
  rw [sub_add_cancel] at ht
  refine ht.trans ?_
  exact add_le_add ((hγ _ hz).trans (div_le_self hE hs))
    (dosCotas h hg (by simpa using hz : ‖z‖ ≤ R)).2

/-- La única cota externa que entra en alcanzaUno es la del cociente
    multiplicativo. El factor uniforme se cancela antes de estimar. -/
theorem cotaExterna {P : ℂ → ℂ} (h : Clase D C ρ) (hg : R^2*ρ^2 < 1)
    (hγ : GammaDisco D R E) (hE : 0 ≤ E)
    (hP : ∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W)
    (hB : (E+Real.exp (techo C R ρ))*Real.exp W ≤ B) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖perDisco D z * Complex.exp (-(P z))‖ ≤ B := by
  intro z hz
  rw [discoNormalizado h.tam,Complex.ofReal_exp,mul_comm (Complex.exp _),mul_assoc,
    ← Complex.exp_add,norm_mul,Complex.norm_exp,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re,← sub_eq_add_neg]
  exact (mul_le_mul (cotaPolDisco h hg hγ hE hz) (Real.exp_le_exp.mpr (hP z hz))
    (Real.exp_pos _).le (by positivity)).trans hB

/-- Paso directo de la estimación compleja de la permanente al extremo.
    El umbral es común a todas las matrices y todos los tamaños de hoja. -/
theorem anclaDirecta (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b)
    (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ)
      (C ρ E W B g : ℝ), Clase D C ρ → R^2*ρ^2 < 1 → GammaDisco D R E → 0 ≤ E →
      (∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) →
      (E+Real.exp (techo C R ρ))*Real.exp W ≤ B → constanteRecorte b (baseCoste A) J ≤ B →
      DifferentiableOn ℂ P (closedBall 0 R) → P 1 = ((logUnif s + g : ℝ):ℂ) →
      Apertura (perDisco D) P r b A J n →
      |Hhoja D * Real.exp (-g) - 1| ≤ caja B * pesoOrden n J lam := by
  let d := constanteRecorte b (baseCoste A) J
  have hd : 1 ≤ d := le_max_left _ _
  filter_upwards [realizaRecorte hb (baseCoste_nn hA) J,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop d] with n hrec hn hd'
  intro s D P C ρ E W B g h hg hγ hE hW hM hB hp h1 ha
  have hp' := analiticaDisco hr (hp.mono (closedBall_subset_closedBall hR))
  have hz := perDiferenciable D
  have hz' : AnalyticAt ℂ (perDisco D) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall hz)
  have hloc := hrec _ _ r hr hp'.differentiableAt (aperturaRecorta hA hz' hp' ha)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hδ : d / (n:ℝ)^(J+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hd'.trans (le_self_pow₀ hn' (by omega)))
  rw [← errorPermanente (D:=D) h.tam h1]
  exact alcanzaUno hn (hd.trans hB) hr hR hl hl' he hz hp
    (cotaExterna h hg hγ hE hW hM) hδ
    (colaAdmisible hn hd) (div_le_div_of_nonneg_right hB (by positivity)) hloc

/-- Testigo escalado sobre el plano de la hoja. Se pueden anular entradas.
    El factor q incluye el producto de las vacantes y el cambio de escala. -/
def EntradaDirecta {U : Finset (Finset ℕ)} {L : Finset ℕ} {w : Finset ℕ → ℝ}
    (H : ReinasExtraccion.PlanoTorres s U L w) (V r R b A B : ℝ) (J n : ℕ) : Prop :=
  ∃ (D : Fin s → Fin s → ℝ) (a c : Fin s → ℝ) (q : ℝ) (P : ℂ → ℂ)
      (C ρ E W : ℝ),
    (∀ i j, H.entrada i j = a i * c j * D i j) ∧
    (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, c j) = Real.exp q ∧
    Clase D C ρ ∧ R^2*ρ^2 < 1 ∧ GammaDisco D R E ∧ 0 ≤ E ∧
    (∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) ∧
    (E+Real.exp (techo C R ρ))*Real.exp W ≤ B ∧
    DifferentiableOn ℂ P (closedBall 0 R) ∧ P 1 = ((V-q:ℝ):ℂ) ∧
    Apertura (perDisco D) P r b A J n

theorem controlDirecto (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 < lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hA : 0 ≤ A)
    (hB : constanteRecorte b (baseCoste A) J ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
      {w : Finset ℕ → ℝ} (H : ReinasExtraccion.PlanoTorres s U L w) (V : ℝ),
      EntradaDirecta H V r R b A B J n →
      ControlHoja U w L V (caja (2*B)*pesoOrden n J lam) := by
  filter_upwards [anclaDirecta hr hR hl.le hl' he hb hA J,encogeAncla hl J B]
    with n hn hsml
  intro s U L w H V hh
  obtain ⟨D,a,c,q,P,C,ρ,E,W,hD,hq,h,hg,hγ,hE,hW,hM,hp,hp1,ha⟩ := hh
  let g := V-q-logUnif s
  have hq' : logUnif s + g = V-q := by unfold g; ring
  have herr := hn D P C ρ E W B g h hg hγ hE hW hM hB hp (by rw [hq',hp1]) ha
  refine ⟨s,h.tam,D,q,g,_,H.enlaza D a c q hD hq,herr,hsml,?_⟩
  rw [show q + logUnif s + g - V = 0 by unfold g; ring,abs_zero,zero_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold pesoOrden; positivity)
  unfold caja
  linarith only [show 0 ≤ B^2 * Real.exp 2 by positivity]


end Ancla
end
end ReinasDiscos
