import ReinasNudos

/-! Brecha uniforme en las dos familias de etiquetas. La factorización
de la masa se estima en norma cuadrática sin dividir por masas vivas. -/
namespace ReinasTransferencias.Brecha
open ReinasNudos ReinasNudos.Disco ReinasCatalogo.Masa
open ReinasFisica.Coordenadas ReinasFisica
open Finset Metric Filter
open scoped Classical Matrix Matrix.L2OpNorm Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2200

variable {s : ℕ} {x : E s} {A A₀ : Mat s} {t C ε σ : ℝ}

theorem variacionTotal (x : E s) :
    ∑ i, ‖viva x i - 1‖ ≤ 2 * ‖x‖ := by
  rw [Fintype.sum_sum_type,two_mul]
  simpa only [viva,Sum.elim_inl,Sum.elim_inr,sub_right_comm (1:ℂ) _ (1:ℂ),
    sub_self,zero_sub,norm_neg] using
    add_le_add (variacion Prod.fst x) (variacion Prod.snd x)

/-- Se separan los dos factores de la diferencia de cuadrados. -/
theorem raiz (x : E s) (i : Lado s) :
    ‖Disco.izq x i - 1‖ * (‖Disco.izq x i‖ + 1) ≤ ‖viva x i - 1‖ := by
  have he : ‖Disco.izq x i - 1‖ = |‖Disco.izq x i‖ - 1| := by
    unfold Disco.izq
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [he,← abs_of_nonneg (by positivity : 0 ≤ ‖Disco.izq x i‖ + 1),← abs_mul,
    show (‖Disco.izq x i‖-1)*(‖Disco.izq x i‖+1) = ‖Disco.izq x i‖^2-1 by ring,
    Disco.pesoI]
  simpa only [norm_one] using abs_norm_sub_norm_le (viva x i) 1

theorem cuadradoI (x : E s) (i : Lado s) :
    ‖Disco.izq x i - 1‖^2 ≤ ‖viva x i - 1‖ := by
  rw [sq]
  refine le_trans ?_ (raiz x i)
  exact mul_le_mul_of_nonneg_left
    (by simpa using norm_sub_le (Disco.izq x i) 1) (norm_nonneg _)

theorem cerca (x : E s) (i : Lado s) :
    ‖Disco.der x i - viva x i‖ ≤ ‖viva x i - 1‖ := by
  have hd : ‖Disco.der x i‖ ≤ ‖Disco.izq x i‖ :=
    le_of_sq_le_sq (by rw [Disco.pesoD, Disco.pesoI]) (norm_nonneg _)
  have he : Disco.der x i - viva x i = (1 - Disco.izq x i) * Disco.der x i := by
    rw [sub_mul,one_mul,Disco.parte]
  rw [he,norm_mul,norm_sub_rev]
  exact (mul_le_mul_of_nonneg_left (hd.trans (le_add_of_nonneg_right zero_le_one))
    (norm_nonneg _)).trans (raiz x i)

theorem cuadradoD (x : E s) (i : Lado s) :
    ‖Disco.der x i - 1‖^2 ≤ 6 * ‖viva x i - 1‖ := by
  rcases le_total ‖viva x i - 1‖ 1 with h | h
  · have he : ‖Disco.der x i - 1‖ ≤ 2 * ‖viva x i - 1‖ := by
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (viva x i) _).trans
        (add_le_add (cerca x i) le_rfl)
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
    nlinarith only [h,norm_nonneg (viva x i - 1)]
  · have he : ‖viva x i‖ - 1 ≤ ‖viva x i - 1‖ := by
      simpa only [norm_one] using norm_sub_norm_le (viva x i) 1
    have h1 : ‖Disco.der x i - 1‖ ≤ ‖Disco.der x i‖ + 1 := by
      simpa using norm_sub_le (Disco.der x i) 1
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith only [he,h,Disco.pesoD x i,sq_nonneg (‖Disco.der x i‖-1)]

theorem masaI (hx : x ∈ ball (0:E s) (t*s)) :
    ∑ i, ‖Disco.izq x i - 1‖^2 ≤ 2*t*s := by
  rw [mul_assoc]
  exact ((sum_le_sum fun i _ => cuadradoI x i).trans (variacionTotal x)).trans
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (by norm_num))

theorem masaD (hx : x ∈ ball (0:E s) (t*s)) :
    ∑ i, ‖Disco.der x i - 1‖^2 ≤ 12*t*s := by
  refine (sum_le_sum fun i _ => cuadradoD x i).trans ?_
  rw [← mul_sum]
  linarith only [variacionTotal x,mem_ball_zero_iff.mp hx]

/-- La desigualdad de Frobenius se demuestra sobre vectores euclídeos
para no cambiar la instancia de norma de las matrices. -/
theorem frobenius {B : ℝ} (hB : 0 ≤ B) (h : ∑ i, ∑ j, ‖A i j‖^2 ≤ B^2) :
    ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  change ‖(EuclideanSpace.equiv (Lado s) ℂ).symm (A *ᵥ v)‖ ≤ B * ‖v‖
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖(A *ᵥ v) i‖^2) ≤ B^2 * ∑ j, ‖v j‖^2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h
    (sum_nonneg (fun j _ => sq_nonneg ‖v j‖)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  change ‖∑ j, A i j * v j‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖v j‖)

theorem separa (u v : Lado s → ℂ) {P Q : ℝ}
    (hu : ∑ i, ‖u i‖^2 ≤ P) (hv : ∑ j, ‖v j‖^2 ≤ Q)
    (hm : ∀ i j, ‖A i j‖ ≤ ‖u i‖ * (C/s) * ‖v j‖) :
    ∑ i, ∑ j, ‖A i j‖^2 ≤ P * (C/s)^2 * Q := by
  have hp : 0 ≤ P := (sum_nonneg (fun i _ => sq_nonneg ‖u i‖)).trans hu
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right hu (sq_nonneg (C/s))) hv
    (sum_nonneg (fun j _ => sq_nonneg ‖v j‖)) (mul_nonneg hp (sq_nonneg _)))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hm i j) 2

theorem cantidad (s : ℕ) : ∑ _ : Lado s, ‖(1:ℂ)‖^2 = 2*(s:ℝ) := by
  simp [Lado, Fintype.card_sum, two_mul]

def izquierda (x : E s) (A : Mat s) : Mat s :=
  Matrix.of fun i j => (Disco.der x i - 1) * A i j * Disco.izq x j

def derecha (x : E s) (A : Mat s) : Mat s :=
  Matrix.of fun i j => A i j * (Disco.izq x j - 1)

theorem descompone (x : E s) (A A₀ : Mat s) :
    Disco.sim x A = (A₀ + (izquierda x A + derecha x A)) + (A - A₀) := by
  ext i j
  simp only [Disco.sim, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.sub_apply, izquierda, derecha, Matrix.of_apply]
  ring

theorem primera (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : x ∈ ball (0:E s) (t*s))
    (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C/s) :
    ‖izquierda x A‖ ≤ 6*C*Real.sqrt t := by
  have hl : ∑ i, ‖Disco.izq x i‖^2 ≤ 3*s := by
    simp only [Disco.pesoI]
    exact ReinasCatalogo.Masa.mayorante ht' x hx
  have h : ∀ i j, ‖izquierda x A i j‖ ≤
      ‖Disco.der x i - 1‖ * (C/s) * ‖Disco.izq x j‖ := by
    intro i j
    simp only [izquierda,Matrix.of_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA i j)
      (norm_nonneg _)) (norm_nonneg _)
  refine frobenius (by positivity) ((separa (fun i => Disco.der x i - 1)
    (Disco.izq x) (masaD hx) hl h).trans_eq ?_)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [mul_pow (6*C),Real.sq_sqrt ht]
  field_simp
  ring

theorem segunda (hs : 0 < s) (ht : 0 ≤ t) (hx : x ∈ ball (0:E s) (t*s))
    (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C/s) :
    ‖derecha x A‖ ≤ 2*C*Real.sqrt t := by
  have h : ∀ i j, ‖derecha x A i j‖ ≤
      ‖(1:ℂ)‖ * (C/s) * ‖Disco.izq x j - 1‖ := by
    intro i j
    simp only [derecha,Matrix.of_apply,norm_mul,norm_one,one_mul]
    exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
  refine frobenius (by positivity) ((separa (fun _ => 1) (fun j => Disco.izq x j - 1)
    (cantidad s).le (masaI hx) h).trans_eq ?_)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [mul_pow (2*C),Real.sq_sqrt ht]
  field_simp
  ring

theorem noNeg (hs : 0 < s) (hE : ∀ i j, ‖A i j - A₀ i j‖ ≤ ε/s) : 0 ≤ ε := by
  let i : Lado s := Sum.inl ⟨0,hs⟩
  have h := (norm_nonneg _).trans (hE i i)
  simpa using (le_div_iff₀ (by exact_mod_cast hs : (0:ℝ) < s)).mp h

theorem uniforme (hs : 0 < s) (hE : ∀ i j, ‖A i j - A₀ i j‖ ≤ ε/s) :
    ‖A - A₀‖ ≤ 2*ε := by
  have he := noNeg hs hE
  have h : ∀ i j, ‖(A-A₀) i j‖ ≤ ‖(1:ℂ)‖ * (ε/s) * ‖(1:ℂ)‖ := by
    simpa only [Matrix.sub_apply,norm_one,one_mul,mul_one] using hE
  refine frobenius (by positivity) ((separa (fun _ => 1) (fun _ => 1)
    (cantidad s).le (cantidad s).le h).trans_eq ?_)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  field_simp
  ring

theorem perturbacion {B : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : x ∈ ball (0:E s) (t*s)) (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C/s)
    (hσ : ‖A₀‖ ≤ σ) (hB : ‖A-A₀‖ ≤ B) :
    ‖Disco.sim x A‖ ≤ σ + 8*C*Real.sqrt t + B := by
  rw [descompone x A A₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ hB)
  refine (norm_add_le _ _).trans (add_le_add hσ ?_)
  refine (norm_add_le _ _).trans ?_
  linarith only [primera hs ht ht' hx hC hA, segunda hs ht hx hC hA]

theorem operador (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : x ∈ ball (0:E s) (t*s)) (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C/s)
    (hσ : ‖A₀‖ ≤ σ) (hE : ∀ i j, ‖A i j - A₀ i j‖ ≤ ε/s) :
    ‖Disco.sim x A‖ ≤ σ + 8*C*Real.sqrt t + 2*ε :=
  perturbacion hs ht ht' hx hC hA hσ (uniforme hs hE)

/-- Se cuentan sólo dos subbloques cuando los otros dos son nulos.
La hipótesis se formula para la diferencia de matrices. -/
def cruzada (D : Mat s) : Prop :=
  (∀ i j, D (.inl i) (.inl j) = 0) ∧ (∀ i j, D (.inr i) (.inr j) = 0)

theorem dosBloques (hs : 0 < s) (hE : ∀ i j, ‖A i j - A₀ i j‖ ≤ ε/s)
    (hz : cruzada (A-A₀)) : ‖A-A₀‖ ≤ Real.sqrt 2 * ε := by
  have he := noNeg hs hE
  have ho (i j : Lado s) : ‖(A-A₀) i j‖^2 ≤ (ε/s)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hE i j) 2
  refine frobenius (by positivity) ?_
  simp only [Fintype.sum_sum_type,hz.1,hz.2,norm_zero,show (0:ℝ)^2 = 0 by norm_num,sum_const_zero,zero_add,add_zero]
  refine (add_le_add (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ho (.inl i) (.inr j))))
    (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ho (.inr i) (.inl j))))).trans_eq ?_
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem fino (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : x ∈ ball (0:E s) (t*s)) (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C/s)
    (hσ : ‖A₀‖ ≤ σ) (hE : ∀ i j, ‖A i j - A₀ i j‖ ≤ ε/s)
    (hz : cruzada (A-A₀)) :
    ‖Disco.sim x A‖ ≤ σ + 8*C*Real.sqrt t + Real.sqrt 2*ε :=
  perturbacion hs ht ht' hx hC hA hσ (dosBloques hs hE hz)

def error (C t δ : ℝ) := (C*(Real.exp (2*δ)-1)+t*(C+1))/(1-t)

/-- El corte se fija para toda la clase. También sirve cualquier
contracción positiva más pequeña, sin imponer un umbral al tamaño. -/
theorem radioUniforme (hs : σ < 1) (C c δ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ η →
      σ + 8*Centro.coste C*Real.sqrt (w*c) + 2*error C (w*c) (w*δ) ≤ 1-(1-σ)/2 := by
  let f (w : ℝ) := σ + 8*Centro.coste C*Real.sqrt (w*c) + 2*error C (w*c) (w*δ)
  have hf : ContinuousAt f 0 := by
    unfold f error
    fun_prop (disch := norm_num)
  have h0 : f 0 < 1-(1-σ)/2 := by
    simp only [f,error,zero_mul,mul_zero,Real.sqrt_zero,Real.exp_zero,sub_self,
      add_zero,sub_zero,zero_div]
    linarith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hf (gt_mem_nhds h0))
  refine ⟨min 1 (r/2),by positivity,min_le_left _ _,?_⟩
  intro w hw hw'
  have hm : w ∈ ball (0:ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hw]
    exact (hw'.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  exact le_of_lt (show f w < 1-(1-σ)/2 from hball hm)

theorem radio (hs : σ < 1) (C c δ : ℝ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
      σ + 8*Centro.coste C*Real.sqrt (w*c) + 2*error C (w*c) (w*δ) ≤ 1-(1-σ)/2 := by
  obtain ⟨w,hw,hw',h⟩ := radioUniforme hs C c δ
  exact ⟨w,hw,hw',h w hw le_rfl⟩

end
end ReinasTransferencias.Brecha
