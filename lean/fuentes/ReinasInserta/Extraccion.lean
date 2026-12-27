import ReinasTasas
import Mathlib.Analysis.Complex.AbsMax

/-!
# B5. Extracción y control en el disco inicial

La congruencia a orden N se expresa por divisibilidad local entre z^(N+1).
La función auxiliar usa los exponentes de los errores truncados. Se controla
su cociente por el monomio en la frontera del disco doble. Así el resto
de orden alto no exige controlar la partición exacta fuera del germen.
-/

namespace ReinasInserta
open Filter Topology Finset Metric
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {ι : Type} {s : Finset ι} {H : ι → ℂ → ℂ} {r B δ : ℝ} {N : ℕ}

/-- Anulación a orden al menos d como germen en el origen. -/
def DivisibleOrigen (d : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), f z = z^d * g z

/-- El cociente se completa en el origen con su valor local. -/
theorem colaDisco {d : ℕ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 (2*r)))
    (hB : ∀ z ∈ closedBall (0:ℂ) (2*r), ‖f z‖ ≤ B)
    (hg : DivisibleOrigen d f) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (1/2:ℝ)^d := by
  obtain ⟨u,hu,he⟩ := hg
  let q := fun w : ℂ => if w = 0 then u 0 else f w / w^d
  have hq : DifferentiableAt ℂ q 0 := by
    refine hu.congr_of_eventuallyEq ?_
    filter_upwards [he] with w hw
    by_cases hw' : w = 0
    · simp [q,hw']
    simp only [q,if_neg hw',hw,mul_div_cancel_left₀ _ (pow_ne_zero d hw')]
  have hmul (w : ℂ) : f w = w^d * q w := by
    by_cases hw : w = 0
    · subst w
      simpa [q] using he.self_of_nhds
    simp only [q,if_neg hw,mul_div_cancel₀ _ (pow_ne_zero d hw)]
  have hdiff : DifferentiableOn ℂ q (closedBall 0 (2*r)) := by
    intro w hw
    by_cases hw' : w = 0
    · subst w
      exact hq.differentiableWithinAt
    refine ((hf w hw).div (differentiableWithinAt_id.pow d)
        (pow_ne_zero d hw')).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_ne_nhdsWithin hw'] with v hv
      simp [q,hv]
    simp [q,hw']
  have hp : 0 < 2*r := by positivity
  have hc : DiffContOnCl ℂ q (ball 0 (2*r)) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ hp.ne']
  have hle : ‖q z‖ ≤ B / (2*r)^d := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_ ?_
    · rw [frontier_ball _ hp.ne']
      intro w hw
      have ha := hB w (sphere_subset_closedBall hw)
      have hw' : ‖w‖ = 2*r := by simpa only [mem_sphere,dist_zero_right] using hw
      rw [hmul w,norm_mul,norm_pow,hw',mul_comm] at ha
      exact (le_div_iff₀ (by positivity)).mpr ha
    rw [closure_ball _ hp.ne',mem_closedBall,dist_zero_right]
    linarith
  rw [hmul z,norm_mul,norm_pow]
  calc
    _ ≤ r^d * (B / (2*r)^d) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz d) hle (norm_nonneg _) (by positivity)
    _ = B * (1/2:ℝ)^d := by
      rw [show (1/2:ℝ) = r/(2*r) by field_simp,div_pow]
      ring

/-- Datos locales de una partición. R puede ser el polinomio truncado
de log Z - P. Solo su norma en el disco doble y el germen son necesarios. -/
def ErrorLocal (Z P R : ℂ → ℂ) (r δ : ℝ) (N : ℕ) : Prop :=
  DifferentiableOn ℂ R (closedBall 0 (2*r)) ∧
  (∀ z ∈ closedBall (0:ℂ) (2*r), ‖R z‖ ≤ δ) ∧
  DivisibleOrigen (N+1) (fun z => Complex.exp (P z + R z) - Z z)

/-- Datos que se comprueban antes de la continuación. El índice i recorre
los átomos permitidos de una fila. Z y Y son las particiones de padre e hijos. -/
def DatosDisco (s : Finset ι) (H : ι → ℂ → ℂ) (r B δ : ℝ) (N : ℕ) : Prop :=
  0 < r ∧ 0 ≤ δ ∧
  (∀ i ∈ s, DifferentiableOn ℂ (H i) (closedBall 0 (2*r))) ∧
  (∀ z ∈ closedBall (0:ℂ) (2*r), (∑ i ∈ s, ‖H i z‖) ≤ B) ∧
  ∃ (w : ι → ℂ → ℂ) (Z : ℂ → ℂ) (Y : ι → ℂ → ℂ)
    (P : ℂ → ℂ) (Q : ι → ℂ → ℂ) (R : ℂ → ℂ) (T : ι → ℂ → ℂ),
    (∀ᶠ z in 𝓝 (0:ℂ), Z z = ∑ i ∈ s, w i z * Y i z) ∧
    DifferentiableAt ℂ P 0 ∧ ErrorLocal Z P R r δ N ∧
    ∀ i ∈ s, DifferentiableAt ℂ (w i) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), H i z = w i z * Complex.exp (Q i z - P z)) ∧
      ErrorLocal (Y i) (Q i) (T i) r δ N

/-- Identidad exacta del defecto con un resto explícito. -/
theorem extraeDefecto (s : Finset ι) (w Y Q T : ι → ℂ) (P R Z : ℂ)
    (hZ : Z = ∑ i ∈ s, w i * Y i) :
    (∑ i ∈ s, (w i * Complex.exp (Q i - P)) * Complex.exp (T i - R)) - 1 =
    Complex.exp (-(P + R)) *
      ((∑ i ∈ s, w i * (Complex.exp (Q i + T i) - Y i)) -
        (Complex.exp (P + R) - Z)) := by
  simp only [mul_sub,sum_sub_distrib,← hZ,sub_sub_sub_cancel_right,mul_sum]
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_assoc,← Complex.exp_add,mul_left_comm,← Complex.exp_add]
  ring_nf

/-- La extracción módulo z^(N+1) solo emplea el germen de las particiones. -/
theorem germenFila {w Y Q T : ι → ℂ → ℂ} {P R Z : ℂ → ℂ} (hr : 0 < r)
    (hZ : ∀ᶠ z in 𝓝 (0:ℂ), Z z = ∑ i ∈ s, w i z * Y i z)
    (hP : DifferentiableAt ℂ P 0) (hp : ErrorLocal Z P R r δ N)
    (he : ∀ i ∈ s, DifferentiableAt ℂ (w i) 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), H i z = w i z * Complex.exp (Q i z - P z)) ∧
      ErrorLocal (Y i) (Q i) (T i) r δ N) :
    DivisibleOrigen (N+1)
      (fun z => (∑ i ∈ s, H i z * Complex.exp (T i z - R z)) - 1) := by
  obtain ⟨hR,_,u,hu,hu'⟩ := hp
  choose! v hv hv' using fun i hi => (he i hi).2.2.2.2
  have hR' : DifferentiableAt ℂ R 0 := hR.differentiableAt (closedBall_mem_nhds _ (by positivity))
  refine ⟨fun z => Complex.exp (-(P z + R z)) *
    ((∑ i ∈ s, w i z * v i z) - u z), ?_, ?_⟩
  · exact (hP.add hR').neg.cexp.mul ((DifferentiableAt.sum
      (fun i hi => (he i hi).1.mul (hv i hi))).sub hu)
  have hall : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ s,
      H i z = w i z * Complex.exp (Q i z - P z) ∧
      Complex.exp (Q i z + T i z) - Y i z = z^(N+1) * v i z := by
    exact (eventually_all_finset s).mpr fun i hi => (he i hi).2.1.and (hv' i hi)
  filter_upwards [hZ,hu',hall] with z hz hz' hall'
  rw [sum_congr rfl (fun i hi => congrArg (· * Complex.exp (T i z - R z)) (hall' i hi).1)]
  rw [extraeDefecto s (fun i => w i z) (fun i => Y i z) (fun i => Q i z)
    (fun i => T i z) (P z) (R z) (Z z) hz, hz']
  have hs := sum_congr (s₁:=s) rfl (fun i hi =>
    congrArg (w i z * ·) (hall' i hi).2)
  rw [hs,mul_left_comm (z^(N+1))]
  congr 1
  rw [mul_sub,mul_sum]
  simp only [mul_left_comm (z^(N+1)) (w _ z)]


theorem normaFila {a b : ι → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (ha : (∑ i ∈ s, ‖a i‖) ≤ B) (hb : ∀ i ∈ s, ‖b i‖ ≤ A) :
    ‖∑ i ∈ s, a i * b i‖ ≤ B * A := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ha hA)
  rw [sum_mul]
  exact sum_le_sum fun i hi => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb i hi) (norm_nonneg _)

/-- Control del disco pequeño. La cola es la del defecto corregido. -/
theorem discoFila (h : DatosDisco s H r B δ N) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(∑ i ∈ s, H i z) - 1‖ ≤
      B * (2 * δ * Real.exp (2 * δ)) + (B * Real.exp (2 * δ) + 1) * (1/2:ℝ)^(N+1) := by
  obtain ⟨hr,hδ,hH,hB,w,Z,Y,P,Q,R,T,hZ,hP,hR,hT⟩ := h
  let D := closedBall (0:ℂ) (2*r)
  have hz' : z ∈ D := by unfold D; rw [mem_closedBall,dist_zero_right]; linarith

  let E := fun i x => Complex.exp (T i x - R x)
  let g := fun x => (∑ i ∈ s, H i x * E i x) - 1
  have hg : DivisibleOrigen (N+1) g := germenFila hr hZ hP hR hT
  have hd : DifferentiableOn ℂ g D := by
    refine DifferentiableOn.sub (DifferentiableOn.sum (fun i hi => ?_)) (differentiableOn_const 1)
    exact (hH i hi).mul (((hT i hi).2.2.1.sub hR.1).cexp)
  have he (x : ℂ) (hx : x ∈ D) (i) (hi : i ∈ s) : ‖T i x - R x‖ ≤ 2*δ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add ((hT i hi).2.2.2.1 x hx) (hR.2.1 x hx))
  have hbound : ∀ x ∈ D, ‖g x‖ ≤ B * Real.exp (2*δ) + 1 := by
    intro x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq norm_one))
    exact normaFila (Real.exp_pos _).le (hB x hx) (fun i hi =>
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (he x hx i hi)))
  have hcola := colaDisco hr hd hbound hg hz
  have herr : ‖∑ i ∈ s, H i z * (1 - E i z)‖ ≤ B * (2*δ * Real.exp (2*δ)) := by
    refine normaFila (by positivity) (hB z hz') ?_
    intro i hi
    rw [norm_sub_rev]
    have hx := Complex.norm_exp_sub_sum_le_norm_mul_exp (T i z - R z) 1
    simp only [sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at hx
    exact hx.trans (mul_le_mul (he z hz' i hi) (Real.exp_le_exp.mpr (he z hz' i hi))
      (Real.exp_pos _).le (by positivity))
  rw [show (∑ i ∈ s, H i z) - 1 = (∑ i ∈ s, H i z * (1 - E i z)) + g z by
    simp only [g,mul_sub,mul_one,sum_sub_distrib]; ring]
  exact (norm_add_le _ _).trans (add_le_add herr hcola)

/-- Forma absorbida, uniforme en el grado y en el tamaño. -/
theorem discoCorto (h : DatosDisco s H r B δ N) (hB : 0 ≤ B) (hd : δ ≤ 1)
    (hN : (1/2:ℝ)^(N+1) ≤ δ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖(∑ i ∈ s, H i z) - 1‖ ≤ (3*B*Real.exp 2+1)*δ := by
  have hδ := h.2.1
  have he : Real.exp (2*δ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  apply (discoFila h hz).trans
  calc
    _ ≤ B * (2 * δ * Real.exp 2) + (B * Real.exp 2 + 1) * δ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (by positivity)) hB) (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left he hB)
          le_rfl) hN (by positivity) (by positivity))
    _ = _ := by ring

end
end ReinasInserta
