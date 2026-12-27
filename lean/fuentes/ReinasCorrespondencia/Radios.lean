import ReinasCorrespondencia.Cauchy
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
open ReinasCoste

variable {ι : Type} {I : Finset ι} {R B ρ : ℝ} {F : ι → ℂ → ℂ}

def escalon (ρ : ℝ) (f : ℂ → ℂ) (k : ℕ) : ℂ := (ρ:ℂ)^(k+1) * jet f (k+1)

def jetsPaq (ρ : ℝ) (N : ℕ) (I : Finset ι) (F : ι → ℂ → ℂ) : Paquete :=
  ⟨ℕ × ι, (range N) ×ˢ I, fun q => escalon ρ (F q.2) q.1⟩

theorem circuloPaq (hr : 0 < R) (hp : 0 ≤ ρ) (hh : ρ/R ≤ 1/2)
    (hb : 0 ≤ B) (hf : ∀ i ∈ I, DifferentiableOn ℂ (F i) (Metric.closedBall 0 R))
    (he : ∀ z : ℂ, ‖z‖ = R → ∑ i ∈ I, ‖F i z - F i 0‖ ≤ B) (N : ℕ) :
    carga (jetsPaq ρ N I F) ≤ 2*(ρ/R)*B := by
  have hd : 0 ≤ ρ/R := by positivity
  have est (k : ℕ) : ∑ i ∈ I, ‖jet (F i) (k+1)‖ ≤ B / R^(k+1) := by
    have h := cauchyConjunto (F:=fun i z => F i z - F i 0) hr
      (fun i hi => (hf i hi).sub (differentiableOn_const _)) he (k+1)
    exact le_trans (le_of_eq (sum_congr rfl fun i hi =>
      congrArg norm (jetCentrado ((hf i hi).analyticAt (Metric.closedBall_mem_nhds _ hr)) k).symm)) h
  change ∑ x ∈ (range N) ×ˢ I, ‖escalon ρ (F x.2) x.1‖ ≤ _
  rw [sum_product]
  calc
    _ ≤ ∑ k ∈ range N, (1/2:ℝ)^k * (ρ/R*B) := by
      refine sum_le_sum fun k _ => ?_
      simp only [escalon,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp,← mul_sum]
      refine (mul_le_mul_of_nonneg_left (est k) (pow_nonneg hp _)).trans ?_
      rw [show ρ^(k+1)*(B/R^(k+1))=(ρ/R)^k*(ρ/R*B) by
        rw [← mul_assoc,← pow_succ,div_pow]; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hh k) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (mediaGeometrica N) (by positivity)

def hPaq (ρ : ℝ) (N : ℕ) (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ) : MatPaq :=
  fun i j => jetsPaq ρ N I (Y i j)

theorem precioFila (ρ : ℝ) (N : ℕ) (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ)
    (S : Finset Linea) (i : Linea) :
    filaPaq S (hPaq ρ N I Y) i =
      carga (jetsPaq ρ N (S ×ˢ I) (fun p => Y i p.1 p.2)) := by
  simp only [filaPaq,hPaq,jetsPaq,carga,sum_product]
  exact sum_comm

structure Incidencias (S : Finset Linea) (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ)
    (R B s : ℝ) : Prop where
  regular : ∀ i j, ∀ a ∈ I, DifferentiableOn ℂ (Y i j a) (Metric.closedBall 0 R)
  fila : ∀ i, ∀ z : ℂ, ‖z‖ = R →
    ∑ j ∈ S, ∑ a ∈ I, ‖Y i j a z - Y i j a 0‖ ≤ B
  par : ∀ i j, ∀ z : ℂ, ‖z‖ = R →
    ∑ a ∈ I, ‖Y i j a z - Y i j a 0‖ ≤ B/s

theorem radioDesdeDisco {S A D : Finset Linea} {s : ℝ} {Y : Linea → Linea → ι → ℂ → ℂ}
    (hs : 0 < s) (hd : Disjoint A D) (ha : (A.card:ℝ) ≤ s) (hd' : (D.card:ℝ) ≤ s)
    (hr : 0 < R) (hp : 0 ≤ ρ) (hh : ρ/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*(ρ/R)*B) ≤ 1/2) (h : Incidencias S I Y R B s) (N : ℕ) :
    RadioLocal S (pTorres A D s) (hPaq ρ N I Y) (2*(ρ/R)*B) s := by
  refine radioTorres hs hd ha hd' (by positivity) hu ?_ ?_
  · intro i
    rw [precioFila]
    refine circuloPaq hr hp hh hb ?_ ?_ N
    · exact fun p hp' => h.regular i p.1 p.2 (mem_product.mp hp').2
    · intro z hz
      rw [sum_product]
      exact h.fila i z hz
  · intro i j
    rw [mul_div_assoc (2*(ρ/R)) B s]
    exact circuloPaq hr hp hh (by positivity) (h.regular i j) (h.par i j) N

end
end ReinasCorrespondencia
