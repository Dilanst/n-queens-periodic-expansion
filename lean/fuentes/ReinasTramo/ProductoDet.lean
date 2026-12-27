import ReinasTramo.Schur
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace ReinasTramo
open Matrix Finset
set_option maxHeartbeats 1500000

/-- La inversa se separa en la identidad y su corrección antes de
sumar índices. El error de cada entrada conserva el factor 1/n. -/
theorem entradaCociente {r n : ℕ} (W W₀ L : Matrix (Fin r) (Fin r) ℂ) {K ε : ℝ}
    (hn : 0 < n) (hr : r ≤ 6*n) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (hinv : L * W₀ = 1) (hL : ∀ i j, ‖(L - 1) i j‖ ≤ K/n)
    (hW : ∀ i j, ‖(W - W₀) i j‖ ≤ ε/n) (i j : Fin r) :
    ‖(L*W - 1) i j‖ ≤ ε*(1+6*K)/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ 6*n := by exact_mod_cast hr
  have hmat : L*W - 1 = (W-W₀) + (L-1)*(W-W₀) := by
    rw [sub_mul,one_mul,mul_sub,hinv]
    abel
  have hprod : ‖((L-1)*(W-W₀)) i j‖ ≤ (r:ℝ) * ((K/n)*(ε/n)) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k : Fin r, ‖(L-1) i k * (W-W₀) k j‖ ≤ (K/n)*(ε/n) := by
      intro k
      rw [norm_mul]
      exact mul_le_mul (hL i k) (hW k j) (norm_nonneg _) (by positivity)
    simpa using (sum_le_sum (s:=univ) (fun k _ => hterm k))
  rw [hmat, Matrix.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add (hW i j) hprod).trans ?_)
  calc
    _ ≤ ε/n + 6*(n:ℝ)*((K/n)*(ε/n)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hr' (by positivity))
    _ = _ := by field_simp; ring

/-- El cociente de determinantes se obtiene con una inversa izquierda.
No se usan dos ramas separadas del logaritmo. -/
theorem detCociente {r : ℕ} (W W₀ L : Matrix (Fin r) (Fin r) ℂ)
    (hinv : L * W₀ = 1) : (L*W).det = W.det / W₀.det := by
  have h := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_one] at h
  have hne : W₀.det ≠ 0 := by
    intro hz
    simp [hz] at h
  rw [Matrix.det_mul,eq_div_iff hne]
  calc
    _ = W.det * (L.det * W₀.det) := by ring
    _ = _ := by rw [h,mul_one]

/-- Cota para el campo centrado de determinante. En particular,
se trabaja en la rama principal en todo el conjunto controlado. -/
theorem logDetCociente {r n : ℕ} (W W₀ L : Matrix (Fin r) (Fin r) ℂ) {K ε : ℝ}
    (hn : 0 < n) (hr : r ≤ 6*n) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (hs : 6*ε*(1+6*K) ≤ 1/3) (hinv : L * W₀ = 1)
    (hL : ∀ i j, ‖(L - 1) i j‖ ≤ K/n) (hW : ∀ i j, ‖(W - W₀) i j‖ ≤ ε/n) :
    (L*W).det = W.det / W₀.det ∧ ‖Complex.log (W.det / W₀.det)‖ ≤ 1 ∧
      W.det / W₀.det ∈ Complex.slitPlane := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ 6*n := by exact_mod_cast hr
  have hδ : (r:ℝ)*(ε*(1+6*K)/n) ≤ 1/3 := by
    refine (mul_le_mul_of_nonneg_right hr' (by positivity)).trans ?_
    refine le_trans (b:=6*ε*(1+6*K)) (le_of_eq ?_) hs
    field_simp
    ring
  obtain ⟨hb,hp⟩ := logDetCerca (L*W) (by positivity : 0 ≤ ε*(1+6*K)/n) hδ
    (entradaCociente W W₀ L hn hr hK he hinv hL hW)
  have hq := detCociente W W₀ L hinv
  refine ⟨hq,?_⟩
  rw [← hq]
  exact ⟨by linarith only [hb,hδ], hp⟩

/-- El logaritmo del cociente se controla en todo S. Puede tomarse
S igual al disco cerrado interior en la cota de Cauchy. -/
theorem logDetDisco {r n : ℕ} (W : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (L : Matrix (Fin r) (Fin r) ℂ) {K ε : ℝ} {S : Set ℂ}
    (hn : 0 < n) (hr : r ≤ 6*n) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (hs : 6*ε*(1+6*K) ≤ 1/3) (hinv : L * W 0 = 1)
    (hL : ∀ i j, ‖(L - 1) i j‖ ≤ K/n)
    (hW : ∀ t ∈ S, ∀ i j, ‖(W t - W 0) i j‖ ≤ ε/n)
    (hw : ∀ i j, DifferentiableOn ℂ (fun t => W t i j) S) :
    DifferentiableOn ℂ (fun t => Complex.log ((W t).det / (W 0).det)) S ∧
      ∀ t ∈ S, ‖Complex.log ((W t).det / (W 0).det)‖ ≤ 1 := by
  have hc (t : ℂ) (ht : t ∈ S) :=
    logDetCociente (W t) (W 0) L hn hr hK he hs hinv hL (hW t ht)
  have hdet : DifferentiableOn ℂ (fun t => (W t).det) S := by
    simp only [Matrix.det_apply']
    refine DifferentiableOn.sum (A:=fun σ : Equiv.Perm (Fin r) => fun t : ℂ =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, W t (σ i) i) ?_
    intro σ _
    exact (DifferentiableOn.finset_prod (u:=univ)
      (f:=fun i : Fin r => fun t : ℂ => W t (σ i) i)
      (fun i _ => hw (σ i) i)).const_mul _
  exact ⟨(hdet.div_const (W 0).det).clog (fun t ht => (hc t ht).2.2),
    fun t ht => (hc t ht).2.1⟩

end ReinasTramo
