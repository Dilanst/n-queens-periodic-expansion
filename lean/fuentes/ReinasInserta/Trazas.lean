import ReinasTasas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace ReinasInserta
open Filter Topology Finset ReinasTasas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {r : ℕ}

local notation "Mat" => Matrix (Fin r) (Fin r) ℝ

/-- Jacobi por columnas. Se diferencian los productos de Leibniz y se
reúne cada columna por Cramer, sin dividir por las entradas. -/
theorem jacobiColumnas {A : ℝ → Mat} {B : Mat} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) x) :
    HasDerivAt (fun t => (A t).det) ((A x).adjugate * B).trace x := by
  let w := fun σ : Equiv.Perm (Fin r) => ((Equiv.Perm.sign σ : ℤ):ℝ)
  have hp (σ : Equiv.Perm (Fin r)) :=
    HasDerivAt.finset_prod (u:=univ) (f:=fun j t => A t (σ j) j)
      (f':=fun j => B (σ j) j) (fun j _ => h (σ j) j)
  have hs := HasDerivAt.sum (u:=univ) (fun σ _ => (hp σ).const_mul (w σ))
  have he : (fun t => (A t).det) = fun t => ∑ σ, w σ * ∏ j, A t (σ j) j :=
    funext fun t => Matrix.det_apply' (A t)
  rw [he]
  apply hs.congr_deriv
  simp only [smul_eq_mul,mul_sum,Matrix.trace,Matrix.diag_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hj : ((A x).adjugate * B) j j =
      ((A x).updateCol j (fun i => B i j)).det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [hj,Matrix.det_apply']
  refine sum_congr rfl fun σ _ => congrArg (w σ * ·) ?_
  rw [← prod_erase_mul _ _ (mem_univ j),Matrix.updateCol_self]
  congr 1
  exact prod_congr rfl fun k hk => (Matrix.updateCol_ne (mem_erase.mp hk).1).symm

/-- Derivada entrada a entrada del producto matricial. -/
theorem derivaProducto {A B : ℝ → Mat} {C D : Mat} {x : ℝ}
    (ha : ∀ i j, HasDerivAt (fun t => A t i j) (C i j) x)
    (hb : ∀ i j, HasDerivAt (fun t => B t i j) (D i j) x) (i j : Fin r) :
    HasDerivAt (fun t => (A t * B t) i j) ((C * B x + A x * D) i j) x := by
  simp only [Matrix.add_apply,Matrix.mul_apply,← sum_add_distrib]
  exact HasDerivAt.sum fun k _ => (ha i k).mul (hb k j)

/-- La adjunta es diferenciable también en matrices singulares. -/
theorem derivaAdjunta {A : ℝ → Mat} {B : Mat} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) x) :
    ∃ C : Mat, ∀ i j, HasDerivAt (fun t => (A t).adjugate i j) (C i j) x := by
  let U := fun (i j : Fin r) (t : ℝ) => (A t).updateRow j (Pi.single i 1)
  let V := fun j : Fin r => B.updateRow j 0
  refine ⟨Matrix.of fun i j => ((U i j x).adjugate * V j).trace,fun i j => ?_⟩
  simp only [Matrix.adjugate_apply,Matrix.of_apply]
  apply jacobiColumnas (A:=U i j) (B:=V j)
  intro a b
  by_cases he : a = j
  · subst a
    simp only [U,V,Matrix.updateRow_self,Pi.zero_apply]
    exact hasDerivAt_const _ _
  · simp only [U,V,Matrix.updateRow_ne he]
    exact h a b

/-- La ecuación adj(A) A = det(A) I da el segundo término sin derivar
una inversa ni exigir regularidad de A fuera de un entorno del origen. -/
theorem dosTrazasDeriv {A B : ℝ → Mat} {C : Mat}
    (ha : ∀ x i j, HasDerivAt (fun t => A t i j) (B x i j) x)
    (hb : ∀ i j, HasDerivAt (fun t => B t i j) (C i j) 0)
    (hd : (A 0).det ≠ 0) :
    let U := (A 0)⁻¹ * B 0
    let V := (A 0)⁻¹ * C
    let d := datoT (fun t => (A t).det)
    d.uno/d.base = U.trace ∧
      d.dos/d.base - (d.uno/d.base)^2 = V.trace - (U * U).trace := by
  let U := (A 0)⁻¹ * B 0
  let V := (A 0)⁻¹ * C
  let d := (A 0).det
  let J := fun t => (A t).adjugate
  let F := fun t => (A t).det
  have hm (E : Mat) : A 0 * ((A 0)⁻¹ * E) = E := by
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
  have hj (E : Mat) : J 0 * E = d • ((A 0)⁻¹ * E) := by
    calc
      _ = J 0 * (A 0 * ((A 0)⁻¹ * E)) := by rw [hm]
      _ = _ := by rw [← Matrix.mul_assoc,show J 0 * A 0 = d • 1 from Matrix.adjugate_mul _,
        Matrix.smul_mul,Matrix.one_mul]
  have hf : deriv F = fun t => (J t * B t).trace :=
    funext fun t => (jacobiColumnas (ha t)).deriv
  have h₁ : (J 0 * B 0).trace = d * U.trace := by
    rw [hj,Matrix.trace_smul,smul_eq_mul]
  obtain ⟨K,hK⟩ := derivaAdjunta (ha 0)
  have hk : K * A 0 + J 0 * B 0 = (d * U.trace) • (1 : Mat) := by
    ext i j
    have h := derivaProducto (A:=J) hK (ha 0) i j
    have he : (fun t => (J t * A t) i j) = fun t => F t * (1 : Mat) i j := by
      funext t
      rw [show J t * A t = F t • 1 from Matrix.adjugate_mul _]
      rfl
    rw [he] at h
    rw [← h₁]
    exact h.unique ((jacobiColumnas (ha 0)).mul_const ((1 : Mat) i j))
  have hk' : K * B 0 = (d * U.trace) • U - d • (U * U) := by
    have hx := congrArg (fun Z : Mat => Z * U) hk
    dsimp only at hx
    rw [Matrix.add_mul,Matrix.mul_assoc,show A 0 * U = B 0 from hm _,hj,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul] at hx
    exact eq_sub_of_add_eq hx
  have h₂ : deriv (fun t => (J t * B t).trace) 0 =
      (K * B 0 + J 0 * C).trace :=
    (HasDerivAt.sum (u:=univ) fun i _ => derivaProducto (A:=J) hK hb i i).deriv
  change dM 1 F / d = U.trace ∧ dM 2 F / d - (dM 1 F / d)^2 = V.trace - (U * U).trace
  rw [dMs 1,dMs 0,dMs 0,dM0,dM0,hf]
  dsimp only
  rw [h₁,h₂,hk',hj,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
  change d * U.trace / d = U.trace ∧
    (d * U.trace * U.trace - d * (U * U).trace + d * V.trace) / d -
      (d * U.trace / d)^2 = V.trace - (U * U).trace
  have hd' : d ≠ 0 := hd
  constructor <;> field_simp <;> ring

/-- Conversión finita para cualquier matriz de tríos. El dato de orden
dos usa la segunda derivada sin dividir por el factorial. -/
theorem dosTrazas (A B C : Mat) (hd : A.det ≠ 0) :
    let U := A⁻¹ * B
    let V := A⁻¹ * C
    let T := determinanteT (fun i j => ⟨A i j,B i j,C i j⟩)
    T.uno / T.base = U.trace ∧
      T.dos / T.base - (T.uno / T.base)^2 = V.trace - (U * U).trace := by
  let F := fun t : ℝ => Matrix.of fun i j => A i j + t * (B i j + t * (C i j / 2))
  let G := fun t : ℝ => Matrix.of fun i j => B i j + t * C i j
  have h₀ : F 0 = A := by ext i j; simp [F]
  have h₀' : G 0 = B := by ext i j; simp [G]
  have ha (x : ℝ) (i j : Fin r) :
      HasDerivAt (fun t => F t i j) (G x i j) x := by
    have ht := hasDerivAt_id' x
    apply ((ht.mul ((ht.mul_const (C i j / 2)).const_add (B i j))).const_add
      (A i j)).congr_deriv
    simp only [G,Matrix.of_apply]
    ring
  have hb (i j : Fin r) : HasDerivAt (fun t => G t i j) (C i j) 0 := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (C i j)).const_add (B i j))
  have h := dosTrazasDeriv (A:=F) (B:=G) ha hb (by rwa [h₀])
  have he (i j : Fin r) : datoT (fun t => F t i j) = ⟨A i j,B i j,C i j⟩ := by
    have hder : deriv (fun t => F t i j) = fun t => G t i j :=
      funext fun x => (ha x i j).deriv
    simp only [datoT,dMs 1,dMs 0,dM0,hder,(hb i j).deriv,h₀,h₀']
  have hf (i j : Fin r) : AnalyticAt ℝ (fun t => F t i j) 0 :=
    analyticAt_const.fun_add (analyticAt_id.fun_mul
      (analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)))
  rw [datoDet F hf,h₀,h₀'] at h
  simp_rw [he] at h
  exact h

end
end ReinasInserta
