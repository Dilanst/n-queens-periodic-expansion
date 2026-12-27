import ReinasDoble.BordeGamma
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ReinasRefina.Marcos
open Finset ReinasDoble.Borde ReinasDiscos.Ancla ReinasComponentes.Llegada
open scoped Classical ComplexConjugate Matrix InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

variable {s : ℕ} {D : Fin s → Fin s → ℝ}

/-- El orden de las columnas es el que ya fija modo D. En particular
    las multiplicidades y el núcleo no requieren reordenar los radios. -/
def derecha (D : Fin s → Fin s → ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  (Matrix.isHermitian_transpose_mul_self (axial D)).eigenvectorUnitary

def imagen (D : Fin s → Fin s → ℝ) := axial D * derecha D

theorem unitaria (D : Fin s → Fin s → ℝ) : (derecha D)ᴴ * derecha D = 1 :=
  unitary.coe_star_mul_self (Matrix.isHermitian_transpose_mul_self (axial D)).eigenvectorUnitary

theorem unitariaDerecha (D : Fin s → Fin s → ℝ) : derecha D * (derecha D)ᴴ = 1 :=
  unitary.coe_mul_star_self (Matrix.isHermitian_transpose_mul_self (axial D)).eigenvectorUnitary

theorem gram (D : Fin s → Fin s → ℝ) :
    (imagen D)ᴴ * imagen D = Matrix.diagonal (fun j => (modo D j:ℂ)) := by
  have hh : (derecha D)ᴴ * ((axial D)ᴴ * axial D) * derecha D =
      Matrix.diagonal (fun j => (modo D j:ℂ)) :=
    (Matrix.isHermitian_transpose_mul_self (axial D)).star_mul_self_mul_eq_diagonal
  rw [imagen,Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using hh

theorem recupera (D : Fin s → Fin s → ℝ) : imagen D * (derecha D)ᴴ = axial D := by
  rw [imagen,Matrix.mul_assoc,unitariaDerecha,Matrix.mul_one]

theorem ecuacion (D : Fin s → Fin s → ℝ) :
    (axial D)ᴴ * imagen D = derecha D * Matrix.diagonal (fun j => (modo D j:ℂ)) := by
  have h : derecha D * (imagen D)ᴴ = (axial D)ᴴ := by
    rw [imagen,Matrix.conjTranspose_mul,← Matrix.mul_assoc,unitariaDerecha,Matrix.one_mul]
  rw [← gram,← Matrix.mul_assoc,h]

theorem sumaProducto {M : Matrix (Fin s) (Fin s) ℂ} (N : Matrix (Fin s) (Fin s) ℂ)
    (h : ∀ j, ∑ i, M i j = 0) (j : Fin s) : ∑ i, (M*N) i j = 0 := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [← sum_mul,h,zero_mul]

theorem sumaAxial (hc : ∀ j, ∑ i, D i j = 1) (j : Fin s) : ∑ i, axial D i j = 0 := by
  have hs : 0 < s := Fin.pos j
  simp only [axial,Matrix.of_apply,centrada,← Complex.ofReal_sum,sum_sub_distrib,hc,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0),sub_self,Complex.ofReal_zero]

theorem sumaAdjunta (hf : ∀ i, ∑ j, D i j = 1) (j : Fin s) :
    ∑ i, (axial D)ᴴ i j = 0 := by
  have hs : 0 < s := Fin.pos j
  simp only [Matrix.conjTranspose_apply,axial,Matrix.of_apply,Complex.star_def,Complex.conj_ofReal,
    centrada,← Complex.ofReal_sum,sum_sub_distrib,hf,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0),sub_self,Complex.ofReal_zero]

theorem centroDerecha (hf : ∀ i, ∑ j, D i j = 1) (j : Fin s) (hj : sigma D j ≠ 0) :
    ∑ i, derecha D i j = 0 := by
  have hm : modo D j ≠ 0 := by
    intro h
    exact hj (by simp [sigma,h])
  have h := sumaProducto (imagen D) (sumaAdjunta hf) j
  rw [ecuacion] at h
  simp only [Matrix.mul_diagonal,← sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (Complex.ofReal_ne_zero.mpr hm)

/-- La conjugación se incorpora a la segunda familia. Así el producto
    de los dos campos en la identidad radial es bilineal. -/
def marcoDerecho (hf : ∀ i, ∑ j, D i j = 1) : Marco D where
  U := fun i j => conj (derecha D i j)
  orto := by
    intro j k
    have h := congrArg (fun M : Matrix (Fin s) (Fin s) ℂ => M j k) (unitaria D)
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply,
      eq_comm,starRingEnd_self_apply] using h
  centro := by
    intro j hj
    rw [← map_sum,centroDerecha hf j hj,map_zero]

def columna (D : Fin s → Fin s → ℝ) (j : Fin s) : EuclideanSpace ℂ (Fin s) :=
  (WithLp.equiv 2 _).symm ((imagen D)ᵀ j)

theorem productoColumnas (D : Fin s → Fin s → ℝ) (j k : Fin s) :
    ⟪columna D j,columna D k⟫_ℂ = if j = k then (sigma D j:ℂ)^2 else 0 := by
  rw [columna,columna,inner_matrix_col_col,gram,Matrix.diagonal_apply,
    sigma,← Complex.ofReal_pow,Real.sq_sqrt (modoNoNeg D j)]

def activos (D : Fin s → Fin s → ℝ) : Set (Fin s) := {j | sigma D j ≠ 0}

def normal (D : Fin s → Fin s → ℝ) (j : Fin s) : EuclideanSpace ℂ (Fin s) :=
  (sigma D j:ℂ)⁻¹ • columna D j

theorem normales (D : Fin s → Fin s → ℝ) :
    Orthonormal ℂ ((activos D).restrict (normal D)) := by
  rw [orthonormal_iff_ite]
  intro j k
  change ⟪normal D j.val,normal D k.val⟫_ℂ = _
  rw [normal,normal,inner_smul_left,inner_smul_right,productoColumnas]
  by_cases hj : j = k
  · subst k
    have hn : (sigma D j.val:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr j.property
    rw [if_pos rfl,if_pos rfl,map_inv₀,Complex.conj_ofReal]
    field_simp
    exact sq _
  · rw [if_neg (show j.val ≠ k.val from fun e => hj (Subtype.ext e)),if_neg hj,
      mul_zero,mul_zero]

theorem columnaNula {j : Fin s} (hj : sigma D j = 0) : columna D j = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [productoColumnas,if_pos rfl,hj,Complex.ofReal_zero]
  norm_num

/-- Sólo se extiende en el núcleo. La identidad de columnas vale también
    allí porque una columna de norma nula es el vector cero. -/
theorem completa (D : Fin s → Fin s → ℝ) :
    ∃ b : OrthonormalBasis (Fin s) ℂ (EuclideanSpace ℂ (Fin s)),
      ∀ j, (sigma D j:ℂ) • b j = columna D j := by
  obtain ⟨b,hb⟩ := (normales D).exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  refine ⟨b,fun j => ?_⟩
  by_cases h : sigma D j = 0
  · rw [columnaNula h,h,Complex.ofReal_zero,zero_smul]
  · rw [hb j h,normal,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h),one_smul]

theorem marcoIzquierdo (hc : ∀ j, ∑ i, D i j = 1) :
    ∃ A : Marco D, ∀ i k, A.U i k * (sigma D k:ℂ) = imagen D i k := by
  obtain ⟨b,hb⟩ := completa D
  have he (i k : Fin s) : b k i * (sigma D k:ℂ) = imagen D i k := by
    rw [mul_comm]
    exact congrArg (fun z : EuclideanSpace ℂ (Fin s) => z i) (hb k)
  refine ⟨⟨fun i k => b k i,?_,?_⟩,he⟩
  · intro j k
    exact orthonormal_iff_ite.mp b.orthonormal k j
  · intro j hj
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hj)
    rw [zero_mul,sum_mul]
    simp_rw [he]
    exact sumaProducto (derecha D) (sumaAxial hc) j

theorem marcos (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) :
    ∃ A B : Marco D, ∀ i j, (centrada D (i,j):ℂ) =
      ∑ k, A.U i k * (sigma D k:ℂ) * B.U j k := by
  obtain ⟨A,hA⟩ := marcoIzquierdo hc
  refine ⟨A,marcoDerecho hf,fun i j => ?_⟩
  change axial D i j = ∑ k, A.U i k * (sigma D k:ℂ) * conj (derecha D j k)
  rw [← recupera D,Matrix.mul_apply]
  simp only [hA,Matrix.conjTranspose_apply,Complex.star_def]

end
end ReinasRefina.Marcos
