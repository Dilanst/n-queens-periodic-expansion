import ReinasDoble.EquilibrioHija

namespace ReinasDoble.Equilibrio
open Finset ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

variable {U : Atomos} {L P Q : Finset ℕ} {s : ℕ} {w : Finset ℕ → ℂ → ℂ}

def ejePadre (L P Q : Finset ℕ) (i : L) : ℂ := if i.val ∈ P ∪ Q then 1 else 0

theorem cuentaEje (H : FondoAxial U L P Q s) (R : Type) [Semiring R] :
    (∑ i : L, if i.val ∈ P ∪ Q then (1:R) else 0) = (s:R) + s := by
  have he : L.filter (fun k => k ∈ P ∪ Q) = P ∪ Q := by
    ext k
    exact mem_filter.trans (and_iff_right_of_imp fun hk => union_subset H.filas H.cols hk)
  rw [← sumaL L (fun k => if k ∈ P ∪ Q then (1:R) else 0),← sum_filter,he,
    sum_const,nsmul_eq_mul,mul_one,card_union_of_disjoint H.separa,H.nr,H.nc,Nat.cast_add]

theorem entradaPadre (H : FondoAxial U L P Q s) (ho : OrigenPlano U L P Q s w)
    (i j : L) :
    (∑ a ∈ ramaFila U L i.val, if j.val ∈ a then w a 0 else 0) =
      (if i = j then 1 else 0) +
      (if (i.val ∈ P ∧ j.val ∈ Q) ∨ (i.val ∈ Q ∧ j.val ∈ P) then (s:ℂ)⁻¹ else 0) := by
  have he : i = j ↔ i.val = j.val := Subtype.ext_iff
  simp only [he]
  rw [ramaFila,sum_filter]
  refine Eq.trans ?_ (entradaInicial 0 H ho i.property j.property)
  refine sum_congr rfl fun a _ => ?_
  rw [leeColumna,leeColumna]
  split_ifs <;> simp

theorem gramPadre (H : FondoAxial U L P Q s) (ho : OrigenPlano U L P Q s w) :
    gramAxial U L P Q s w 0 = 1 + proyUno (ejePadre L P Q) s := by
  apply Matrix.ext
  intro i j
  have h₀ (t) (h : t ∈ P) (h' : t ∈ Q) := disjoint_left.mp H.separa h h'
  simp only [gramAxial,entrada,entradaPadre H ho i j,signo,Matrix.add_apply,Matrix.one_apply,
    proyUno,ejePadre,mem_union,Complex.ofReal_natCast]
  by_cases h₁ : i.val ∈ P <;> by_cases h₂ : i.val ∈ Q <;>
    by_cases h₃ : j.val ∈ P <;> by_cases h₄ : j.val ∈ Q <;>
    first | exact (h₀ _ h₁ h₂).elim | exact (h₀ _ h₃ h₄).elim |
      simp [h₁,h₂,h₃,h₄,div_eq_mul_inv] <;> ring

theorem filaProyPadre (H : FondoAxial U L P Q s) (hs : 0 < s) (i : L) :
    (∑ j, ‖(1/2:ℂ) * proyUno (ejePadre L P Q) s i j‖) ≤ 1 := by
  have hu : (∑ j : L, ‖ejePadre L P Q j‖) = 2*(s:ℝ) := by
    simp only [ejePadre,apply_ite norm,norm_one,norm_zero,cuentaEje H ℝ,two_mul]
  have hi : ‖ejePadre L P Q i‖ ≤ 1 := by unfold ejePadre; split <;> simp
  have hp : (0:ℝ) < s := by positivity
  simp only [proyUno,norm_mul,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  rw [← mul_sum,← mul_sum,← sum_div,hu,div_self (by positivity),mul_one]
  linarith

/-- El Gram axial del padre en el origen tiene determinante dos.
La inversa usada en todas sus filas es la de la proyección de rango uno. -/
theorem arranque (H : FondoAxial U L P Q s) (hs : 0 < s)
    (ho : OrigenPlano U L P Q s w) :
    (gramAxial U L P Q s w 0).det ≠ 0 ∧ ∀ i, ∑ j, ‖(gramAxial U L P Q s w 0)⁻¹ i j‖ ≤ 2 := by
  have hu : (∑ i : L, ejePadre L P Q i * ejePadre L P Q i) = 2*((s:ℝ):ℂ) := by
    have he (i : L) : ejePadre L P Q i * ejePadre L P Q i =
        if i.val ∈ P ∪ Q then 1 else 0 := by unfold ejePadre; split <;> simp
    simp only [he,cuentaEje H ℂ,Complex.ofReal_natCast,two_mul]
  have h := propiedadesUno (by positivity : (0:ℝ) < s) hu
  rw [gramPadre H ho,h.1,h.2]
  refine ⟨by norm_num,?_⟩
  intro i
  have hi : (∑ j : L, ‖(1 : Matrix L L ℂ) i j‖) = 1 := by
    simp [Matrix.one_apply,apply_ite norm]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  refine (sum_le_sum fun j _ => norm_sub_le _ _).trans ?_
  rw [sum_add_distrib,hi]
  exact (add_le_add (le_refl (1:ℝ)) (filaProyPadre H hs i)).trans_eq (by norm_num)

end
end ReinasDoble.Equilibrio
