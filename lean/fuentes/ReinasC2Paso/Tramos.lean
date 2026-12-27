import ReinasC2Paso.Cola

/-! Presupuesto del resto para una familia concreta. La elección del
tramo se hace antes de sumar los pesos. Sólo el tramo corto necesita
evaluar la serie completa que corrige el menor. -/
namespace ReinasC2Paso.Tramos
open Finset Filter Topology ReinasUnion.Norma ReinasCierreDos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {s : ℕ} {κ ι τ : Type} [Fintype τ]

/-- En el tramo corto se reparten las dos mitades entre la aproximación
por la serie y su cola. En el largo se acotan ambos términos por separado. -/
def Condicion (A : Finset κ) (r : κ → Fin s) (d : ℕ)
    (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι)
    (T : ι → τ → ℝ) (H : Finset ι) (p : ℕ)
    (a : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ) (x : ℕ → ℝ)
    (F : Finset κ → ℝ) (z : ℝ) : Prop :=
  (∃ (Ψ : Finset κ → ℝ) (R B : ℝ),
    (∀ Y ⊆ A, Tendsto (fun n => Media.polinomio D W L T n a H Y) atTop (𝓝 (Ψ Y))) ∧
    Cola.Mayor A r d a x R B ∧ Cola.volumen A r d D W L T H ≤ R/2 ∧ 0 ≤ R ∧
    precio A r d (fun Y => F Y - Ψ Y) ≤ Real.exp z / 2 ∧
    (1/2:ℝ)^(p+1) * B ≤ Real.exp z / 2) ∨
  (Cola.volumen A r d D W L T H ≤ z - 1 ∧ precio A r d F ≤ Real.exp (z - 1))

variable {A : Finset κ} {r : κ → Fin s} {d : ℕ}
  {D : ι → ι → Prop} {W : ι → Finset κ → ℝ} {L H : Finset ι} {T : ι → τ → ℝ}
  {a : (l : ℕ) → (Fin l → τ) → Finset κ → ℝ} {x : ℕ → ℝ}
  {F : Finset κ → ℝ} {m B C z : ℝ}

theorem precioResto (p : ℕ) (hm : 0 < m) (hB : 0 ≤ B)
    (hp : 4 * Real.exp (C+1)^2 * (B+p) ≤ m)
    (ha : ∀ l ∈ Icc 2 p, 0 ≤ x l ∧ x l * Real.sqrt (m*l)^l ≤ Real.exp (C*l) ∧
      ∀ i, precio A r d (a l i) ≤ x l)
    (h : Condicion A r d D W L T H p a x F z) :
    precio A r d (fun Y => F Y - Media.polinomio D W L T p a H Y) ≤ Real.exp z := by
  let P := Media.polinomio D W L T p a H
  rcases h with ⟨Ψ,R,b,hlim,hmay,hc,hR,hF,hb⟩ | ⟨hv,hF⟩
  · have ht : precio A r d (fun Y => Ψ Y - P Y) ≤ Real.exp z / 2 :=
      (Cola.corta p hR hmay hc hlim).trans hb
    have he (Y : Finset κ) (_hy : Y ⊆ A) : F Y - P Y = (F Y - Ψ Y) + (Ψ Y - P Y) := by
      ring
    refine (coincide A r d _ _ he).trans_le
      ((Centrado.pega A r d (fun Y => F Y - Ψ Y) (fun Y => Ψ Y - P Y)).trans ?_)
    exact (add_le_add hF ht).trans_eq (by ring)
  have ht : precio A r d P ≤ Real.exp (z - 1) :=
    (Cola.largaTaylor (D:=D) (W:=W) (L:=L) (T:=T) (H:=H) p hm hB hp ha).trans
      (Real.exp_le_exp.mpr hv)
  have hsub := triangular A r d F P (-1)
  simp only [neg_one_mul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at hsub
  refine hsub.trans ((add_le_add hF ht).trans ?_)
  rw [← mul_two]
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (z-1)).le).trans_eq ?_
  rw [← Real.exp_add,sub_add_cancel]

end
end ReinasC2Paso.Tramos

