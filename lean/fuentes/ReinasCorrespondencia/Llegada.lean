import ReinasExtraccion
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasOperador ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {s : ℕ} {U : Atomos} {D : Finset ℕ} {w : Finset ℕ → ℝ}
    {X Y : Fin s → Fin s → ℝ} {P l g δ η : ℝ}

/-- El error se reparte entre filas y columnas antes de sumar.
    Sólo importa la suma de los dos cargos en una permutación. -/
def Traslado (X Y : Fin s → Fin s → ℝ) (η : ℝ) : Prop :=
  ∃ a b : Fin s → ℝ, (∑ i, a i) + (∑ j, b j) ≤ η ∧
    ∀ i j, X i j ≤ Real.exp (a i + b j) * Y i j

theorem trasladaHoja (hx : ∀ i j, 0 ≤ X i j) (hy : ∀ i j, 0 ≤ Y i j)
    (h : Traslado X Y η) : Hhoja X ≤ Real.exp η * Hhoja Y := by
  obtain ⟨a,b,he,hp⟩ := h
  have hp' : perHoja X ≤ Real.exp η * perHoja Y := by
    unfold perHoja
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    refine (prod_le_prod (s:=univ) (fun i _ => hx i (σ i)) (fun i _ => hp i (σ i))).trans ?_
    rw [prod_mul_distrib,← Real.exp_sum,sum_add_distrib,Equiv.sum_comp σ b]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
      (prod_nonneg (fun i _ => hy i (σ i)))
  unfold Hhoja
  rw [← mul_div_assoc,mul_left_comm (Real.exp η)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (by positivity)) (by positivity)

def cargoHoja (η δ : ℝ) := Real.exp η * (1+δ) - 1

theorem mueveRelativo {x y : ℝ} (he : 0 ≤ η) (hd : |y-1| ≤ δ)
    (hu : x ≤ Real.exp η * y) (hl : y ≤ Real.exp η * x) :
    |x-1| ≤ cargoHoja η δ := by
  have hd' := (abs_nonneg _).trans hd
  have hp : 0 ≤ Real.exp η - 1 := sub_nonneg.mpr (Real.one_le_exp he)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  unfold cargoHoja
  apply abs_le.mpr
  constructor
  · by_cases ht : x ≤ 1
    · linarith only [h₁,hl,mul_nonneg hp (sub_nonneg.mpr ht),mul_nonneg hp hd']
    · linarith only [ht,hp,hd',mul_nonneg hp hd']
  · linarith only [hu,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos η).le]

theorem trasladoGamma (hx : ∀ i j, 0 ≤ X i j) (hy : ∀ i j, 0 ≤ Y i j)
    (he : 0 ≤ η) (hu : Traslado X Y η) (hl : Traslado Y X η)
    (hg : |Hhoja Y * Real.exp (-g)-1| ≤ δ) :
    |Hhoja X * Real.exp (-g)-1| ≤ cargoHoja η δ := by
  refine mueveRelativo he hg ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (trasladaHoja hx hy hu) (Real.exp_pos _).le
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (trasladaHoja hy hx hl) (Real.exp_pos _).le

def escalaHoja (H : PlanoTorres s U D w) (u v : Fin s → ℝ) (i j : Fin s) :=
  Real.exp (u i + v j) * H.entrada i j

/-- Positividad sólo en las vacantes. La entrada axial puede ser cero. -/
theorem equilibraConCeros (H : PlanoTorres s U D w) (u v : Fin s → ℝ)
    (hv : ∀ j ∈ H.V, 0 < w {j}) (hw : ∀ i j, 0 ≤ H.entrada i j)
    (hy : ∀ i j, 0 ≤ Y i j) (he : 0 ≤ η)
    (hu : Traslado (escalaHoja H u v) Y η) (hl : Traslado Y (escalaHoja H u v) η)
    (hg : |Hhoja Y * Real.exp (-g)-1| ≤ δ) (hc : cargoHoja η δ ≤ 1/2)
    (hp : |((∑ j ∈ H.V, Real.log (w {j})) - (∑ i, u i) - (∑ j, v j)) +
      logUnif s + g - P| + 2*cargoHoja η δ ≤ l) : Equilibra H P l := by
  have hx (i j) : 0 ≤ escalaHoja H u v i j := mul_nonneg (Real.exp_pos _).le (hw i j)
  refine ⟨escalaHoja H u v,fun i => Real.exp (-u i),fun j => Real.exp (-v j),
    (∑ j ∈ H.V, Real.log (w {j})) - (∑ i, u i) - (∑ j, v j),g,cargoHoja η δ,
    ?_,?_,trasladoGamma hx hy he hu hl hg,hc,hp⟩
  · intro i j
    unfold escalaHoja
    rw [← mul_assoc,← Real.exp_add,← Real.exp_add,show -u i + -v j + (u i + v j) = 0 by ring,
      Real.exp_zero,one_mul]
  · rw [← Real.exp_sum,← Real.exp_sum,sum_neg_distrib,sum_neg_distrib,
      ← Real.exp_add,sub_eq_add_neg,sub_eq_add_neg,add_assoc,Real.exp_add _ (-_ + -_),
      Real.exp_sum]
    exact congrArg (· * _) (prod_congr rfl fun j hj => (Real.exp_log (hv j hj)).symm)

end
end ReinasCorrespondencia
