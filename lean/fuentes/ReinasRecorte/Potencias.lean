import ReinasInserta
import Mathlib.Analysis.InnerProductSpace.Basic
namespace ReinasRecorte
open Filter Topology Finset ReinasInserta
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T U : E →L[ℝ] E} {ρ a M ε δ : ℝ} {x y d : E}

def SimetricaD (T : E →L[ℝ] E) : Prop := ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫

theorem iteradaD (ht : ‖T‖ ≤ ρ) (s : ℕ) (v : E) : ‖(T^s) v‖ ≤ ρ^s * ‖v‖ := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hr := (norm_nonneg T).trans ht
    rw [pow_succ', ContinuousLinearMap.mul_apply,pow_succ',mul_assoc]
    exact (T.le_of_opNorm_le ht _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem simetriaPotencia (h : SimetricaD T) (s : ℕ) : SimetricaD (T^s) := by
  intro x y
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih (T x), h x,
      show (T^s * T) = T * T^s by rw [← pow_succ, ← pow_succ']]
    rfl

/-- La perturbación de los factores interiores usa la norma de operador
en el espacio de Hilbert común de las secciones escalonadas y el límite. -/
theorem medioD (ht : ‖T‖ ≤ ρ) (hu : ‖U‖ ≤ ρ) (he : ‖T-U‖ ≤ ε*ρ)
    (hε : 0 ≤ ε) (s : ℕ) (v : E) :
    ‖(T^s) v - (U^s) v‖ ≤ s*ε*ρ^s*‖v‖ := by
  have hr := (norm_nonneg T).trans ht
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    rw [show T ((T^s) v) - U ((U^s) v) = T ((T^s) v - (U^s) v) +
      (T-U) ((U^s) v) by rw [map_sub,ContinuousLinearMap.sub_apply]; abel]
    refine (norm_add_le _ _).trans ?_
    have a := (T.le_of_opNorm_le ht _).trans (mul_le_mul_of_nonneg_left ih hr)
    have b := ((T-U).le_of_opNorm_le he _).trans
      (mul_le_mul_of_nonneg_left (iteradaD hu s v) (mul_nonneg hε hr))
    exact (add_le_add a b).trans_eq (by push_cast; rw [pow_succ]; ring)

/-- El salto d se prueba contra una sola sección y contra T-aI.
La norma de d en L² no aparece en esta estimación. -/
def ExtremoD (T : E →L[ℝ] E) (a M δ : ℝ) (d y : E) : Prop :=
  |⟪d,y⟫| ≤ M*δ ∧ ∀ v : E, |⟪d,T v⟫-a*⟪d,v⟫| ≤ M*δ*‖v‖

def precioD (a M ρ : ℝ) := M + M^2/(ρ-a)

theorem extremoD (ht : ‖T‖ ≤ ρ) (h₀ : 0 ≤ a) (ha : a < ρ) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) (hy : ‖y‖ ≤ M) (hd : ExtremoD T a M δ d y) (s : ℕ) :
    |⟪d,(T^s) y⟫| ≤ precioD a M ρ * δ * ρ^s := by
  have hρ : 0 < ρ := h₀.trans_lt ha
  have hr := sub_pos.mpr ha
  have hcost : a * precioD a M ρ + M*M ≤ ρ * precioD a M ρ := by
    have q : (ρ-a) * (M^2/(ρ-a)) = M^2 := by field_simp
    unfold precioD
    nlinarith only [q,mul_nonneg hr.le hM]
  induction s with
  | zero =>
    simpa using hd.1.trans (mul_le_mul_of_nonneg_right
      (show M ≤ precioD a M ρ by unfold precioD; exact le_add_of_nonneg_right (by positivity)) hδ)
  | succ s ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    let u := (T^s) y
    have huv : ‖u‖ ≤ ρ^s*M :=
      (iteradaD ht s _).trans (mul_le_mul_of_nonneg_left hy (by positivity))
    calc
      _ ≤ |⟪d,T u⟫-a*⟪d,u⟫| + |a*⟪d,u⟫| := by simpa using abs_add_le (⟪d,T u⟫ - a * ⟪d,u⟫) (a * ⟪d,u⟫)
      _ ≤ M*δ*(ρ^s*M) + a*(precioD a M ρ*δ*ρ^s) := by
        rw [abs_mul, abs_of_nonneg h₀]
        exact add_le_add ((hd.2 u).trans (mul_le_mul_of_nonneg_left huv (by positivity)))
          (mul_le_mul_of_nonneg_left ih h₀)
      _ = (a * precioD a M ρ + M*M) * (δ * ρ^s) := by ring
      _ ≤ ρ * precioD a M ρ * (δ * ρ^s) := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = _ := by rw [pow_succ]; ring

def parD (T : E →L[ℝ] E) (x y : E) (s : ℕ) := ⟪x, (T^s) y⟫

theorem precioParD (ht : ‖T‖ ≤ ρ) (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (s : ℕ) : |parD T x y s| ≤ M^2 * ρ^s := by
  have hr := (norm_nonneg T).trans ht
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hx
    ((iteradaD ht s y).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
    (norm_nonneg _) hM).trans_eq (by ring))

theorem diferenciaParD {x' y' : E} (ht : ‖T‖ ≤ ρ) (hu : ‖U‖ ≤ ρ)
    (he : ‖T-U‖ ≤ ε*ρ) (hε : 0 ≤ ε) (hs : SimetricaD U)
    (h₀ : 0 ≤ a) (ha : a < ρ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy' : ‖y'‖ ≤ M)
    (hdx : ExtremoD T a M δ (x'-x) y') (hdy : ExtremoD U a M δ (y'-y) x)
    (s : ℕ) : |parD T x' y' s - parD U x y s| ≤
        (2*precioD a M ρ*δ + M^2*s*ε) * ρ^s := by
  have hr := (norm_nonneg T).trans ht
  have hmid := (abs_real_inner_le_norm x ((T^s) y' - (U^s) y')).trans
    (mul_le_mul hx ((medioD ht hu he hε s y').trans
      (mul_le_mul_of_nonneg_left hy' (by positivity))) (norm_nonneg _) hM)
  rw [show parD T x' y' s - parD U x y s =
      ⟪x'-x,(T^s) y'⟫ + ⟪x,(T^s) y' - (U^s) y'⟫ + ⟪y'-y,(U^s) x⟫ by
    rw [real_inner_comm ((U^s) x), simetriaPotencia hs s, map_sub, inner_sub_left,
      inner_sub_right, inner_sub_right]; unfold parD; ring]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (extremoD ht h₀ ha hδ hM hy' hdx s) hmid))
    (extremoD hu h₀ ha hδ hM hx hdy s)).trans_eq (by ring))

end
end ReinasRecorte
