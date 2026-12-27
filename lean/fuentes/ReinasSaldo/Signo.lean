import ReinasContraccion
/-! Coste por grado de activación. La suma se realiza con signo antes de acotar. -/
namespace ReinasSaldo.Signo
open Finset Filter Metric ReinasTransferencias ReinasContraccion ReinasInserta
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s : ℕ} (q : Finset (Fin s) → ℝ)

def fase (q : Finset (Fin s) → ℝ) := Activa.F univ (id : Fin s → Fin s) (fun S => (q S : ℂ))

def nivel (q : Finset (Fin s) → ℝ) (Y : Finset (Fin s)) (j : ℕ) : ℝ :=
  ∑ U ∈ Y.powerset.filter (fun U => U.card = j), q U

def coste (q : Finset (Fin s) → ℝ) (Y : Finset (Fin s)) : ℝ :=
  ∑ j ∈ range (s+1), |nivel q Y j| * 4^j

theorem evalua (Y : Finset (Fin s)) (z : ℂ) :
    fase q Y z = ∑ S ∈ Y.powerset, (q S:ℂ) * z^S.card := by
  rw [fase,Activa.lectura]
  have he : Y.powerset = (univ : Finset (Fin s)).powerset.filter
      (fun S => S ⊆ Y) := by ext; simp
  rw [he,sum_filter]
  simp only [image_id]

theorem uno (Y : Finset (Fin s)) : (fase q Y 1).re = Filas.cuenta q Y := by
  simp [evalua,Filas.cuenta,Complex.re_sum]

theorem porGrado {K : Type} [AddCommMonoid K] (Y : Finset (Fin s))
    (f : Finset (Fin s) → K) :
    (∑ j ∈ range (s+1), ∑ U ∈ Y.powerset.filter (fun U => U.card = j), f U) =
      ∑ U ∈ Y.powerset, f U := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  have hk : U.card ∈ range (s+1) := mem_range.mpr (Nat.lt_succ_of_le
    (by simpa using card_le_univ U))
  rw [sum_ite_eq,if_pos hk]

theorem polinomio (Y : Finset (Fin s)) (z : ℂ) :
    fase q Y z = ∑ j ∈ range (s+1), (nivel q Y j:ℂ) * z^j := by
  rw [evalua,← porGrado Y (fun U => (q U:ℂ)*z^U.card)]
  refine sum_congr rfl fun j _ => ?_
  rw [nivel,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun U hU => ?_
  rw [(mem_filter.mp hU).2]

theorem frontera (Y : Finset (Fin s)) (z : ℂ) (h : ‖z‖ = 4) :
    ‖fase q Y z‖ ≤ coste q Y := by
  rw [polinomio]
  refine (norm_sum_le _ _).trans ?_
  simp [coste,norm_mul,norm_pow,h,Complex.norm_real,Real.norm_eq_abs]

theorem domina (Y : Finset (Fin s)) :
    coste q Y ≤ Filas.precio q := by
  calc
    _ ≤ ∑ S ∈ Y.powerset, |q S| * (4:ℝ)^S.card := by
      rw [← porGrado Y (fun U => |q U| * 4^U.card)]
      refine sum_le_sum fun j _ => ?_
      unfold nivel
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun U hU => ?_
      rw [(mem_filter.mp hU).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

theorem extendida {B : ℝ} (h : ∀ Y, coste q Y ≤ B) :
    (∀ Y, DifferentiableOn ℂ (fase q Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖fase q Y z‖ ≤ B) ∧ GermenComun (fase q) :=
  ⟨Activa.regular _ _ _, fun Y z hz => (frontera q Y z hz).trans (h Y), Activa.comun _ _ _⟩

/-- Mismo pago prescrito y la misma reserva para cada rama, con
cota sobre sumas por grado. -/
theorem pagos {B : ℝ} (h : ∀ Y, coste q Y ≤ B) :
    ∃ F : Finset (Fin s) → ℂ → ℂ, (∀ Y, (F Y 1).re = Filas.cuenta q Y) ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) ∧ GermenComun F :=
  ⟨fase q,uno q,extendida q h⟩

/-- Un presupuesto independiente de la cara. Sólo se requieren el precio absoluto
y la suma firmada por grado en el conjunto completo. -/
def cupo (q : Finset (Fin s) → ℝ) := (Filas.precio q + coste q univ) / 2

theorem parcial {ι : Type} {S T : Finset ι} (h : S ⊆ T) (f : ι → ℝ) :
    2 * |∑ i ∈ S, f i| ≤ (∑ i ∈ T, |f i|) + |∑ i ∈ T, f i| := by
  have h1 := abs_sum_le_sum_abs f S
  have h2 := abs_sum_le_sum_abs f (T \ S)
  have h3 := abs_sub (∑ i ∈ T, f i) (∑ i ∈ T \ S, f i)
  rw [show (∑ i ∈ T, f i) - (∑ i ∈ T \ S, f i) = ∑ i ∈ S, f i from
    sub_eq_of_eq_add ((sum_sdiff h).symm.trans (add_comm _ _))] at h3
  have ht : (∑ i ∈ T \ S, |f i|) + (∑ i ∈ S, |f i|) = ∑ i ∈ T, |f i| := sum_sdiff h
  linarith only [h1,h2,h3,ht]

theorem uniforme (Y : Finset (Fin s)) : coste q Y ≤ cupo q := by
  have hp : (univ : Finset (Fin s)).powerset = univ := by ext; simp
  unfold cupo Filas.precio coste
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  have ht := porGrado univ (fun U : Finset (Fin s) => |q U| * 4^U.card)
  rw [hp] at ht
  rw [← ht,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  let S := Y.powerset.filter (fun U => U.card = j)
  let T := (univ : Finset (Finset (Fin s))).filter (fun U => U.card = j)
  have hs : S ⊆ T := filter_subset_filter _ (subset_univ _)
  have he : (∑ U ∈ T, |q U| * 4^U.card) = (∑ U ∈ T, |q U|) * 4^j := by
    rw [sum_mul]
    exact sum_congr rfl fun U hU => by rw [(mem_filter.mp hU).2]
  unfold nivel
  rw [hp,he,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (parcial hs q) (by positivity)

theorem mejora : cupo q ≤ Filas.precio q := by
  unfold cupo
  linarith only [domina q univ]

theorem ahorro : Filas.precio q - cupo q =
    (Filas.precio q - coste q univ) / 2 := by
  unfold cupo
  ring

theorem noNeg : 0 ≤ cupo q := by
  refine le_trans ?_ (uniforme q univ)
  unfold coste
  exact sum_nonneg fun j _ => by positivity

end
end ReinasSaldo.Signo

