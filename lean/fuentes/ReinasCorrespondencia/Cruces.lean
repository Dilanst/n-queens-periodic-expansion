import ReinasCorrespondencia.Radios
import ReinasCorrespondencia.Circulo
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
open ReinasCoste

variable {U : Atomos} {L : Finset ℕ} {x : Finset ℕ → ℂ → ℂ}
    {s : ℕ} {R B K A : ℝ} {S : Finset Linea} {c : Linea → ℕ}

def precioLinea (U : Atomos) (x : Finset ℕ → ℂ → ℂ) (z : ℂ) (i : ℕ) :=
  ∑ e ∈ U with i ∈ e, ‖x e z - x e 0‖

/-- El presupuesto de disco sale de las cotas de línea. Sólo se pide
    O(s) para el número de líneas, no que todas las hijas tengan 6s líneas. -/
theorem discoDeLineas (hr : 0 < R) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hl : (L.card:ℝ) ≤ K*s)
    (hf : ∀ e ∈ U, DifferentiableOn ℂ (x e) (Metric.closedBall 0 R))
    (ha : ∀ e ∈ U, ¬e ⊆ L → ∀ z : ℂ, ‖z‖ = R → x e z = x e 0)
    (hm : ∀ z : ℂ, ‖z‖ = R → ∀ i ∈ L, precioLinea U x z i ≤ B) :
    Disco U L x s R (K*B) := by
  refine ⟨hr,mul_nonneg hk hb,hf,ha,?_⟩
  intro z hz
  have h := sum_le_sum (hm z hz)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl hb).trans_eq (by ring))

def comun (c : Linea → ℕ) (i j : Linea) (e : Finset ℕ) : Prop :=
  i ≠ j ∧ c i ∈ e ∧ c j ∈ e

def cruce (c : Linea → ℕ) (x : Finset ℕ → ℂ → ℂ) (i j : Linea)
    (e : Finset ℕ) (z : ℂ) := if comun c i j e then x e z else 0

theorem precioCruce (c : Linea → ℕ) (x : Finset ℕ → ℂ → ℂ) (i j : Linea)
    (e : Finset ℕ) (z : ℂ) :
    ‖cruce c x i j e z - cruce c x i j e 0‖ =
      if comun c i j e then ‖x e z - x e 0‖ else 0 := by
  unfold cruce
  split <;> simp

theorem precioFilaCruces (hi : Set.InjOn c S) (hv : ∀ e ∈ U, e.card ≤ 4)
    (i : Linea) (z : ℂ) :
    ∑ j ∈ S, ∑ e ∈ U, ‖cruce c x i j e z - cruce c x i j e 0‖ ≤
      4 * precioLinea U x z (c i) := by
  simp only [precioCruce,precioLinea,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  by_cases ht : c i ∈ e
  · rw [if_pos ht,← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    let D := S.filter (fun j => comun c i j e)
    have him : D.image c ⊆ e := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hk).2.2.2
    have hin : Set.InjOn c D := hi.mono (show (D:Set Linea) ⊆ S from filter_subset _ _)
    have hcard : D.card ≤ 4 := by
      rw [← card_image_of_injOn hin]
      exact (card_le_card him).trans (hv e he)
    exact_mod_cast hcard
  · simp [comun,ht]

theorem incidenciasFisicas (hs : 0 < s) (hb : 0 ≤ B)
    (hi : Set.InjOn c S) (hv : ∀ e ∈ U, e.card ≤ 4)
    (hf : ∀ e ∈ U, DifferentiableOn ℂ (x e) (Metric.closedBall 0 R))
    (hm : ∀ z : ℂ, ‖z‖ = R → ∀ i, precioLinea U x z (c i) ≤ B)
    (hd : ∀ i j, (U.filter (comun c i j)).card ≤ 2)
    (hp : ∀ i j, ∀ e ∈ U, comun c i j e → ∀ z : ℂ, ‖z‖ = R → ‖x e z - x e 0‖ ≤ 2*B/s) :
    Incidencias S U (cruce c x) R (4*B) s := by
  refine ⟨?_,?_,?_⟩
  · intro i j e he
    unfold cruce
    by_cases h : comun c i j e
    · simpa only [if_pos h] using hf e he
    · simp only [if_neg h]
      exact differentiableOn_const _
  · intro i z hz
    exact (precioFilaCruces hi hv i z).trans
      (mul_le_mul_of_nonneg_left (hm z hz i) (by norm_num))
  · intro i j z hz
    simp only [precioCruce]
    rw [← sum_filter]
    have ht : ((U.filter (comun c i j)).card:ℝ) ≤ 2 := by exact_mod_cast hd i j
    refine (sum_le_sum (s:=U.filter (comun c i j)) (fun e he =>
      hp i j e (mem_filter.mp he).1 (mem_filter.mp he).2 z hz)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*B/s)).trans_eq (by ring)

/-- La diagonal se anula antes de tomar valores absolutos. -/
theorem diagonalEquilibrada (i : ℕ) (h : ∀ᶠ z in 𝓝 (0:ℂ), ∑ e ∈ U with i ∈ e, x e z = 1)
    (ha : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (k : ℕ) :
    ∑ e ∈ U with i ∈ e, jet (x e) (k+1) = 0 := by
  rw [← jetFinito _ x (fun e he => ha e (mem_filter.mp he).1)]
  exact (jetCongr (g:=fun _ => 1) h (k+1)).trans (jetConstante 1 k)

end
end ReinasCorrespondencia
