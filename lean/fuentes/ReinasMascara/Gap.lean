import ReinasMascara.GapMeta
import ReinasMascara.Hija
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}

theorem gapVacantes : LeyGapVacantes := by
  intro r s a q O c hq hv v
  let f (j : Fin r) (i : Fin s) : ℝ :=
    if a i = {j} then q i * (lectura a v i)^2 else 0
  have hpos (i : Fin s) : 0 ≤ q i * (lectura a v i)^2 :=
    mul_nonneg (hq i) (sq_nonneg _)
  have hsum : (∑ j, (parte O v j)^2) = ∑ j ∈ O, (v j)^2 := by
    rw [←sum_subset (subset_univ O)
      (show ∀ j ∈ univ, j ∉ O → (parte O v j)^2 = 0 from fun j _ hj => by simp [parte,hj])]
    exact sum_congr rfl fun j hj => by simp [parte,hj]
  rw [hsum,mul_sum]
  calc
    _ ≤ ∑ j ∈ O, ∑ i, f j i := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨i,hi,hc⟩ := hv j hj
      have hm := single_le_sum (f:=f j)
        (fun i _ => show 0 ≤ f j i from ite_nonneg (hpos i) le_rfl) (mem_univ i)
      apply le_trans _ hm
      simp only [f,if_pos hi,lectura,hi,sum_singleton]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      by_cases h : ∃ j ∈ O, a i = {j}
      · obtain ⟨j,hj,hij⟩ := h
        rw [sum_eq_single j]
        · exact (if_pos hij : f j i = q i * (lectura a v i)^2).le
        · intro k _ hk
          have hne : a i ≠ {k} := by
            intro he
            exact hk (by simpa using he.symm.trans hij)
          exact if_neg hne
        · exact fun hbad => (hbad hj).elim
      · rw [sum_eq_zero (fun j hj => show f j i = 0 from if_neg (fun he => h ⟨j,hj,he⟩))]
        exact hpos i

theorem energiaSuperior (hq : ∀ i, 0 ≤ q i) (ht : ∀ i, (a i).card ≤ 4)
    (hp : equilibrioEn a univ q univ) (v : Fin r → ℝ) :
    energia a univ q v ≤ 4 * (∑ j, (v j)^2) := by
  have h1 (j : Fin r) : margen a univ q j = 1 := hp j (mem_univ _)
  calc
    _ ≤ 4 * (∑ i, q i * ∑ j ∈ a i, (v j)^2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (lecturaCuadratica v i (ht i)) (hq i)
    _ = _ := by rw [margenPorCuadrados]; simp only [h1,one_mul]

theorem energiaSeparada (hq : ∀ i, 0 ≤ q i) (O : Finset (Fin r)) (v : Fin r → ℝ) :
    energia a univ q (parte Oᶜ v) ≤ 2 * energia a univ q v + 2 * energia a univ q (parte O v) := by
  unfold energia
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hm : lectura a (parte Oᶜ v) i = lectura a v i - lectura a (parte O v) i := by
    unfold lectura
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ O <;> simp [parte,hj]
  rw [hm,mul_left_comm (2:ℝ) (q i),mul_left_comm (2:ℝ) (q i),←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hq i)
  linarith only [sq_nonneg (lectura a v i + lectura a (parte O v) i)]

theorem gapCompleto : LeyGapCompleto := by
  intro r s a q g O c γ hc hγ hq ht hp ho ha v hv
  have hsum : (∑ j, (v j)^2) =
      (∑ j, (parte Oᶜ v j)^2) + ∑ j, (parte O v j)^2 := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ O <;> simp [parte,hj]
  have hA := ha v hv
  have hO := ho v
  have h1 := energiaSeparada (a:=a) hq O v
  have h2 := energiaSuperior hq ht hp (parte O v)
  have hh : γ * (∑ j, (parte Oᶜ v j)^2) ≤
      2 * energia a univ q v + 8 * (∑ j, (parte O v j)^2) := by linarith only [hA,h1,h2]
  rw [pleno,hsum,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*c+8+γ)]
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,
    mul_le_mul_of_nonneg_left hO hγ.le,hO]

end
end ReinasMascara
