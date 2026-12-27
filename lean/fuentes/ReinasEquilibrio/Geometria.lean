import ReinasEquilibrio.GeometriaMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

def corte (n : ℕ) := n / 32

def lejos (n : ℕ) (k : Fin (2*n)) := k.val + corte n ≤ n ∨ n + corte n ≤ k.val
instance (n : ℕ) (k : Fin (2*n)) : Decidable (lejos n k) := by unfold lejos; infer_instance

def sitio (F : Fin n → Fin n → Fin (2*n)) (k : Fin (2*n)) :=
  (univ : Finset (Fin n × Fin n)).filter fun u => F u.1 u.2 = k

theorem cardSitio (F : Fin n → Fin n → Fin (2*n)) (hF : F = idD ∨ F = idA)
    (k : Fin (2*n)) :
    (sitio F k).card ≤ n - (if lejos n k then corte n else 0) := by
  let r := if n + corte n ≤ k.val then corte n else 0
  let b := if lejos n k then corte n else 0
  have ran (x : Fin n × Fin n) (hx : x ∈ sitio F k) :
      r ≤ x.1.val ∧ x.1.val - r < n - b := by
    have h := congrArg Fin.val (mem_filter.mp hx).2
    dsimp [r,b,lejos,corte] at *
    rcases hF with rfl|rfl <;> simp only [idD,idA] at h <;> split_ifs <;> omega
  let f := fun x : Fin n × Fin n => x.1.val - r
  rw [← card_range (n-b)]
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem_range.mpr (ran x hx).2
  · intro x hx y hy e
    have a := congrArg Fin.val (mem_filter.mp hx).2
    have c := congrArg Fin.val (mem_filter.mp hy).2
    have g := (ran x hx).1
    have t := (ran y hy).1
    unfold f at e
    rcases hF with rfl|rfl <;> simp only [idD,idA] at a c <;>
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem costeFibras (F : Fin n → Fin n → Fin (2*n)) (v : Fin (2*n) → ℝ) :
    (∑ i, ∑ j, v (F i j)) = ∑ k, ((sitio F k).card:ℝ)*v k := by
  have aux (k) : ((sitio F k).card:ℝ)*v k =
      ∑ u : Fin n × Fin n, if F u.1 u.2 = k then v k else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [← Fintype.sum_prod_type' (fun (i j : Fin n) => v (F i j))]
  simp_rw [aux]
  rw [sum_comm (s:=univ (α:=Fin (2*n)))]
  simp

theorem centroCorto (v : Fin (2*n) → ℝ) (hv : ∀ k, v k ≤ 9000) :
    ∑ k ∈ univ.filter (fun k => ¬ lejos n k), v k ≤ 2*(corte n:ℝ)*9000 := by
  let s := univ.filter (fun k => ¬ lejos n k)
  have hcard : s.card ≤ 2*corte n := by
    rw [← card_range (2*corte n)]
    apply card_le_card_of_injOn (fun k => k.val + corte n - n)
    · intro x hx
      have h := (mem_filter.mp hx).2
      exact mem_range.mpr (by unfold lejos at h; omega)
    · intro x hx y hy he
      have t := (mem_filter.mp hx).2
      have u := (mem_filter.mp hy).2
      unfold lejos at t u
      change x.val + corte n - n = y.val + corte n - n at he
      exact Fin.ext (by omega)
  have hc : (s.card:ℝ) ≤ 2*(corte n:ℝ) := by exact_mod_cast hcard
  refine (sum_le_sum (s:=s) (fun i _ => hv i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by norm_num)

theorem hueco : LeyHueco := by
  intro n hn F hF v hv hm h
  rw [costeFibras] at h
  have far : (corte n:ℝ)*(∑ k ∈ univ.filter (lejos n), v k) ≤ 4*(n:ℝ)^2 := by
    have h' : (corte n:ℝ)*(∑ k ∈ univ.filter (lejos n), v k) +
          (∑ k, ((sitio F k).card:ℝ)*v k) ≤ (n:ℝ)*∑ k, v k := by
      rw [sum_filter,mul_sum,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hc := cardSitio F hF i
      by_cases hi : lejos n i
      · rw [if_pos hi] at hc ⊢
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (hv i)
        have t : corte n ≤ n := Nat.div_le_self n 32
        exact_mod_cast (show corte n + (sitio F i).card ≤ n by omega)
      · rw [if_neg hi] at hc ⊢
        rw [mul_zero,zero_add]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.trans (Nat.sub_le n 0)) (hv i)
    linarith only [h,h']
  have lt : (n:ℝ) ≤ 64*(corte n:ℝ) := by
    exact_mod_cast (show n ≤ 64*corte n by unfold corte; omega)
  have ut : 32*(corte n:ℝ) ≤ n := by
    exact_mod_cast (show 32*corte n ≤ n by unfold corte; omega)
  have hx : 0 < (corte n:ℝ) := by
    exact_mod_cast (show 0 < corte n by unfold corte; omega)
  have u : ∑ k ∈ univ.filter (lejos n), v k ≤ 256*(n:ℝ) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [far,mul_le_mul_of_nonneg_right lt (Nat.cast_nonneg (α:=ℝ) n)]
  have hh := sum_filter_add_sum_filter_not (univ : Finset (Fin (2*n))) (lejos n) v
  linarith only [hh,u,centroCorto v hm,ut,Nat.cast_nonneg (α:=ℝ) n]

end
end ReinasEquilibrio
