import ReinasEquilibrio.FinalMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Filter Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n m : ℕ}

open ReinasOperador

theorem pruebaOblicua (x : Tabla n) (F : Fin n → Fin n → Fin (2*n)) (v : Fin (2*n) → ℝ) :
    (∑ i, ∑ j, p x i j * v (F i j)) = ∑ k, fibra x F k * v k := by
  simpa only [oblicua,mediaCelda,mediaLinea,one_mul,fibra] using
    (oblicuaCeldas 1 (p x) F v).symm

/-- Se ensayan las cuatro ecuaciones de x con un mismo campo t. -/
theorem pruebaLineal {x : Tabla n} (hx : Exacta x) (t : Tabla n) :
    (∑ i, ∑ j, p x i j * z t i j) +
    (n:ℝ)*(∑ k, Real.exp (x.d k) * t.d k) +
    (n:ℝ)*(∑ k, Real.exp (x.a k) * t.a k) =
      (∑ i, (n:ℝ)*t.r i) + (∑ j, (n:ℝ)*t.c j) +
      (∑ k, (n:ℝ)*t.d k) + ∑ k, (n:ℝ)*t.a k := by
  have hr : (∑ i, ∑ j, p x i j * t.r i) = ∑ i, (n:ℝ)*t.r i := by
    simp only [← sum_mul,hx.r]
  have hc : (∑ i, ∑ j, p x i j * t.c j) = ∑ j, (n:ℝ)*t.c j := by
    rw [sum_comm]
    simp only [← sum_mul,hx.c]
  have hd : (∑ k, fibra x idD k * t.d k) + (n:ℝ)*(∑ k, Real.exp (x.d k) * t.d k)
        = ∑ k, (n:ℝ)*t.d k := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by rw [← mul_assoc,← add_mul,hx.d])
  have ha : (∑ k, fibra x idA k * t.a k) + (n:ℝ)*(∑ k, Real.exp (x.a k) * t.a k)
        = ∑ k, (n:ℝ)*t.a k := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by rw [← mul_assoc,← add_mul,hx.a])
  simp only [z,mul_add,sum_add_distrib]
  rw [hr,hc,pruebaOblicua,pruebaOblicua]
  linarith only [hd,ha]

def disipaLog (u v : ℝ) := (Real.exp u - Real.exp v) * (u - v)

theorem disipaPos {u v : ℝ} (h : u ≠ v) : 0 < disipaLog u v := by
  rcases lt_trichotomy u v with huv|heq|hvu
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr huv)) (sub_neg.mpr huv)
  · exact (h heq).elim
  · exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hvu)) (sub_pos.mpr hvu)

theorem disipaNN (u v : ℝ) : 0 ≤ disipaLog u v := by
  by_cases h : u = v
  · simp [disipaLog,h]
  · exact (disipaPos h).le

theorem disipaIdentidad {x y : Tabla n} (hx : Exacta x) (hy : Exacta y) :
    (∑ i, ∑ j, disipaLog (z x i j) (z y i j)) +
    (n:ℝ)*(∑ k, disipaLog (x.d k) (y.d k)) +
    (n:ℝ)*(∑ k, disipaLog (x.a k) (y.a k)) = 0 := by
  let t : Tabla n := ⟨fun i => x.r i - y.r i,fun i => x.c i - y.c i,
                       fun k => x.d k - y.d k,fun k => x.a k - y.a k⟩
  have hz (i j : Fin n) : z x i j - z y i j = z t i j := by unfold z; dsimp [t]; ring
  have hd (k : Fin (2*n)) : x.d k - y.d k = t.d k := rfl
  have ha (k : Fin (2*n)) : x.a k - y.a k = t.a k := rfl
  have eq := (pruebaLineal hx t).trans (pruebaLineal hy t).symm
  simp only [disipaLog,hz,hd,ha,sub_mul,sum_sub_distrib]
  unfold p at eq
  linarith only [eq]

theorem unica : LeyUnica := by
  intro n hn x y hx hy ax ay
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := disipaIdentidad hx hy
  have hr (i : Fin n) : 0 ≤ ∑ j, disipaLog (z x i j) (z y i j) :=
    sum_nonneg (fun j _ => disipaNN _ _)
  have hZ := sum_nonneg (s:=univ) (fun i _ => hr i)
  have hD := mul_nonneg hn'.le (sum_nonneg (s:=univ) (fun k _ => disipaNN (x.d k) (y.d k)))
  have hA := mul_nonneg hn'.le (sum_nonneg (s:=univ) (fun k _ => disipaNN (x.a k) (y.a k)))
  have hd : x.d = y.d := by
    funext k
    by_contra ne
    have he := (disipaPos ne).trans_le
      (single_le_sum (f:=fun l => disipaLog (x.d l) (y.d l)) (fun l _ => disipaNN _ _) (mem_univ k))
    linarith only [mul_pos hn' he,h,hZ,hA]
  have ha : x.a = y.a := by
    funext k
    by_contra ne
    have he := (disipaPos ne).trans_le
      (single_le_sum (f:=fun l => disipaLog (x.a l) (y.a l)) (fun l _ => disipaNN _ _) (mem_univ k))
    linarith only [mul_pos hn' he,h,hZ,hD]
  have hz (i j : Fin n) : z x i j = z y i j := by
    by_contra ne
    have he := (disipaPos ne).trans_le
      (single_le_sum (f:=fun l => disipaLog (z x i l) (z y i l)) (fun l _ => disipaNN _ _) (mem_univ j))
    have h' := he.trans_le (single_le_sum (fun i _ => hr i) (mem_univ i))
    linarith only [h',h,hD,hA]
  have hc : x.c = y.c := by
    funext i
    have hi := hz i i
    rw [z,z,hd,ha,ax,ay] at hi
    linarith only [hi]
  have hs := ax.trans (hc.trans ay.symm)
  cases x
  cases y
  simp only at hd ha hc hs
  simp [hd,ha,hc,hs]

end
end ReinasEquilibrio

