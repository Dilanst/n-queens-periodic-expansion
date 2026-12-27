import ReinasEquilibrio.SimetricoMeta

namespace ReinasEquilibrio
open ReinasEnergia Finset Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ}

/-- La trasposición invierte los índices de diferencia. La etiqueta
cero, ausente de los cruces, tiene que seguir en la suma de vacantes. -/
def minReflejo (k : Fin (2*n)) : Fin (2*n) :=
  ⟨if k.val = 0 then 0 else 2*n-k.val,by split <;> omega⟩

theorem minIdReflejo (k : Fin (2*n)) : minReflejo (minReflejo k) = k := by
  apply Fin.ext
  simp only [minReflejo]
  split_ifs <;> omega

def minPermuta (n : ℕ) : Equiv.Perm (Fin (2*n)) :=
  ⟨minReflejo,minReflejo,minIdReflejo,minIdReflejo⟩

theorem minPermutaSuma (f : Fin (2*n) → ℝ) :
    (∑ k, f (minReflejo k)) = ∑ k, f k :=
  Equiv.sum_comp (minPermuta n) f

theorem minD (i j : Fin n) : minReflejo (idD i j) = idD j i := by
  apply Fin.ext
  simp only [minReflejo,idD]
  split <;> omega

theorem minA (i j : Fin n) : idA i j = idA j i := by
  apply Fin.ext
  simp only [idA]
  omega

def minSim (x : Tabla n) : Tabla n where
  r i := (x.r i + x.c i)/2
  c i := (x.r i + x.c i)/2
  d k := (x.d k + x.d (minReflejo k))/2
  a := x.a

theorem minSimCaja {x : Tabla n} (hx : Caja x) : Caja (minSim x) := by
  have h (i : Fin n) : (x.r i + x.c i)/2 ∈ Icc (-4000:ℝ) 4000 := by
    obtain ⟨hr,hs⟩ := hx.1 i
    obtain ⟨hc,ht⟩ := hx.2.1 i
    constructor <;> linarith
  refine ⟨h,h,?_,hx.2.2.2⟩
  intro k
  obtain ⟨hu,hv⟩ := hx.2.2.1 k
  obtain ⟨hw,hz⟩ := hx.2.2.1 (minReflejo k)
  simp only [minSim]
  constructor <;> linarith

theorem minMitad (u v : ℝ) : Real.exp ((u+v)/2) ≤ (Real.exp u + Real.exp v)/2 := by
  let a := (u+v)/2
  have h (z : ℝ) : (z-a+1)*Real.exp a ≤ Real.exp z := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z-a)) (Real.exp_pos a).le
    rwa [← Real.exp_add,sub_add_cancel] at hh
  have hp := add_le_add (h u) (h v)
  unfold a at hp
  linarith only [hp]

theorem minSimZ (x : Tabla n) (i j : Fin n) :
    z (minSim x) i j = (z x i j + z x j i)/2 := by
  simp only [minSim,z,minD]
  rw [minA i j]
  ring

theorem minCeldas (x : Tabla n) :
    (∑ i, ∑ j, p (minSim x) i j) ≤ ∑ i, ∑ j, p x i j := by
  have h : (∑ i, ∑ j, p x j i) = ∑ i, ∑ j, p x i j := sum_comm
  calc
    _ ≤ ∑ i, ∑ j, (p x i j + p x j i)/2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [p,minSimZ]
      exact minMitad _ _
    _ = _ := by
      simp only [← Finset.sum_div, sum_add_distrib]
      rw [h]
      ring

theorem minVacantes (x : Tabla n) :
    (∑ k, Real.exp ((minSim x).d k)) ≤ ∑ k, Real.exp (x.d k) := by
  have h : (∑ k, Real.exp (x.d (minReflejo k))) = ∑ k, Real.exp (x.d k) :=
    minPermutaSuma (fun k => Real.exp (x.d k))
  calc
    _ ≤ ∑ k, (Real.exp (x.d k) + Real.exp (x.d (minReflejo k)))/2 :=
      sum_le_sum fun _ _ => minMitad _ _
    _ = _ := by
      rw [← Finset.sum_div, sum_add_distrib,h]
      ring

theorem minSimCosto (x : Tabla n) : costo (minSim x) ≤ costo x := by
  unfold costo
  refine sub_le_sub (add_le_add (minCeldas x) (mul_le_mul_of_nonneg_left
    (add_le_add (minVacantes x) le_rfl) (Nat.cast_nonneg _))) (le_of_eq ?_)
  simp only [minSim, ← Finset.sum_div, sum_add_distrib, minPermutaSuma x.d]
  ring

theorem minimoSimetrico : LeySimetrico := by
  intro n hn
  obtain ⟨x,hc,hb,hm⟩ := minExiste n
  have h := minSimCosto x
  exact ⟨minSim x, minDeGlobal hn (minSimCaja hc) (h.trans hb)
    (fun y hy => h.trans (hm y hy)), rfl⟩

end
end ReinasEquilibrio
