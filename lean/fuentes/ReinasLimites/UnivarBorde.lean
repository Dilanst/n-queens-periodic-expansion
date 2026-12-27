import ReinasLimites.UnivarCelda
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/-- El extremo cero queda una sola vez, incluso si no hay celdas enteras. -/
theorem reuneU (g : ℕ → ℝ) (q : ℕ) :
    (∑ h ∈ range (q+1), (if h = 0 then (1:ℝ) else 2) * g h) =
      (∑ h ∈ range q, (g h + g (h+1))) + g q := by
  induction q with
  | zero => simp
  | succ k h =>
    rw [sum_range_succ _ (k+1),h,sum_range_succ _ k,if_neg (Nat.succ_ne_zero _)]
    ring

theorem recortaU {l n : ℕ} {f : ℝ → ℝ} (hl : l = 1 ∨ l = 2)
    (hn : 0 < n) (h1 : f 1 = 0) :
    partida l f n = (∑ h ∈ range (n/l+1), (if h = 0 then (1:ℝ) else 2) *
        f ((h:ℝ)*((l:ℝ)/n))) / (n:ℝ) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  let g (h : ℕ) := if l*h < n then
    (if h = 0 then (1:ℝ) else 2)*f (((l*h:ℕ):ℝ)/n) else 0
  have hg : g n = 0 := if_neg (by rcases hl with rfl|rfl <;> omega)
  have hq : n/l ≤ n := Nat.div_le_self _ _
  have htr : ∑ h ∈ range (n/l+1), g h = ∑ h ∈ range (n+1), g h := by
    refine Finset.sum_subset (range_mono (Nat.succ_le_succ hq)) ?_
    intro h _ hh
    rw [mem_range] at hh
    exact if_neg (by rcases hl with rfl|rfl <;> omega)
  rw [sum_range_succ _ n,hg,add_zero] at htr
  change (∑ h : Fin n, g h.val)/(n:ℝ) = _
  rw [Fin.sum_univ_eq_sum_range g,← htr]
  congr 1
  refine sum_congr rfl ?_
  intro h hh
  rw [mem_range] at hh
  have hv : l*h ≤ n := by rcases hl with rfl|rfl <;> omega
  rw [show (h:ℝ)*((l:ℝ)/n) = ((l*h:ℕ):ℝ)/n by push_cast; ring]
  unfold g
  rcases hv.eq_or_lt with eq|lt
  · rw [eq,if_neg (lt_irrefl n),div_self np.ne',h1,mul_zero]
  rw [if_pos lt]

theorem formaPartidaU {l n : ℕ} {f : ℝ → ℝ} (hl : l = 1 ∨ l = 2)
    (hn : 0 < n) (h1 : f 1 = 0) :
    partida l f n = 2/(l:ℝ) * cuadU true ((l:ℝ)/n) (n/l) f +
      f (((n/l:ℕ):ℝ)*((l:ℝ)/n)) / (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hlp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  rw [recortaU hl hn h1,reuneU (fun h => f ((h:ℝ)*((l:ℝ)/n))),add_div]
  congr 1
  rw [sum_div,cuadU,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  simp only [tomaU,if_true,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left]
  field_simp
  ring

theorem formaCentroU (n : ℕ) (f : ℝ → ℝ) :
    centroS f n = cuadU false (1/(n:ℝ)) n f := by
  rw [desdoblaS,cuadU,sum_div]
  refine sum_congr rfl ?_
  intro j _
  simp only [tomaU,Bool.false_eq_true,if_false,centroNatS]
  rw [show ((j:ℝ)*(1/(n:ℝ)) + ((j:ℝ)+1)*(1/n))/2 = 0+(1/2)/n+(j:ℝ)/n by ring]
  ring

end
end ReinasLimites
