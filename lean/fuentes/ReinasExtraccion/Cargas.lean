import ReinasExtraccion.Listas
import Mathlib.Data.List.GetD
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000


variable {b : ℕ → ℕ → ℂ} {a k : ℕ} {e : Termino}

theorem formaLetra (he : e ∈ letra b k) : e.1.sum ≤ k ∧ e.1.length = 1 := by
  simp only [letra,bloque,List.mem_flatMap,List.mem_range,List.mem_singleton] at he
  obtain ⟨i,hi,rfl⟩ := he
  simp [Nat.le_of_lt_succ hi]

theorem formaLog (he : e ∈ palabrasLog b a) :
    e.1.sum ≤ a+1 ∧ 0 < e.1.length ∧ e.1.length ≤ a+1 := by
  induction a using Nat.strong_induction_on generalizing e with
  | h a ih =>
    rw [palabrasLog,List.mem_append] at he
    rcases he with h|h
    · have := formaLetra h
      omega
    simp only [bloque,List.mem_flatMap,List.mem_range] at h
    obtain ⟨i,hi,h⟩ := h
    rw [dif_pos hi] at h
    simp only [tensor,List.mem_flatMap,List.mem_map] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    have := ih i hi hu
    have := formaLetra hv
    simp only [junta,List.sum_append,List.length_append]
    omega

def pesoL (j : ℕ) (e : Termino) : ℝ := if e.1.length = j+1 then ‖e.2‖ else 0

theorem leePos (t : List Termino) (j : ℕ) : 0 ≤ lee (pesoL j) t := by
  induction t with
  | nil => simp [lee]
  | cons a t ih =>
    change 0 ≤ pesoL j a + lee (pesoL j) t
    exact add_nonneg (by unfold pesoL; split <;> positivity) ih

theorem pesoBase (k j : ℕ) (b : ℕ → ℕ → ℂ) :
    lee (pesoL j) (letra b k) =
      if j = 0 then ∑ h ∈ range (k+1), ‖b k h‖ else 0 := by
  rw [letra,leeBloque]
  by_cases hj : j = 0
  · simp [lee,pesoL,hj]
  · simp [lee,pesoL,hj,Ne.symm hj]

theorem cargaCero (z : ℂ) (b : ℕ → ℕ → ℂ) (i k : ℕ) :
    lee (pesoL 0) (tensor z (palabrasLog b i) (letra b k)) = 0 := by
  rw [separaTensor (pesoL 0) (pesoL 0) (pesoL 0) z (0:ℝ) _ _ ?_]
  · ring
  intro e he f hf
  have h := (formaLog he).2.1
  simp only [junta,pesoL,List.length_append,(formaLetra hf).2]
  rw [if_neg (by omega)]
  ring

theorem cargaSig (z : ℂ) (b : ℕ → ℕ → ℂ) (i k j : ℕ) :
    lee (pesoL (j+1)) (tensor z (palabrasLog b i) (letra b k)) =
    ‖z‖ * lee (pesoL j) (palabrasLog b i) * lee (pesoL 0) (letra b k) := by
  apply separaTensor
  intro e _ f hf
  simp only [junta,pesoL,List.length_append,(formaLetra hf).2,Nat.add_right_cancel_iff,
    norm_mul]
  split <;> simp_all only [if_true, if_false, not_false_eq_true, zero_mul, mul_zero]
  all_goals ring

theorem sumaPascal (a j : ℕ) :
    ∑ i ∈ range a, (i.choose j : ℝ) = (a.choose (j+1) : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ]
    push_cast
    ring

theorem razonMenor {i a : ℕ} (hi : i < a) : ‖razon a i‖ ≤ 1 := by
  rw [razon,norm_div,norm_neg,← Nat.cast_add_one,← Nat.cast_add_one,
    Complex.norm_natCast,Complex.norm_natCast]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hi.le)

def Presupuesto (b : ℕ → ℕ → ℂ) (N : ℕ) (B : ℝ) :=
  ∀ k, 0 < k → k ≤ N → ∑ h ∈ range (k+1), ‖b k h‖ ≤ B^k

theorem cargaPalabras {N : ℕ} {B : ℝ} (hp : Presupuesto b N B) (ha : a < N) (j : ℕ) :
    lee (pesoL j) (palabrasLog b a) ≤ (a.choose j : ℝ)*B^(a+1) := by
  induction a using Nat.strong_induction_on generalizing j with
  | h a ih =>
    rw [palabrasLog,leeConcat,leeBloque,pesoBase]
    cases j with
    | zero =>
      have h : ∀ i ∈ range a, lee (pesoL 0) (if _h : i < a then
          tensor (razon a i) (palabrasLog b i) (letra b (a-i)) else []) = 0 := by
        intro i hi
        rw [dif_pos (mem_range.mp hi),cargaCero]
      rw [sum_eq_zero h,add_zero,if_pos rfl,show a.choose 0 = 1 by simp,Nat.cast_one,one_mul]
      exact hp (a+1) (by omega) ha
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero j),zero_add,← sumaPascal,Finset.sum_mul]
      refine sum_le_sum fun i hi => ?_
      have h := mem_range.mp hi
      rw [dif_pos h,cargaSig]
      calc
        _ ≤ 1 * ((i.choose j:ℝ)*B^(i+1)) * B^(a-i) := by
          refine mul_le_mul (mul_le_mul (razonMenor h) (ih i h (by omega) j)
            (leePos _ _) zero_le_one) ?_ (leePos _ _) ?_
          · rw [pesoBase,if_pos rfl]
            exact hp (a-i) (by omega) (by omega)
          · exact mul_nonneg zero_le_one ((leePos _ _).trans (ih i h (by omega) j))
        _ = _ := by
          rw [one_mul,mul_assoc,← pow_add,show i+1+(a-i) = a+1 from by omega]

theorem longitudesDesdeLetras {N s : ℕ} {r D : ℝ}
    (hp : Presupuesto b N ((2*r)*(2*D*s))) (ha : a < N) :
    PorLongitud (cargaPal (palabrasLog b a)) a s r D := by
  constructor
  · intro i hi
    have hi' : i < (palabrasLog b a).length := mem_range.mp hi
    have hm : (palabrasLog b a).getD i ([],0) ∈ palabrasLog b a := by
      rw [List.getD_eq_getElem _ _ hi']
      exact List.getElem_mem hi'
    exact formaLog hm
  intro j _
  exact (leeRango (pesoL j) (palabrasLog b a)).trans_le (cargaPalabras hp ha j)


end
end ReinasExtraccion
