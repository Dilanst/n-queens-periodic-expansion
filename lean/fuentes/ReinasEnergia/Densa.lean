import ReinasEnergia.Recupera
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter Topology
set_option maxHeartbeats 900000

def RedPrueba (l r : ℝ) (d : ℕ → ℕ) (g : ∀ n : ℕ, Fin (d n) → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x ∈ Icc l r, ∃ i : Fin (d n), g n i ∈ Icc l r ∧ |g n i - x| ≤ 2/(n:ℝ)

theorem celdaUnidad {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin n, (i.val:ℝ)/n ≤ x ∧ x ≤ (i.val:ℝ)/n + 1/n := by
  have h₀ : origenHoja 0 = 0 := rfl
  have h₁ : anchoHoja 0 = 1 := rfl
  obtain ⟨k,hk⟩ := (particionHojas n hn 0).2.2.2.2 x (by simpa only [h₀,h₁,zero_add] using hx)
  refine ⟨k,?_⟩
  simpa only [bordeCelda,h₀,h₁,zero_add, Nat.cast_add,Nat.cast_one, add_mul, one_mul, mul_one_div,
    Set.mem_Icc,add_div] using hk

theorem redRC : RedPrueba 0 1 (fun n => n) (fun _ i => medio i) := by
  intro n hn x hx
  obtain ⟨i,hi,hi'⟩ := celdaUnidad hn hx
  refine ⟨i,marCentro i,?_⟩
  have h : 0 < 1/(n:ℝ) := by positivity
  change |medio i - x| ≤ _
  rw [medio,add_div, show (1/2:ℝ)/n=1/2*(1/n) by ring,show (2:ℝ)/n=2*(1/n) by ring,abs_le]
  constructor <;> linarith

theorem redOblicua (b : ℝ) :
    RedPrueba b (b+2) (fun n => 2*n) (fun n k => (k.val:ℝ)/n+b) := by
  intro n hn x hx
  obtain ⟨i,hi,hi'⟩ := celdaUnidad hn (x:=(x-b)/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let k : Fin (2*n) := ⟨2*i.val,by omega⟩
  have he : (k.val:ℝ)/n = 2*((i.val:ℝ)/n) := by simp only [k,Nat.cast_mul,Nat.cast_ofNat];ring
  have h : 0 ≤ (i.val:ℝ)/n := by positivity
  have h' : 0 < 1/(n:ℝ) := by positivity
  refine ⟨k,?_,?_⟩
  · dsimp only
    rw [he]
    constructor <;> linarith [hx.2]
  · dsimp only
    rw [he,show (2:ℝ)/n=2*(1/n) by ring,abs_le]; constructor <;> linarith

theorem determinaRed {l r : ℝ} {d : ℕ → ℕ} {g : ∀ n, Fin (d n) → ℝ}
    (h : RedPrueba l r d g) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r))
    {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop)
    (hz : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, ∀ i, |f (g n i)| ≤ ε) :
    ∀ x ∈ Icc l r, f x = 0 := by
  intro x hx
  by_contra h0
  have h1 : 0 < |f x| := abs_pos.mpr h0
  obtain ⟨a,ha,he⟩ := (Metric.continuousWithinAt_iff.mp (hf x hx)) (|f x|/3) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (2/a)
  obtain ⟨n,⟨hn,hM⟩,hb⟩ := ((((eventually_ge_atTop 1).and
    (eventually_ge_atTop N)).filter_mono hL).and (hz (|f x|/3) (by positivity))).exists
  have hn' : 0 < n := hn
  obtain ⟨i,hi,ht⟩ := h n hn' x hx
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hm : 2/(n:ℝ) < a := by
    rw [div_lt_iff₀ hn0, mul_comm]
    exact (div_lt_iff₀ ha).mp (hN.trans_le (by exact_mod_cast hM))
  have hdist := he hi (by rw [Real.dist_eq];exact ht.trans_lt hm)
  rw [Real.dist_eq] at hdist
  have he' := abs_sub_le (f x) (f (g n i)) 0
  rw [sub_zero,sub_zero,abs_sub_comm (f x)] at he'
  linarith only [he',h1,hb i,hdist]

theorem contDeControl {l r B : ℝ} {f : ℝ → ℝ} (hf : Cero l r B f) :
    ContinuousOn f (Icc l r) := by
  have hl : LipschitzOnWith ⟨B,hf.1⟩ f (Icc l r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    exact hf.2.2 _ hy _ hx
  exact hl.continuousOn

end
end ReinasEnergia
