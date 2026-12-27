import ReinasEquilibrio.Base

namespace ReinasEquilibrio
open ReinasEnergia Finset Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ}

/-- Cuatro espacios de etiquetas. La caja no fija todavía el calibre. -/
abbrev MinTupla (n : ℕ) :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin (2*n) → ℝ) × (Fin (2*n) → ℝ)

def minTabla (x : MinTupla n) : Tabla n := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
def minLo (n : ℕ) : MinTupla n :=
  ⟨fun _ => -4000,fun _ => -4000,fun _ => -9000,fun _ => -9000⟩
def minHi (n : ℕ) : MinTupla n :=
  ⟨fun _ => 4000,fun _ => 4000,fun _ => 0,fun _ => 0⟩

theorem minCaja (x : MinTupla n) :
    x ∈ Icc (minLo n) (minHi n) ↔ Caja (minTabla x) := by
  constructor
  · rintro ⟨⟨lr,lc,ld,la⟩,ur,uc,ud,ua⟩
    exact ⟨fun i => ⟨lr i,ur i⟩,fun j => ⟨lc j,uc j⟩,fun k => ⟨ld k,ud k⟩,fun k => ⟨la k,ua k⟩⟩
  · rintro ⟨hr,hc,hd,ha⟩
    exact ⟨⟨fun i => (hr i).1,fun j => (hc j).1,fun k => (hd k).1,fun k => (ha k).1⟩,
      fun i => (hr i).2,fun j => (hc j).2,fun k => (hd k).2,fun k => (ha k).2⟩

theorem minCajaCero (n : ℕ) : (0 : MinTupla n) ∈ Icc (minLo n) (minHi n) := by
  rw [minCaja]
  change Caja (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : Tabla n)
  norm_num [Caja]

theorem minValorCero (n : ℕ) : costo (minTabla (0 : MinTupla n)) = 5*(n:ℝ)^2 := by
  change costo (⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : Tabla n) = _
  simp [costo,p,z]
  ring

theorem minContinuo (n : ℕ) : Continuous (fun x : MinTupla n => costo (minTabla x)) := by
  simp only [costo,p,z,minTabla]
  fun_prop

set_option maxHeartbeats 260000 in
theorem minExisteTupla (n : ℕ) :
    ∃ u : MinTupla n, u ∈ Icc (minLo n) (minHi n) ∧
      IsMinOn (fun x => costo (minTabla x)) (Icc (minLo n) (minHi n)) u :=
  isCompact_Icc.exists_isMinOn (show (Icc (minLo n) (minHi n)).Nonempty from ⟨0,minCajaCero n⟩)
    (minContinuo n).continuousOn

set_option maxHeartbeats 260000 in
theorem minExiste (n : ℕ) :
    ∃ x : Tabla n, Caja x ∧ costo x ≤ 5*(n:ℝ)^2 ∧ ∀ y : Tabla n, Caja y → costo x ≤ costo y := by
  obtain ⟨u,hc,hm⟩ := minExisteTupla n
  have hle (v : MinTupla n) (hv : v ∈ Icc (minLo n) (minHi n)) :
      costo (minTabla u) ≤ costo (minTabla v) := hm hv
  refine ⟨minTabla u, (minCaja u).mp hc,?_,?_⟩
  · have hh := hle 0 (minCajaCero n)
    rw [minValorCero n] at hh
    exact hh
  · rintro ⟨r,c,d,a⟩ hy
    apply hle (r,c,d,a)
    exact (minCaja _).mpr hy

/-- La tangente inferior a la exponencial, aplicada en el punto reflejado. -/
theorem minTangente (t : ℝ) : Real.exp t * (1-t) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  rwa [sub_eq_neg_add]

theorem minKkt {l u v s b : ℝ} (hv : v ∈ Icc l u) (hs : 0 ≤ s) (hb : 0 < b)
    (h : ∀ t : ℝ, v+t ∈ Icc l u → 0 ≤ s*(Real.exp t - 1) - b*t) :
    Kkt l u v s b := by
  constructor
  · intro hl
    by_contra! hh
    obtain ⟨a,ha,h₁⟩ := exists_between (lt_min (sub_pos.mpr hl) (div_pos (sub_pos.mpr hh) hb))
    obtain ⟨hl',ha'⟩ := lt_min_iff.mp h₁
    have h₀ := h (-a) ⟨by linarith,by linarith [hv.2]⟩
    have ht := mul_le_mul_of_nonneg_left (minTangente (-a)) hs
    have hp := mul_nonneg h₀ (show 0 ≤ 1- -a by linarith)
    have hm := mul_lt_mul_of_pos_right ((lt_div_iff₀ hb).mp ha') ha
    linarith only [hp,ht,hm]
  · intro hu
    by_contra! hh
    obtain ⟨a,ha,h₁⟩ := exists_between (lt_min (sub_pos.mpr hu) (div_pos (sub_pos.mpr hh) hb))
    obtain ⟨hu',ha'⟩ := lt_min_iff.mp h₁
    have h₀ := h a ⟨by linarith [hv.1],by linarith⟩
    have ht := mul_le_mul_of_nonneg_left (minTangente a) hs
    have hh' := (lt_div_iff₀ hb).mp ha'
    have hp := mul_nonneg h₀ (show 0 ≤ 1-a by nlinarith)
    have hm := mul_lt_mul_of_pos_right hh' ha
    linarith only [hp,ht,hm]

end
end ReinasEquilibrio
