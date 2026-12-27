import ReinasRefina

namespace ReinasFirmada.Plano
open Finset Filter Topology MeasureTheory ReinasEnergia ReinasComponentes ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

variable {n : ℕ}

def cuadrado : Set (ℝ × ℝ) := Set.Icc 0 1
def coordenada (p : PuntoV n) : ℝ × ℝ := (medio p.1, medio p.2)
def lado (i : Fin n) := Set.Ioc ((i.val:ℝ)/n) (((i.val:ℝ)+1)/n)
def celda (p : PuntoV n) : Set (ℝ × ℝ) := (lado p.1) ×ˢ (lado p.2)
def escalon (g : PuntoV n → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ p : PuntoV n, (celda p).indicator (fun _ => g p) x

theorem pertenece (p : PuntoV n) : coordenada p ∈ cuadrado :=
  ⟨⟨(marCentro p.1).1,(marCentro p.2).1⟩,⟨(marCentro p.1).2,(marCentro p.2).2⟩⟩

theorem contiene (p : PuntoV n) : celda p ⊆ cuadrado := by
  intro x hx
  have ha := marCelda p.1
  have hb := marCelda p.2
  exact ⟨⟨ha.1.trans hx.1.1.le,hb.1.trans hx.2.1.le⟩,
    ⟨hx.1.2.trans ha.2,hx.2.2.trans hb.2⟩⟩

theorem ladoUnico {i j : Fin n} {t : ℝ} (hi : t ∈ lado i) (hj : t ∈ lado j) : i = j := by
  have no {k l : Fin n} (hk : t ∈ lado k) (hl : t ∈ lado l) : ¬ k.val < l.val := by
    intro e
    have h : ((k.val:ℝ)+1)/n ≤ (l.val:ℝ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast e) (Nat.cast_nonneg _)
    exact (not_lt_of_ge (hk.2.trans h)) hl.1
  exact Fin.ext (le_antisymm (le_of_not_gt (no hj hi)) (le_of_not_gt (no hi hj)))

theorem celdaUnica {p q : PuntoV n} {x : ℝ × ℝ}
    (hp : x ∈ celda p) (hq : x ∈ celda q) : p = q :=
  Prod.ext (ladoUnico hp.1 hq.1) (ladoUnico hp.2 hq.2)

theorem radioLado {i : Fin n} {t : ℝ} (h : t ∈ lado i) :
    |medio i - t| ≤ 1/(n:ℝ) := by
  have h₁ : (i.val:ℝ)/n ≤ medio i :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h₂ : medio i ≤ ((i.val:ℝ)+1)/n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have e : ((i.val:ℝ)+1)/n - (i.val:ℝ)/n = 1/(n:ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h.1,h.2,e]

theorem radioCelda {p : PuntoV n} {x : ℝ × ℝ} (hp : x ∈ celda p) :
    ‖coordenada p - x‖ ≤ 1/(n:ℝ) := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨radioLado hp.1,radioLado hp.2⟩

/-- Los lados son semiabiertos. En la frontera sin muestra se conserva
el valor cero, con lo que la afirmación vale en todo el plano. -/
theorem unica (g : PuntoV n → ℝ) (x : ℝ × ℝ) :
    escalon g x = 0 ∨ ∃ p : PuntoV n, escalon g x = g p ∧ ‖coordenada p - x‖ ≤ 1/(n:ℝ) := by
  by_cases h : ∃ p : PuntoV n, x ∈ celda p
  · obtain ⟨p,hp⟩ := h
    refine Or.inr ⟨p,?_,radioCelda hp⟩
    rw [escalon,sum_eq_single_of_mem p (mem_univ _),Set.indicator_of_mem hp]
    intro q _ hq
    exact Set.indicator_of_not_mem (fun h => hq (celdaUnica h hp)) _
  · exact Or.inl (sum_eq_zero fun p _ => Set.indicator_of_not_mem (fun hp => h ⟨p,hp⟩) _)

theorem volumenLado (i : Fin n) : volume.real (lado i) = 1/(n:ℝ) := by
  have h : (i.val:ℝ)/n ≤ ((i.val:ℝ)+1)/n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [lado,Real.volume_real_Ioc_of_le h]
  ring

theorem volumenCelda (p : PuntoV n) : volume.real (celda p) = 1/(n:ℝ)^2 := by
  rw [celda,Measure.volume_eq_prod,measureReal_prod_prod,volumenLado,volumenLado]
  ring

theorem celdaMedible (p : PuntoV n) : MeasurableSet (celda p) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem integralCelda (g : PuntoV n → ℝ) (p : PuntoV n) :
    (∫ x in cuadrado, (celda p).indicator (fun _ => g p) x) = g p / (n:ℝ)^2 := by
  rw [setIntegral_indicator (celdaMedible p),Set.inter_eq_self_of_subset_right (contiene p),
    setIntegral_const,volumenCelda,smul_eq_mul]
  ring

theorem integra (g : PuntoV n → ℝ) :
    Integrable (escalon g) (volume.restrict cuadrado) ∧
    (∫ x in cuadrado, escalon g x) = promedioPlano g := by
  letI : IsFiniteMeasure (volume.restrict cuadrado) :=
    ⟨by rw [Measure.restrict_apply_univ,cuadrado]; exact isCompact_Icc.measure_lt_top⟩
  have hi (p : PuntoV n) (_ : p ∈ univ) :
      Integrable ((celda p).indicator (fun _ => g p)) (volume.restrict cuadrado) :=
    (integrable_const _).indicator (celdaMedible p)
  refine ⟨integrable_finset_sum univ hi,?_⟩
  unfold escalon
  rw [integral_finset_sum univ hi,promedioPlano,sum_div]
  exact sum_congr rfl fun p _ => integralCelda g p

end
end ReinasFirmada.Plano
