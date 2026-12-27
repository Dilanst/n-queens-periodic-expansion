import ReinasMarca.Reflexion
import ReinasMarca.Exponencial
import ReinasMarca.Fase

namespace ReinasMarca
open PowerSeries
noncomputable section
set_option maxHeartbeats 2700000

/-- La reflexión de los dos campos equivale a cambiar el signo del
parámetro formal. Es una igualdad de morfismos evaluados en la serie. -/
def Simultanea (f : Formal) : Prop :=
  PowerSeries.map reflejo f = PowerSeries.rescale (-1:PolVW) f

theorem accionSim {f : Formal} (h : Simultanea f) :
    PowerSeries.map reflejo f = PowerSeries.rescale (-1:PolVW) f := h

theorem leeSimultanea {f : Formal} (h : Simultanea f) (k : ℕ) :
    reflejo (coeff PolVW k f) = (-1:PolVW)^k * coeff PolVW k f := by
  rw [← coeff_map,← coeff_rescale]
  exact congrArg (coeff PolVW k) h

theorem daSimultanea {f : Formal} (h : ∀ k, reflejo (coeff PolVW k f) =
    (-1:PolVW)^k * coeff PolVW k f) : Simultanea f := by
  apply PowerSeries.ext
  intro k
  rw [coeff_map,coeff_rescale,h]

theorem simEscP (a : ℝ) : reflejo (escP a) = escP a := reflejo_real a

theorem simEsc (a : ℝ) : Simultanea (esc a) := by
  change Simultanea (C PolVW (escP a))
  apply daSimultanea
  intro k
  rw [coeff_C]
  by_cases h : k = 0
  · subst k
    rw [if_pos rfl,simEscP,pow_zero,one_mul]
  · simp [h]

theorem simEje (p : PolVW) (hp : reflejo p = -p) : Simultanea (eje p) := by
  apply daSimultanea
  intro k
  rw [eje,map_add,coeff_one,coeff_mul_C,coeff_X]
  by_cases h : k = 0
  · simp [h]
  by_cases e : k = 1
  · simp [e,hp]
    ring
  · simp [h,e]

theorem simInvEje (p : PolVW) (hp : reflejo p = -p) : Simultanea (invEje p) := by
  apply daSimultanea
  intro k
  rw [invEje,coeff_mk,map_pow,map_neg,hp,neg_eq_neg_one_mul (-p),mul_pow]

theorem simLado (p : PolVW) (hp : reflejo p = -p) : Simultanea (lado p) := by
  apply daSimultanea
  intro k
  rw [lado,coeff_mk]
  cases k with
  | zero => simp
  | succ n =>
    have h : (-1:PolVW)^(n+3) = (-1:PolVW)^(n+1) := by
      rw [show n+3 = (n+1)+2 by omega,pow_add]
      ring
    have ht : reflejo ((-p)^(n+3)) = (-1:PolVW)^(n+1) * (-p)^(n+3) := by
      rw [map_pow,map_neg,hp,neg_eq_neg_one_mul (-p),mul_pow,h]
    change reflejo (-(escP (((n+3:ℕ):ℝ)⁻¹) * (-p)^(n+3))) =
      (-1:PolVW)^(n+1) * (-(escP (((n+3:ℕ):ℝ)⁻¹) * (-p)^(n+3)))
    rw [map_neg,map_mul,simEscP,ht]
    ring

theorem simParcial {f : Formal} (hf : Simultanea f) (k : ℕ) :
    Simultanea (parcialExp f k) := by
  unfold Simultanea parcialExp
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul,map_mul,map_pow,map_pow,accionSim hf,accionSim (simEsc _)]

theorem simExpFis {f : Formal} (hf : Simultanea f) : Simultanea (expFis f) := by
  apply daSimultanea
  intro k
  rw [expFis,coeff_mk]
  exact leeSimultanea (simParcial hf k) k

theorem simAccionFisica (h : ℕ) :
    Simultanea (expFis accionVW * centroVW * inversoVW^(h+1)) := by
  have hv : reflejo varV = -varV := reflejo_v
  have hw : reflejo varW = -varW := reflejo_w
  have hmas : reflejo (varV+varW) = -(varV+varW) := by rw [map_add,hv,hw];ring
  have hmenos : reflejo (varV-varW) = -(varV-varW) := by rw [map_sub,hv,hw];ring
  have ha : Simultanea accionVW := by
    unfold Simultanea accionVW
    rw [map_add,map_add,accionSim (simLado _ hmas),accionSim (simLado _ hmenos)]
  have hc : Simultanea centroVW := simEje _ hv
  have hi : Simultanea inversoVW := by
    unfold Simultanea inversoVW
    rw [map_mul,map_mul,accionSim (simInvEje _ hmas),accionSim (simInvEje _ hmenos)]
  unfold Simultanea
  rw [map_mul,map_mul,map_pow,map_mul,map_mul,map_pow,accionSim (simExpFis ha),accionSim hc,accionSim hi]

theorem imparSerie {f : Formal} (hf : Simultanea f) (k : ℕ) :
    wick (coeff PolVW (2*k+1) f) = 0 := by
  apply wick_anula_impar
  rw [leeSimultanea hf,pow_succ,pow_mul,show (-1:PolVW)^2 = 1 by ring,one_pow]
  ring

theorem imparFisico (h k : ℕ) :
    wick (coeff PolVW (2*k+1) (expFis accionVW * centroVW * inversoVW^(h+1))) = 0 :=
  imparSerie (simAccionFisica h) k

end
end ReinasMarca
