import ReinasFormulas.Meta
import ReinasC2Filas
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Momentos de la integral axial formal hasta el coste tres

La serie e = exp(acción) cumple (n+1) e_(n+1) = Σ e_i (j+1) a_(j+1), con i + j = n. De ahí salen 720 e₆ y
120 e₅ como polinomios en los coeficientes a_k de la acción, y los dos números que hacen falta. -/
namespace ReinasTercero.FondoTres
open Finset PowerSeries ReinasMarca
open ReinasC2Filas.Momentos (L potenciaW a1 a2 a3 a4)
open ReinasC2Conjunto.Marca (escalaW)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

/-! ## 1. La recurrencia de la exponencial -/

local notation "ft_D" => PowerSeries.derivative PolVW

theorem ft_DEsc (x : ℝ) : ft_D (esc x) = 0 := by
  ext n : 1
  rw [PowerSeries.coeff_derivative,map_zero]
  change coeff PolVW (n+1) (C PolVW (escP x)) * _ = 0
  rw [coeff_C,if_neg (Nat.succ_ne_zero n),zero_mul]

theorem ft_DPor (f g : Formal) : ft_D (f*g) = f * ft_D g + g * ft_D f := PowerSeries.derivativeFun_mul f g

theorem ft_DPot (f : Formal) (k : ℕ) : ft_D (f^(k+1)) = ((k+1:ℕ):Formal) * f^k * ft_D f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ft_DPor,ih]; push_cast; ring

theorem ft_DParcial (f : Formal) (k : ℕ) : ft_D (parcialExp f (k+1)) = parcialExp f k * ft_D f := by
  unfold parcialExp
  rw [map_sum,sum_range_succ',sum_mul]
  have e : ft_D (esc ((Nat.factorial 0:ℝ)⁻¹) * f^0) = 0 := by rw [pow_zero,mul_one,ft_DEsc]
  rw [e,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [ft_DPor,ft_DEsc,mul_zero,add_zero,ft_DPot,← factorialBaja i]
  ring

theorem ft_DExp {f : Formal} (hf : constantCoeff PolVW f = 0) : ft_D (expFis f) = expFis f * ft_D f := by
  ext n : 1
  have h1 : coeff PolVW n (ft_D (expFis f)) = coeff PolVW n (ft_D (parcialExp f (n+1))) := by
    rw [PowerSeries.coeff_derivative,PowerSeries.coeff_derivative,igualHasta hf le_rfl]
  rw [h1,ft_DParcial,coeff_mul,coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have he : p.1+p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [igualHasta hf (show p.1 ≤ n by omega)]

/-- Los coeficientes de la exponencial de la acción. -/
def ft_e (n : ℕ) : PolVW := coeff PolVW n (expFis accionVW)
def ft_a (n : ℕ) : PolVW := coeff PolVW n accionVW

theorem ft_recurre (n : ℕ) : ((n+1:ℕ):PolVW) * ft_e (n+1) =
    ∑ i ∈ range (n+1), ft_e i * (((n-i+1:ℕ):PolVW) * ft_a (n-i+1)) := by
  have h := congrArg (coeff PolVW n) (ft_DExp inicialAccion)
  rw [PowerSeries.coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_derivative] at h
  unfold ft_e ft_a
  push_cast at h ⊢
  rw [mul_comm,h]
  exact sum_congr rfl fun i _ => by ring

theorem ft_eCero : ft_e 0 = 1 := by
  unfold ft_e; rw [coeff_zero_eq_constantCoeff_apply,expInicial]

theorem ft_e5 : ((120:ℕ):PolVW) * ft_e 5 = ft_a 1^5 + (20:ℕ)*(ft_a 1^3*ft_a 2) + (60:ℕ)*(ft_a 1*ft_a 2^2) +
    (60:ℕ)*(ft_a 1^2*ft_a 3) + (120:ℕ)*(ft_a 2*ft_a 3) + (120:ℕ)*(ft_a 1*ft_a 4) + (120:ℕ)*ft_a 5 := by
  have h1 := ft_recurre 0
  have h2 := ft_recurre 1
  have h3 := ft_recurre 2
  have h4 := ft_recurre 3
  have h5 := ft_recurre 4
  simp only [sum_range_succ,sum_range_zero,ft_eCero] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5 ⊢
  rw [h1] at h2 h3 h4 h5
  linear_combination 24*h5 + 6*ft_a 1*h4 + (16*ft_a 2 + 2*ft_a 1^2)*h3 +
    (36*ft_a 3 + 14*ft_a 1*ft_a 2 + ft_a 1^3)*h2

theorem ft_e6 : ((720:ℕ):PolVW) * ft_e 6 = ft_a 1^6 + (30:ℕ)*(ft_a 1^4*ft_a 2) + (180:ℕ)*(ft_a 1^2*ft_a 2^2) +
    (120:ℕ)*ft_a 2^3 + (120:ℕ)*(ft_a 1^3*ft_a 3) + (720:ℕ)*(ft_a 1*ft_a 2*ft_a 3) + (360:ℕ)*ft_a 3^2 +
    (360:ℕ)*(ft_a 1^2*ft_a 4) + (720:ℕ)*(ft_a 2*ft_a 4) + (720:ℕ)*(ft_a 1*ft_a 5) + (720:ℕ)*ft_a 6 := by
  have h1 := ft_recurre 0
  have h2 := ft_recurre 1
  have h3 := ft_recurre 2
  have h4 := ft_recurre 3
  have h5 := ft_recurre 4
  have h6 := ft_recurre 5
  simp only [sum_range_succ,sum_range_zero,ft_eCero] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1] at h2 h3 h4 h5 h6
  linear_combination 120*h6 + 24*ft_a 1*h5 + (6*ft_a 1^2 + 60*ft_a 2)*h4 +
    (120*ft_a 3 + 36*ft_a 1*ft_a 2 + 2*ft_a 1^3)*h3 +
    (240*ft_a 4 + 96*ft_a 1*ft_a 3 + 24*ft_a 1^2*ft_a 2 + 60*ft_a 2^2 + ft_a 1^4)*h2

end
end ReinasTercero.FondoTres
