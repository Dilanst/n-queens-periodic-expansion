import ReinasExtraccion.Coeficientes
import ReinasExtraccion.Listas
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000


variable {f : ℂ → ℂ}

/-- Comparación por la identidad (exp f)' = f' exp f, con el último
    sumando aislado. Los índices empiezan en cero. -/
theorem recurreLog (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (a : ℕ) :
    jet f (a+1) = jet (fun z => Complex.exp (f z)) (a+1) +
      ∑ i ∈ range a, razon a i * jet f (i+1) * jet (fun z => Complex.exp (f z)) (a-i) := by
  let H := fun z => Complex.exp (f z)
  have he : AnalyticAt ℂ H 0 := hf.cexp
  have h : deriv H =ᶠ[𝓝 0] (fun z => deriv f z * H z) := by
    filter_upwards [hf.eventually_analyticAt] with z hz
    exact hz.differentiableAt.hasDerivAt.cexp.deriv.trans (mul_comm _ _)
  have e := jetCongr h a
  rw [jetDeriv he,jetProducto hf.deriv he,sum_range_succ] at e
  have hh : jet H 0 = 1 := by simp [jetCero,H,h0]
  simp only [jetDeriv hf,Nat.sub_self,hh,mul_one] at e
  have ha : (a:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero a)
  apply mul_left_cancel₀ ha
  change _ = ((a:ℂ)+1) * (jet H (a+1) + _)
  rw [mul_add, e, mul_sum, add_comm _ (((a:ℂ)+1) * _),add_assoc]
  symm
  apply add_eq_left.mpr
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  unfold razon
  field_simp
  <;> ring

theorem recurreEscala (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (a : ℕ) (t : ℝ) :
    (t^(a+1)) • jet f (a+1) = (t^(a+1)) • jet (fun z => Complex.exp (f z)) (a+1) +
      ∑ i ∈ range a, razon a i * ((t^(i+1)) • jet f (i+1)) *
        ((t^(a-i)) • jet (fun z => Complex.exp (f z)) (a-i)) := by
  rw [recurreLog hf h0 a,smul_add,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h : t^(a+1) = t^(i+1)*t^(a-i) := by
    rw [← pow_add,show i+1+(a-i) = a+1 from by have := mem_range.mp hi; omega]
  rw [h]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

/-- De los coeficientes de la partición exponenciada a hF con los
    cocientes factoriales intactos, para un corte arbitrario. -/
theorem hFDesdeCoeficientes (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    {s N : ℕ} {r : ℝ} (b : ℕ → ℕ → ℂ)
    (hb : ∀ k, 0 < k → k ≤ N →
      ((2*r)^k) • jet (fun z => Complex.exp (f z)) k =
        ∑ h ∈ range (k+1), (fondo s h / fondo s 0) • b k h)
    (a : ℕ) (ha : a < N) :
    ((2*r)^(a+1)) • coefGermen f a = valorTorres (cargaPal (palabrasLog b a)) s := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    change ((2*r)^(a+1)) • jet f (a+1) = _
    rw [recurreEscala hf h0,leeTorres,pasoPalabras,valorLetra,hb (a+1) (by omega) ha]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hia := mem_range.mp hi
    have e := ih i hia (by omega)
    rw [leeTorres] at e
    rw [valorLetra,hb (a-i) (by omega) (by omega),← e]
    rfl


end
end ReinasExtraccion
