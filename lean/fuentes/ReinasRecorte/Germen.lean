import ReinasRecorte.Complejo

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Cociente normalizado en uno. No se elige una rama para el valor de P en cero. -/
def desfase (Z P : ℂ → ℂ) (z : ℂ) :=
  Complex.log (Z z / Z 0) - (P z - P 0)

def colaGermen (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | k+1 => dslope (colaGermen f k) 0

def coefGermen (f : ℂ → ℂ) (a : ℕ) := colaGermen f (a+1) 0

theorem separaGermen {f : ℂ → ℂ} (hf : f 0 = 0) (N : ℕ) (z : ℂ) :
    f z = polError N (coefGermen f) z + z^(N+1) * colaGermen f (N+1) z := by
  have paso (k : ℕ) : z * colaGermen f (k+1) z = colaGermen f k z - colaGermen f k 0 := by
    simpa only [colaGermen, sub_zero, smul_eq_mul] using sub_smul_dslope (colaGermen f k) 0 z
  induction N with
  | zero => simpa [polError, colaGermen, hf] using (paso 0).symm
  | succ N ih =>
    unfold polError at ih ⊢
    rw [sum_range_succ, pow_succ z (N+1), mul_assoc, paso, coefGermen]
    linear_combination ih

theorem regularCola {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    DifferentiableAt ℂ (colaGermen f N) 0 := by
  obtain ⟨S,hS,h⟩ := hf.eventually_analyticAt.exists_mem
  suffices DifferentiableOn ℂ (colaGermen f N) S from this.differentiableAt hS
  induction N with
  | zero => exact fun z hz => (h z hz).differentiableAt.differentiableWithinAt
  | succ N ih => exact (Complex.differentiableOn_dslope hS).mpr ih

theorem germenLocal {Z P : ℂ → ℂ} (hZ : AnalyticAt ℂ Z 0) (hP : AnalyticAt ℂ P 0)
    (h0 : Complex.exp (P 0) = Z 0) (N : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableAt ℂ G 0 ∧ (∀ᶠ z in 𝓝 (0:ℂ), Complex.exp (G z) = Z z) ∧
    DivisibleOrigen (N+1) (fun z => P z + polError N (coefGermen (desfase Z P)) z - G z) := by
  have hn : Z 0 ≠ 0 := h0 ▸ Complex.exp_ne_zero _
  have hc : AnalyticAt ℂ (fun z => Z z / Z 0) 0 := hZ.div analyticAt_const hn
  have hd : AnalyticAt ℂ (desfase Z P) 0 :=
    (hc.clog (by simp [div_self hn])).sub (hP.sub analyticAt_const)
  have he : desfase Z P 0 = 0 := by simp [desfase, div_self hn]
  refine ⟨fun z => P z + desfase Z P z, hP.differentiableAt.add hd.differentiableAt, ?_,
    fun z => -colaGermen (desfase Z P) (N+1) z, (regularCola hd _).neg, ?_⟩
  · filter_upwards [hZ.continuousAt.eventually_ne hn] with z hz
    rw [desfase, show P z + (Complex.log (Z z / Z 0) - (P z - P 0)) =
      Complex.log (Z z / Z 0) + P 0 by ring, Complex.exp_add,
      Complex.exp_log (div_ne_zero hz hn), h0, div_mul_cancel₀ _ hn]
  · exact Eventually.of_forall fun z => by
      dsimp
      linear_combination -(separaGermen he N z)

end
end ReinasRecorte
