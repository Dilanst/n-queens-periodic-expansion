import ReinasTramo.Serie
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

def DiscoEscalar : Prop :=
  ∃ (R M : ℝ) (N : ℕ) (f : ℕ → ℂ → ℂ), 0 < R ∧ 0 ≤ M ∧
    ∀ n ≥ N, 0 < n → RegularCero n ∧
    DifferentiableOn ℂ (f n) (Metric.closedBall 0 R) ∧
    (∀ z : ℂ, ‖z‖ = R → ‖f n z‖ ≤ M) ∧
    ∀ t : ℝ, |t| < R → (f n (t:ℂ)).re = W n t

theorem radioUnido (h : DiscoEscalar) : SumaAcotada (centra unidos) := by
  obtain ⟨R,M,N,f,hr,hm,hf⟩ := h
  apply serieFrontera (centra unidos) W hr hm
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hp
  exact ⟨rfl, serieW (hf n hn hp).1, f n, (hf n hn hp).2⟩

theorem cotaConjunta (h : DiscoEscalar) : RestoFirmadoK := by
  intro k _
  obtain ⟨C,N,hC,hN⟩ := restoCampo (radioUnido h) k
  refine ⟨C,N,hC,?_⟩
  intro n hn hp
  have hx := hN n hn hp
  rw [restoUnido k n hp] at hx
  exact hx

end
end ReinasTramo
