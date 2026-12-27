import ReinasMomentos.RadioCauchy
import ReinasMomentos.Holomorfa
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem radioCoordenadas : LeyRadioCoordenadas := by
  intro X hX
  have hR := analiticaP.1
  have ex (n) (hn : 128 ≤ n) := analiticaP.2 (by omega : 0 < n) (hX n hn)
  choose v hv using ex
  let V : ∀ n, ℂ → Indice n → ℂ := fun n => if h : 128 ≤ n then v n h else 0
  have hr : 0 < radioT bajo alto / 2 := by positivity
  have hs : Metric.closedBall (0:ℂ) (radioT bajo alto / 2) ⊆ discoP :=
    Metric.closedBall_subset_ball (by linarith only [hR])
  refine ⟨V,?_,?_⟩
  · intro n hn t ht
    simp only [V,dif_pos hn]
    exact ((hv n hn).1 t ht).2.1
  intro i
  dsimp only
  constructor
  · apply (radioCauchy (N:=128) (M:=2*alto) hr (mul_nonneg (by norm_num) altoPos.le) ?_).2
    intro n hn _
    simp only [V,dif_pos hn]
    refine ⟨((hv n hn).2.1 (i n hn)).2.2.differentiableOn.mono hs,?_⟩
    intro t ht
    exact (((hv n hn).1 t (by linarith only [ht,hR])).2.2 (i n hn)).2.2
  · apply (radioCauchy (N:=128) (M:=1/2) hr (by norm_num) ?_).2
    intro n hn _
    simp only [V,dif_pos hn]
    refine ⟨(((hv n hn).2.1 (i n hn)).2.1.differentiableOn.mono hs).sub (differentiableOn_const _),?_⟩
    intro t ht
    exact (((hv n hn).1 t (by linarith only [ht,hR])).2.2 (i n hn)).1

end
end ReinasMomentos
