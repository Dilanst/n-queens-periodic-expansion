import ReinasMomentos.HolomorfaMeta
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem derivableProy (hn : 0 < n) (y : Indice n → ℝ) {U : Set ℂ}
    (v : ℂ → Indice n → ℂ) (hv : ∀ i, DifferentiableOn ℂ (fun t => v t i) U) (i : Indice n) :
    DifferentiableOn ℂ (fun t => proyC y (v t) i) U := by
  obtain ⟨A,hA⟩ := matrizC hn y
  simp only [hA]
  exact DifferentiableOn.sum (A := fun j t => A i j * v t j) fun j _ => (differentiableOn_const _).mul (hv j)

theorem iteraEntera (hn : 0 < n) (y : Indice n → ℝ) (k : ℕ) (i : Indice n) :
    DifferentiableOn ℂ (fun t => (pasoC y t)^[k] 0 i) discoP := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply,Pi.zero_apply]
    exact (differentiableOn_const _)
  | succ k ih =>
    let v := fun t => (pasoC y t)^[k] 0
    have d := derivableProy hn y v ih i
    have a : DifferentiableOn ℂ (fun t => 1 + (v t i - proyC y (v t) i)) discoP :=
      (differentiableOn_const _).add ((ih i).sub d)
    have b : DifferentiableOn ℂ (fun t : ℂ =>
        t * (factorCelda i : ℂ) * (Real.exp (y i) : ℂ)) discoP :=
      (differentiableOn_id.mul (differentiableOn_const _)).mul (differentiableOn_const _)
    simp only [Function.iterate_succ_apply']
    exact ((d.neg.cexp.sub (differentiableOn_const _)).sub d.neg).add
      (a.mul ((differentiableOn_const _).sub (((differentiableOn_const _).sub (b.mul a)).pow 3)))

theorem analiticaP : LeyAnaliticaP := by
  obtain ⟨hr,ht,_⟩ := bolaCerrada bajoPos altoPos
  refine ⟨ht,?_⟩
  intro n x hn hx y
  have ex (t : ℂ) : ∃ v, ‖t‖ ≤ radioT bajo alto →
      bolaC (radioC bajo alto) v ∧ CampoC y t v ∧
        ∀ i, ‖potencialC y v i - (y i : ℂ)‖ ≤ 1/2 ∧
          bajo/2 ≤ ‖masaC y v i‖ ∧ ‖masaC y v i‖ ≤ 2 * alto := by
    by_cases h : ‖t‖ ≤ radioT bajo alto
    · obtain ⟨v,hv⟩ := (camposDisco hn hx h).exists
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun ht' => (h ht').elim⟩
  choose v hv using ex
  have ho : IsOpen discoP := Metric.isOpen_ball
  have dv (i) : DifferentiableOn ℂ (fun t => v t i) discoP := by
    have hconv : TendstoUniformlyOn
        (fun k (t : ℂ) => (pasoC y t)^[k] 0 i) (fun t => v t i) atTop discoP := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
      have h0 : Tendsto (fun k : ℕ => radioC bajo alto * (1/2:ℝ)^k) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (radioC bajo alto)
      refine (h0.eventually (gt_mem_nhds he)).mono fun k hk t ht' => ?_
      have h : ‖t‖ ≤ radioT bajo alto := by simpa only [dist_zero_right] using (Metric.mem_ball.mp ht').le
      obtain ⟨hb,hc,_⟩ := hv t h
      rw [dist_eq_norm]
      exact ((picardC hn hx h).2.2 (v t) hb ((campoFijoC hn hx t _).mp hc) k i).trans_lt hk
    exact hconv.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun k => iteraEntera hn y k i) ho
  refine ⟨v,hv,fun i => ?_,?_⟩
  · have dp := derivableProy hn y v dv i
    have h₁ : DifferentiableOn ℂ (fun t => potencialC y (v t) i) discoP :=
      (differentiableOn_const _).sub dp
    have h₂ : DifferentiableOn ℂ (fun t => masaC y (v t) i) discoP :=
      (differentiableOn_const _).mul ((differentiableOn_const _).add ((dv i).sub dp))
    exact ⟨(dv i).analyticOnNhd ho,h₁.analyticOnNhd ho,h₂.analyticOnNhd ho⟩
  · have h : ‖(0:ℂ)‖ ≤ radioT bajo alto := by simpa using ht.le
    apply (picardC hn hx h).1.unique
    · exact ⟨(hv _ h).1,(campoFijoC hn hx 0 _).mp (hv _ h).2.1⟩
    refine ⟨fun i => by simp [hr.le],?_⟩
    obtain ⟨A,hA⟩ := matrizC hn (levanta x)
    funext i
    simp [pasoC,hA,colaC,cuboC]

end
end ReinasMomentos
