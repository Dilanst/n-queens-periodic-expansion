import ReinasPuente.ImplicitaMeta
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace ReinasPuente
open Filter Topology
noncomputable section
set_option maxHeartbeats 2500000

/-- Se resta el diferencial completo a F. El mapa de las ecuaciones
aumentadas tiene entonces derivada identidad. En el segundo miembro
se devuelve exactamente la parte del diferencial que depende de t. -/
theorem inversaR {n : ℕ} {F : ℝ × VectorR n → VectorR n}
    (h0 : F 0 = 0) (h : ContDiffAt ℝ 2 F 0)
    (hd : ∀ x : VectorR n, fderiv ℝ F 0 (0,x) = 0) :
    ∃ x : ℝ → VectorR n, x 0 = 0 ∧ ContDiffAt ℝ 2 x 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, x t = F (t,x t) := by
  let D := fderiv ℝ F 0
  let G : ℝ × VectorR n → ℝ × VectorR n := fun z => z - (0,F z - D z)
  let b : ℝ → ℝ × VectorR n := fun t => (t,D (t,0))
  have hg0 : G 0 = 0 := by simp [G,h0]
  have hb0 : b 0 = 0 := by
    change ((0:ℝ), D 0) = _
    rw [map_zero]; rfl
  have hg : ContDiffAt ℝ 2 G 0 :=
    contDiffAt_id.sub (contDiffAt_const.prodMk (h.sub D.contDiff.contDiffAt))
  have hb : ContDiffAt ℝ 2 b 0 :=
    contDiffAt_id.prodMk (D.contDiff.contDiffAt.comp 0 (contDiffAt_id.prodMk contDiffAt_const))
  let J := ContinuousLinearEquiv.refl ℝ (ℝ × VectorR n)
  have hi : HasFDerivAt G (J : (ℝ × VectorR n) →L[ℝ] (ℝ × VectorR n)) 0 := by
    have hc : HasFDerivAt (fun _ : ℝ × VectorR n => (0:ℝ)) (0 : (ℝ × VectorR n) →L[ℝ] ℝ) 0 :=
      hasFDerivAt_const _ _
    have hf : HasFDerivAt F D 0 := (h.differentiableAt (by norm_num)).hasFDerivAt
    have hI := (ContinuousLinearMap.id ℝ (ℝ × VectorR n)).hasFDerivAt (x := 0)
    have he := hI.sub (hc.prodMk (hf.sub D.hasFDerivAt))
    have hz : (0 : (ℝ × VectorR n) →L[ℝ] ℝ).prod (D - D) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      rw [sub_self]
      rfl
    rw [hz,sub_zero] at he
    exact he
  have h2 : 1 ≤ (2 : WithTop ENat) := by norm_num
  let Y := hg.localInverse hi h2
  have hy0 : Y 0 = 0 := by
    have hh : Y (G 0) = 0 := hg.localInverse_apply_image hi h2
    rwa [hg0] at hh
  have hy : ContDiffAt ℝ 2 Y 0 := by
    have hh : ContDiffAt ℝ 2 Y (G 0) := hg.to_localInverse hi h2
    rwa [hg0] at hh
  have hright : ∀ᶠ w in 𝓝 (G 0), G (Y w) = w :=
    (hg.hasStrictFDerivAt' hi h2).eventually_right_inverse
  rw [hg0,← hb0] at hright
  refine ⟨fun t => (Y (b t)).2, ?_, ?_, ?_⟩
  · change (Y (b 0)).2 = 0
    rw [hb0,hy0]; rfl
  · have hy' : ContDiffAt ℝ 2 Y (b 0) := by rwa [hb0]
    exact (hy'.comp 0 hb).snd
  · filter_upwards [hb.continuousAt.eventually hright] with t ht
    let z := Y (b t)
    have hp : z.1 - 0 = t := congrArg Prod.fst ht
    have hx : z.2 - (F z - D z) = D (t,0) := congrArg Prod.snd ht
    rw [sub_zero] at hp
    have hz : z = (t,z.2) := Prod.ext hp rfl
    have hd' : D z = D (t,0) := by
      have ha : z = (t,0) + (0,z.2) := by
        apply Prod.ext
        · change z.1 = t + 0; rw [add_zero,hp]
        · change z.2 = 0 + z.2; rw [zero_add]
      calc
        D z = D ((t,0) + (0,z.2)) := congrArg D ha
        _ = D (t,0) := by rw [map_add,show D (0,z.2) = 0 from hd _,add_zero]
    rw [hd',sub_eq_iff_eq_add,add_comm,sub_add_cancel] at hx
    exact hx.trans (congrArg F hz)

end
end ReinasPuente

