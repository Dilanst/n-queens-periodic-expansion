import ReinasDiscrepancia.UnidoMeta

namespace ReinasDiscrepancia
open ReinasPaso ReinasMomentos ReinasExistencia ReinasAnaliticas Filter

theorem criterioUnido : LeyCriterioUnido := by
  intro ℓ u x y ht
  let r := fun n => residuoLog Q ℓ n - parcial u 2 n
  -- El límite conocido, con ambas filas nulas, elimina sólo el resto cúbico.
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)^2 * r n) atTop (nhds 0) := by
    have he : ErrorO 3 (fun n => r n - parcial (fun _ _ => 0) 2 n) := by
      simpa only [dosFilasParcial, zero_div, add_zero, sub_zero, r] using ht.2
    have hp : Plano (fun _ => 0) 0 := by
      intro ε hε
      exact ⟨0,fun _ _ _ => by simpa using hε.le⟩
    simpa only [zero_div, sub_zero] using
      (limiteDos (R:=r) (u:=fun _ _ => 0) (y:=0) he hp tendsto_const_nhds)
  have identidad (n : ℕ) (hn : 0 < n) :
      (n:ℝ)^2 * (residuoLog Q ℓ n - x/n) - (n:ℝ)^2 * r n =
        (n:ℝ) * (u 1 n - x) + u 2 n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold r
    rw [dosFilasParcial]
    field_simp
    ring
  constructor
  · intro h
    have hs := h.2.sub h0
    rw [sub_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact identidad n hn
  · intro h
    refine ⟨ht.1,?_⟩
    have hs := h.add h0
    rw [add_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (sub_eq_iff_eq_add.mp (identidad n hn)).symm

theorem unido : LeyUnido := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr h
  have ht := ReinasMascara.transferenciaMascara hJ
    (ReinasMascara.entrada (ReinasTrayecto.ingreso hf)) hi hd hr
  exact (criterioUnido (x:=x) (y:=y) ht).2 h

end ReinasDiscrepancia
