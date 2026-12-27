import ReinasL2.EnunciadosClases

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory Set Filter
open scoped ENNReal

theorem finita : LeyFinita := by
  exact ⟨by rw [masaTab.1]; norm_num⟩

theorem representaClase : LeyRepresenta := by
  intro f hf
  rw [clase,dif_pos hf]
  exact ⟨hf,hf.coeFn_toLp.symm⟩

theorem canonica : LeyCanonica := fun u => ⟨Lp.memLp u,EventuallyEq.rfl⟩

theorem resta : LeyResta := by
  intro f g u v hf hg
  exact ⟨hf.1.sub hg.1,(hf.2.sub hg.2).trans (Lp.coeFn_sub u v).symm⟩

theorem integralClase : LeyIntegralClase := by
  intro f g u v hf hg
  have he : (fun x => innerₗ ℝ (u x) (v x)) =ᵐ[tab] fun x => f x * g x := by
    filter_upwards [hf.2,hg.2] with x hx hy
    rw [hx,hy,mul_comm]; rfl
  constructor
  · exact (L2.integrable_inner (𝕜:=ℝ) u v).congr he
  · rw [innerₗ_apply,L2.inner_def]
    exact integral_congr_ae he

theorem integrableClase : LeyIntegrableClase := by
  letI : IsFiniteMeasure tab := finita
  intro u
  exact (Lp.memLp u).integrable (by norm_num)

theorem cuadrado : LeyCuadrado := by
  letI : IsFiniteMeasure tab := finita
  intro f u hf D hd
  have hD := (sq_nonneg _).trans (hd (0,0))
  obtain ⟨hi,he⟩ := integralClase hf hf
  rw [innerₗ_apply,real_inner_self_eq_norm_sq] at he
  calc
    _ = ∫ x, f x * f x ∂tab := he
    _ ≤ ∫ _ : Linea, D ∂tab := integral_mono hi (integrable_const _)
        (fun x => by simpa only [pow_two] using hd x)
    _ = tab.real univ * D := by rw [integral_const,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right masaTab.2.total hD

set_option maxHeartbeats 700000 in
theorem filaCon (hm : LeyMedibleH) : LeyFila := by
  letI : IsFiniteMeasure tab := finita
  intro P hp y
  obtain ⟨M,_,hb,_⟩ := controlH hp
  have h1 : Measurable (fun x : Linea => (x,y)) := measurable_id.prodMk measurable_const
  have h : Measurable (fun x => Hfis P x y) := (hm hp).comp h1
  have hh : ∀ᵐ x ∂tab, ‖Hfis P x y‖ ≤ M := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x y
  have mem : MemLp (fun x => Hfis P x y) 2 tab := MemLp.of_bound h.aestronglyMeasurable M hh
  exact representaClase mem

theorem integrableCon (hf : LeyFila) : LeyIntegrable := by
  letI : IsFiniteMeasure tab := finita
  intro P hp x
  exact (hf hp x).1.integrable (by norm_num)

theorem parCon (hf : LeyFila) : LeyPar := by
  intro P hp x f v hr
  exact integralClase (hf hp x) hr

theorem cotaColCon (hf : LeyFila) : LeyCotaCol := by
  intro P hp M h y
  apply cuadrado (hf hp y)
  intro x
  rw [← sq_abs (Hfis P x y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.2.1 x y) 2

end ReinasL2
