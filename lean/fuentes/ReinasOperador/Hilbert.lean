import ReinasOperador.EnunciadosHilbert
import ReinasGanancia.Inversa

namespace ReinasOperador
open ReinasGanancia ReinasTaylor Set

/-- La coercividad da una cota inferior de la norma de I+K. La imagen
es completa y su complemento ortogonal es nulo. Esta parte vale incluso
sin la simetría que se usa después al construir el núcleo. -/
theorem inversaHilbert : LeyInversaHilbert := by
  intro E _ _ _ K δ hδ h
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + K
  have inferior (u : E) : ‖u‖ ≤ δ⁻¹ * ‖A u‖ := by
    apply (le_inv_mul_iff₀ hδ).mpr
    by_cases hu : u = 0
    · simp [hu]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
    calc
      δ * ‖u‖ * ‖u‖ = δ * ‖u‖^2 := by rw [pow_two, mul_assoc]
      _ ≤ innerₗ E (A u) u := h u
      _ ≤ ‖A u‖ * ‖u‖ := real_inner_le_norm _ _
  have anti : AntilipschitzWith ⟨δ⁻¹, (inv_pos.mpr hδ).le⟩ A :=
    A.antilipschitz_of_bound inferior
  have inyectiva : LinearMap.ker A.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr anti.injective
  have sobre : LinearMap.range A.toLinearMap = ⊤ := by
    letI : CompleteSpace (LinearMap.range A.toLinearMap) := anti.completeSpace_range_clm
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply bot_unique
    intro w hw
    have cero : innerₗ E (A w) w = 0 := hw (A w) ⟨w, rfl⟩
    rw [Submodule.mem_bot]
    by_contra hne
    have pos : 0 < δ * ‖w‖^2 := mul_pos hδ (pow_pos (norm_pos_iff.mpr hne) _)
    exact (not_le_of_gt pos) ((h w).trans_eq cero)
  let T : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective A inyectiva sobre
  let L := T.symm.toContinuousLinearMap
  have hd (v : E) : A (L v) = v := T.apply_symm_apply v
  have hi (u : E) : L (A u) = u := T.symm_apply_apply u
  have norma (v : E) : ‖L v‖ ≤ δ⁻¹ * ‖v‖ := by
    have hv := inferior (L v)
    rwa [hd] at hv
  exact ⟨L, hd, hi, L.opNorm_le_bound (inv_pos.mpr hδ).le norma, norma⟩

/-- El producto interior y la inversa continua producen los datos algebraicos
utilizados para evaluar las caras y para la expansión de J. -/
theorem nucleoHilbert : LeyNucleoHilbert := by
  intro ι E _ _ _ H c K δ hH adj hδ h
  obtain ⟨L, hd, hi, _, norma⟩ := inversaHilbert K hδ h
  let N : Nucleo ι E := {
    H := H
    c := c
    q := innerₗ E
    K := K.toLinearMap
    L := L.toLinearMap
    simH := hH
    simq := fun u v => real_inner_comm v u
    adj := adj
    der := LinearMap.ext hd
    izq := LinearMap.ext hi
  }
  exact ⟨N, rfl, rfl, rfl, rfl, norma⟩

/-- El representante de Lc es H menos la corrección, por la identidad
Lc = c − KLc. Su cota puntual permite probar la variación de la corrección
con una estimación dual de las diferencias de secciones. -/
theorem correccionHilbert : LeyCorreccionHilbert := by
  intro ι E _ _ N R δ A B hs hq hδ hA hB hL hH hc
  have formula (x y : ι) : correccion N x y = N.q (N.c x) (N.L (N.c y)) := by
    unfold correccion Nucleo.J
    ring
  have cota (x y : ι) : |correccion N x y| ≤ B * (δ⁻¹ * B) := by
    rw [formula, hq]
    have hLy := (hL (N.c y)).trans (mul_le_mul_of_nonneg_left (hc y) (inv_pos.mpr hδ).le)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hc x) hLy (norm_nonneg _) hB)
  have jota (x y : ι) : |N.J x y| ≤ costeHilbert δ A B := by
    have eq : N.J x y = -N.H x y + correccion N x y := by unfold correccion; ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact add_le_add (hH x y) (cota x y)
  have representa (y : ι) : R (fun x => N.H x y - correccion N x y) (N.L (N.c y)) := by
    have inv : N.L (N.c y) + N.K (N.L (N.c y)) = N.c y :=
      LinearMap.congr_fun N.der (N.c y)
    have rep := hs.1 _ _ _ _ (hs.2.1 y) (hs.2.2 (N.L (N.c y)))
    rw [sub_eq_iff_eq_add.mpr inv.symm] at rep
    simp only [formula]
    exact rep
  have sim (x y : ι) : correccion N x y = correccion N y x := by
    unfold correccion
    rw [((caras N hs).2.2.2 x y).1, N.simH x y]
  refine ⟨cota, jota, ?_⟩
  intro x x' y η hvar
  have repCota (t : ι) : |N.H t y - correccion N t y| ≤ costeHilbert δ A B := by
    exact (abs_sub _ _).trans (add_le_add (hH t y) (cota t y))
  have hp : 0 ≤ costeHilbert δ A B := by unfold costeHilbert; positivity
  have varia := hvar _ _ _ (representa y) hp repCota
  rw [map_sub, LinearMap.sub_apply, ← formula, ← formula] at varia
  refine ⟨varia, ?_⟩
  rw [sim y x', sim y x]
  exact varia

theorem lipHilbert : LeyLipHilbert := by
  intro ι E _ _ N R δ A B D a b e h hvar y
  constructor
  · intro z hz z' hz'
    rw [mul_right_comm D]
    exact (h.cambio _ _ y _ (hvar z hz z' hz')).1
  · intro z hz z' hz'
    rw [mul_right_comm D]
    exact (h.cambio _ _ y _ (hvar z hz z' hz')).2

end ReinasOperador
