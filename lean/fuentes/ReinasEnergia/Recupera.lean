import ReinasEnergia.LimiteMeta
import ReinasEnergia.MapaMeta
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

theorem ecuacionArea {w σ l r : ℝ} {f g : ℝ → ℝ}
    (h : Area l r g (1 - σ*w)) (hw : 0 ≤ w) (hg : ∀ t, g t = w * f t) :
    ∃ I : ℝ, Area l r f I ∧ 0 < I + σ ∧ w = (I + σ)⁻¹ := by
  have hn : 0 < w := by
    rcases hw.eq_or_lt with hh|hh
    · have hz := intCota (B:=0) h (by
        intro t _; rw [hg,← hh]; simp)
      rw [←hh] at hz; norm_num at hz
    · exact hh
  refine ⟨w⁻¹ * (1-σ*w),?_,?_⟩
  · have he : (fun t => w⁻¹ * g t) = f := by
      ext t;rw [hg,inv_mul_cancel_left₀ hn.ne']
    rw [←he]; exact escalarArea h _
  · rw [show w⁻¹ * (1-σ*w) + σ = w⁻¹ by field_simp]
    exact ⟨by positivity,(inv_inv w).symm⟩

theorem recupera {P : Perfil} {B} (h : ControlPerfil B P) (hp : PositivoDebil P)
    {R C D A} (hm : MapaMargen P R C D A)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, R x = 1)
    (hc : ∀ x ∈ Icc (0:ℝ) 1, C x = 1)
    (hd : ∀ x ∈ Icc (-1:ℝ) 1, D x = 1 - P.resta x)
    (ha : ∀ x ∈ Icc (0:ℝ) 2, A x = 1 - P.suma x) : Fisico P := by
  refine ⟨⟨B,h.1⟩,⟨B,h.2.1⟩,⟨B,h.2.2.1⟩,⟨B,h.2.2.2⟩,?_,?_,?_,?_⟩
  · intro x hx
    norm_num at hx
    apply ecuacionArea (g:=campoM P x) _ (hp.1 x hx)
    · intro y;dsimp only [campoM];ring
    · simpa only [zero_mul,sub_zero,hr x hx] using hm.fila x hx
  · intro y hy
    norm_num at hy
    apply ecuacionArea (g:=fun x => campoM P x y) _ (hp.2.1 y hy)
    · intro x;dsimp only [campoM];ring
    · simpa only [zero_mul,sub_zero,hc y hy] using hm.columna y hy
  · intro d hd'
    norm_num at hd'
    apply ecuacionArea (g:=fun y => campoM P (d+y) y) _ (hp.2.2.1 d hd')
    · intro y;dsimp only [campoM]
      rw [add_sub_cancel_right,show d+y+y = d+2*y by ring];ring
    · simpa only [one_mul,hd d hd'] using hm.resta d hd'
  · intro q hq
    norm_num at hq
    apply ecuacionArea (g:=fun y => campoM P (q-y) y) _ (hp.2.2.2 q hq)
    · intro y;dsimp only [campoM]
      rw [sub_add_cancel,show q-y-y = q-2*y by ring];ring
    · simpa only [one_mul,ha q hq] using hm.suma q hq

end
end ReinasEnergia
