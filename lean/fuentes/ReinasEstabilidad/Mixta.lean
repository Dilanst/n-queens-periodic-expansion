import ReinasEstabilidad.MixtaMeta

namespace ReinasEstabilidad
open ReinasOperador ReinasExistencia

theorem redMixta : LeyRedMixta := by
  intro F ι β S s w f g d q N L A D B C hL hA hB hC ht he
  have ht₁ : 1 ≤ techo q B C := le_max_left _ _
  have h : RedAcotada S s w f g d q N L A (max D (techo q B C)) C := by
    refine ⟨hL,hA,ht₁.trans (le_max_right _ _),hC,ht,?_⟩
    intro n hn hp i hi
    obtain ⟨hw,hf⟩ := he n hn hp i hi
    refine ⟨hw,?_⟩
    intro k hk
    rcases hf k hk with ⟨hu,hv,hd⟩ | enlace
    · exact ⟨hu.trans (le_max_left _ _),hv.trans (le_max_left _ _),hd⟩
    · obtain ⟨hu,hv,hd⟩ := controlEnlace hp hB hC enlace
      exact ⟨hu.trans (le_max_right _ _),hv.trans (le_max_right _ _),hd⟩
  exact ⟨h,redEquivalente F h⟩

end ReinasEstabilidad
