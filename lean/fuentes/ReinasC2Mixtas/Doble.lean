import ReinasC2Cierre

/-! Dos sitios enlazados por las tres identidades de familias distintas de F.
La marca y el nudo usan la misma reducción. -/
namespace ReinasC2Mixtas.Doble
open Finset ReinasCoste ReinasCoste.Diagrama
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

theorem tres (F : Fam) : (univ.erase F).card = 3 := by
  cases F <;> decide

theorem rango (F : Fam) (D : Diagrama) (hq : D.q = 2)
    (h : ∀ G ∈ univ.erase F, D.Unido G 0 1) : D.rango = 2 := by
  let z : Fin D.q := ⟨0,by omega⟩
  let u : Fin D.q := ⟨1,by omega⟩
  have he (G : Fam) (hG : G ∈ univ.erase F) :
      ecu D G z u ∈ Submodule.span ℝ D.Ecu :=
    rg_unido_mem (show D.Unido G z u from h G hG)
  refine rango_dos D z u (by simp [z,u,Fin.ext_iff]) ?_ (mismo_de_ecu D z u ?_)
  · intro i
    simp only [Fin.ext_iff,z,u]
    omega
  · rcases cubica_casos (univ.erase F) (Or.inl (tres F)) with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨he _ a,he _ b⟩
    · exact Or.inr (Or.inl ⟨he _ a,he _ b⟩)
    · exact Or.inr (Or.inr ⟨he _ a,he _ b⟩)

theorem producto (F : Fam) (T : Tablero) (x y : Fin T.n × Fin T.n) :
    (∏ G ∈ univ.erase F, -delta (T.linea G x) (T.linea G y)) = -(if x = y then 1 else 0) := by
  rw [prod_neg,tres]
  simp only [delta,Tablero.linea,Prod.mk.injEq,true_and]
  rw [prod_boole]
  simp only [casilla_det (univ.erase F) (Or.inl (tres F))]
  ring

end ReinasC2Mixtas.Doble
