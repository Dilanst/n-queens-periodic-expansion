import ReinasEnergia.Centrado
import ReinasEnergia.Desvio
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical


theorem diagonal : LeyDiagonal := by
  intro ge n hn P f ε _ he
  obtain ⟨hr,hc,hd,ha⟩ := he
  let s := 1/(n:ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  have er := errorEje hs (peso P (n:=n)) (vf f) hr
  have ec := errorEje hs (fun i j : Fin n => peso P j i) (vc f) hc
  rw [mediaCambio] at ec
  have ed := errorOblicua hs (peso P) idD (vd n f) (hD n P) hd
  have ea := errorOblicua hs (peso P) idA (va n f) (hA n P) ha
  rw [energiaM,cuatroCuadrados,productosExactos ge,masaExacta]
  rw [abs_le] at er ec ed ea ⊢
  dsimp [s] at er ec ed ea ⊢
  constructor <;> linarith only [er.1,er.2,ec.1,ec.2,ed.1,ed.2,ea.1,ea.2]

end
end ReinasEnergia
