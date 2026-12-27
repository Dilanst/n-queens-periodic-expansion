import ReinasFila.BaseMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

theorem leyInserta : LeyInserta := by
  intro n t π ht z k
  unfold inserta vista coloca
  refine Prod.ext ?_ ?_
  · rfl
  dsimp only [Prod.snd,Prod.fst]
  funext i
  by_cases hi : i.val < t
  · simp [hi,show i.val < t+1 by omega]
  by_cases hi' : i.val = t
  · have he : i = (⟨t,ht⟩ : Fin n) := Fin.ext hi'
    subst i
    simp
  simp [hi,hi',show ¬ i.val < t+1 by omega]

end
end ReinasFila
