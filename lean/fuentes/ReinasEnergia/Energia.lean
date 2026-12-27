import ReinasEnergia.InversaMeta
import ReinasEnergia.Cuadratura
import ReinasEnergia.Margenes
import ReinasEnergia.Geo
import ReinasEnergia.Minimos
import ReinasEnergia.Diagonal

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 800000

theorem masaAcotada {n : ℕ} (hn : 0 < n) {M : ℝ} {f} (hf : Regular M f) :
    masaM hn f ≤ 36*M^2 := by
  have h := tamFisico n hn
  unfold masaM
  calc
    _ ≤ (1/(n:ℝ)) * ∑ _ : Etiqueta n hn, 6*M^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hf.2.1 (lineaFis i)) (by positivity)
    _ = ((Fintype.card (Etiqueta n hn):ℝ)*(1/(n:ℝ)))*(6*M^2) := by
      rw [sum_const,card_univ,nsmul_eq_mul];ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg M)]

theorem corteExacto {n : ℕ} (hn : 0 < n) (P : Perfil) (f : Linea → ℝ) :
    Nonempty (CorteTablero (1/(n:ℝ)) idD idA (peso P) (hD n P) (hA n P)
      (masaM hn f) (energiaM n P f)) :=
  ⟨⟨vf f,vc f,vd n f,va n f,masaExacta hn f,rfl⟩⟩

theorem leyEnergiaM {P : Perfil} (hp : Fisico P) {M : ℝ} (hm : ControlH P M)
    {f : Linea → ℝ} (hf : Regular M f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ hn : 0 < n,
    |masaM hn f - (∫ x, f x * f x ∂tab)| ≤ ε ∧ |energiaM n P f - forma P f| ≤ ε := by
  let η := ε / (2 * (1+36*M^2))
  have hη : 0 < η := by unfold η; positivity
  have hδ : η * (2*(1+36*M^2)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := cuadratura hp hm hf (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := margenes hp η hη
  refine ⟨max N K,fun n hn kn => ?_⟩
  obtain ⟨ha,hb⟩ := hN n (le_of_max_le_left hn) kn
  have hc := (diagonal geo kn P f hη.le (hK n (le_of_max_le_right hn) kn)).trans
      (mul_le_mul_of_nonneg_left (masaAcotada kn hf) hη.le)
  refine ⟨ha.trans (by linarith),?_⟩
  exact (abs_sub_le _ (masaM kn f + dobleM kn P f) _).trans (by linarith only [hc,hb,hδ,hη])

theorem pruebaFisica : LeyPruebaFisica := by
  intro P hp
  obtain ⟨α,β,ha,hb,hmin⟩ := minimos hp
  refine ⟨α,β,ha,hb,?_⟩
  intro M hm f hf ε he
  obtain ⟨N,hN⟩ := leyEnergiaM hp hm hf he
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨hS,hQ⟩ := hN n (Nat.le_succ _) hn
  obtain ⟨hp',hd,ha'⟩ := hmin n hn
  obtain ⟨c⟩ := corteExacto hn P f
  refine ⟨masaM hn f,by linarith only [(abs_le.mp hS).1],
    ⟨⟨n,hn,idD,idA,fun _ _ => rfl,fun _ _ => rfl,peso P,hD n P,hA n P,hp',hd,ha',
      0,energiaM n P f,le_rfl,?_,?_⟩⟩⟩
  · rw [sub_zero]; exact c
  · linarith only [(abs_le.mp hQ).2]

theorem datosFisicos : LeyDatosFisicos := by
  intro P hp
  obtain ⟨M,hm⟩ := controlH hp
  obtain ⟨α,β,ha,hb,h⟩ := pruebaFisica hp
  exact ⟨brechaEnergia α β,brechaPos ha hb,min_le_left _ _,porMuestras hp hm ha hb (h hm)⟩

theorem inversaFisica : LeyInversaFisica := by
  intro P hp
  obtain ⟨δ,hd,hh,h⟩ := datosFisicos hp
  exact ⟨δ,hd,hh,reglaFisica hp h⟩

end
end ReinasEnergia
