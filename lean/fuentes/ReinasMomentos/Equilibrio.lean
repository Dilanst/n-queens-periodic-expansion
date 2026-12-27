import ReinasMomentos.Observa
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


theorem equilibrioDual : LeyEquilibrioDual := by
  intro F hf hg ι β X Y S d w hx datos s e U M D
  obtain ⟨N,B,T,hB,hT,hN⟩ := uniformeMovimiento hf hg
  let f := extiende s e (inicial Y) (campoEscalado Y)
  let g := extiende s e (inicial (quieta X)) (campoReal X Y)
  have hr : ∃ m L A R E, 128 ≤ m ∧
      RedAcotada S (extendida s) w f g d 1 m L A R E := by
    obtain ⟨m,L,A,hL,hA,hm⟩ := datos
    have ha : (1:ℝ) ≤ (s.card:ℝ)+1 := le_add_of_nonneg_left (by positivity)
    refine ⟨max 128 (max m N),L,A,((s.card:ℝ)+1)*B,((s.card:ℝ)+1)*T,le_max_left _ _,
      hL,hA,one_le_mul_of_one_le_of_one_le ha hB,by positivity,?_,?_⟩
    · intro n hn hp
      exact (hm n (le_of_max_le_left (le_of_max_le_right hn)) hp).2.1
    intro n hn hp i hi
    obtain ⟨hy,_,hw⟩ := hm n (le_of_max_le_left (le_of_max_le_right hn)) hp
    obtain ⟨ha,hb⟩ := hx n (le_of_max_le_left hn)
    have h := hN n (le_of_max_le_right (le_of_max_le_right hn)) hp X Y ha hb hy
    exact ⟨hw i hi, fun j _ => cotaExtension s e (inicial Y) (inicial (quieta X))
      (campoEscalado Y) (campoReal X Y) hB hT h i j⟩
  obtain ⟨m,L,A,R,E,_,hr⟩ := hr
  have hdiff : ErrorO 2 (fun n => M 1 n - D n) := by
    obtain ⟨C,m',hC,hc⟩ := (redEquivalente F hr).1
    refine ⟨C,m',hC,?_⟩
    intro n hn hp
    have h := hc n hn hp
    have ef : normalizada S d (red (extendida s) w f) n = M 1 n := by
      rw [show M 1 n = parFisico (carga S d s w e Y n) (Y n 1 - Y n 0) from
        leePrimerMomento S d s w e Y n]
      exact extiendeLee S d s w e Y (fun n => Y n 1 - Y n 0) n
    have eg : normalizada S d (red (extendida s) w g) n = D n :=
      extiendeDos S d s w e Y X n hp
    dsimp only at h
    rw [ef,eg] at h
    exact h
  have eq (b) : Corte (M 1) b 1 ↔ Corte D b 1 := by
    have rev : ErrorO 2 (fun n => D n - M 1 n) := by
      obtain ⟨C,m,hC,hc⟩ := hdiff
      exact ⟨C,m,hC,fun n hn hp => by rw [abs_sub_comm]; exact hc n hn hp⟩
    exact ⟨pasaCorte rev,pasaCorte hdiff⟩
  exact ⟨hdiff,eq,fun a b ha hb hc =>
    (primerMomento hf hg hx datos s e a b ha hb hc).2.trans (eq b)⟩

end
end ReinasMomentos
