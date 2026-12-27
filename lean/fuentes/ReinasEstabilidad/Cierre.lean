import ReinasEstabilidad.CierreMeta
import ReinasEstabilidad.Pulso
import ReinasEstabilidad.Radio
import ReinasEstabilidad.Torres
import ReinasEstabilidad.Periodos
import ReinasEstabilidad.RedNewton
import ReinasEstabilidad.Ruta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasExistencia ReinasAnaliticas

theorem redesCortas : LeyRedNewtonCorta := redNewtonCorta ordenCorto

theorem entrada : LeyEntrada := by
  intro F X Y hf hn hx q f h
  obtain ⟨N,_,hk⟩ := redesCortas hf hn
  induction h with
  | directa h => exact h
  | suma s f _ ih => exact ReinasOperador.Rama.suma s f ih
  | @tabla k ι β S s w e d M L A hq hL hA ht hw h =>
    obtain ⟨E,_,hp⟩ := hk k
    have hr := hp (X:=X) (Y:=Y) (S:=S) (w:=w) (d:=d) (M:=max M 128) s e hL hA
      (fun n h' _ => hx n (le_of_max_le_right h'))
      (fun n h' => ht n (le_of_max_le_left h'))
      (fun n h' => hw n (le_of_max_le_left h')) _ hq
    exact hr.2.2.1.mp h

theorem entrega : LeyEntrega := by
  obtain ⟨F,X,C,hf,hn,hc,hx⟩ := casoFisico
  have ex : ∀ n : ℕ, ∃ Y, 128 ≤ n → Trayecto F n Y := by
    intro n
    by_cases h : 128 ≤ n
    · obtain ⟨Y,hy,_⟩ := trayecto F n (by omega)
      exact ⟨Y,fun _ => hy⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose Y hy using ex
  have ambos (n : ℕ) (h : 128 ≤ n) : Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n) :=
    ⟨(hx n h).1,(hx n h).2.1,hy n h⟩
  refine ⟨F,X,Y,C,hf,hn,hc,fun _ => perfilUnico hf hn,?_,?_,?_⟩
  · intro n h
    exact ⟨(hx n h).1,(hx n h).2.1,hy n h,(hx n h).2.2⟩
  · obtain ⟨N,hN,h⟩ := ordenCorto hf hn
    refine ⟨N,hN,fun k => ?_⟩
    obtain ⟨E,hE,he⟩ := h k
    refine ⟨E,hE,fun n h' => ?_⟩
    obtain ⟨ha,hb,hc'⟩ := ambos n (hN.trans h')
    exact he n h' (Y n) hc' (X n) ha hb _ le_rfl
  · intro D P det M₂ B T J L b t hw hr ht hrest hda hj hl hb hram
    exact coeficientesPredictor F D P det M₂ B T J L b hf hw
      (normalizacionRaiz hr ht hrest) hda (sumaPorRadio hj) (sumaPorRadio hl)
      (sumaPorRadio hb) (fun j hj' q => entrada hf hn ambos (hram j hj' q))

end
end ReinasEstabilidad
