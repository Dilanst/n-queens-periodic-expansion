import ReinasMomentos.EquilibrioMeta
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


theorem leeEscalado {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n))
    (d : ℕ) (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (n : ℕ) (hn : 0 < n) :
    momentoProducto S d s w e Y (fun _ => 1) 1 n =
      parFisico (carga S d s w e Y n) (campoEscalado Y n) / (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [leePrimerMomento,eq_div_iff (by positivity : (n:ℝ)^2 ≠ 0),parFisico,parFisico,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [campoEscalado,Pi.sub_apply]
  ring

theorem corteMixto : LeyCorteMixto := by
  intro F Y hf hg ι β X S d w hx hw s e l r c U M h
  obtain ⟨A,B,N,hA,hB,hN⟩ := h.resto
  obtain ⟨L,T,_,hl,ht,_,hF⟩ := fuenteFisica hf hg
  have he : ErrorO 2 (fun n => M 1 n - lecturaMixta Y c l r n) := by
    obtain ⟨m,_,_,_,_,hm⟩ := hw
    refine ⟨8*tasa L T*A*B,max m N,by unfold tasa; positivity,?_⟩
    intro n hn hp
    have hy := (hm n (le_of_max_le_left hn) hp).1
    obtain ⟨e',h',ha,hb,he,hh⟩ := hN n (le_of_max_le_right hn) hp
    dsimp only [M]
    rw [leeEscalado S d s w e Y n hp]
    exact cotaMixta hp hl ht hA hB (fun i => ((hF n hp (Y n) hy).2 i).1)
      (gramEscalado hp hy) ha hb he hh
  refine ⟨he,?_⟩
  intro a b ha hb
  exact ((primerMomento hf hg hx hw s e a b ha (hb.1 0 (by decide))
    (hb.1 1 le_rfl)).2).mpr (pasaCorte he hb)

end
end ReinasMomentos
