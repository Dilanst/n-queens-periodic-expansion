import ReinasTrayecto.ResultadoMeta
import ReinasTrayecto.Monitor
import ReinasTrayecto.Deriva
import ReinasTrayecto.Salida
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem umbrales : LeyUmbrales := by
  intro b ρ α K hρ ha
  obtain ⟨P,hP⟩ := exists_nat_gt (1 / (α-(b+ρ/b)))
  obtain ⟨R,hR⟩ := exists_nat_gt ((K+6) / ρ)
  refine ⟨P+R,?_⟩
  intro n hn hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have hp' : (P:ℝ) ≤ n := by exact_mod_cast (show P ≤ n by omega)
  have hr' : (R:ℝ) ≤ n := by exact_mod_cast (show R ≤ n by omega)
  have h1 := (div_lt_iff₀ (sub_pos.mpr ha)).mp (hP.trans_le hp')
  have h2 := (div_lt_iff₀ hρ).mp (hR.trans_le hr')
  have ht : 1/(n:ℝ) ≤ α-(b+ρ/b) := by
    rw [div_le_iff₀ hn',mul_comm]
    exact h1.le
  exact ⟨by linarith only [ht],(div_le_iff₀ hn').mpr (by rw [mul_comm]; exact h2.le)⟩

theorem ingreso : LeyIngreso := by
  intro X J b ρ lam cara fuera σ h
  obtain ⟨hb,hb1,hρ,η,C,A,c,d₀,E,L,M,ι,γ,α,U,K,N,he,hC,hA,hc,hd,hE,hL,hM,hι,hγ,hγ1,ha,h⟩ := h
  obtain ⟨P,hP⟩ := umbrales (K:=K) hρ ha
  obtain ⟨R,hR⟩ := corte hb hb1
  obtain ⟨S,V,hS⟩ := paradaReal (U:=U) (J:=J) hM hb hb1 hι hγ hγ1
  refine ⟨η,C,A,c,d₀,E,L,V,M,b,ι,γ,N+P+R+S,he,hC,hA,hc,hd,hE,hL,hM,hb,hι,hγ,hγ1,?_⟩
  intro n hn hp
  have hh := h n (by omega) hp
  obtain ⟨med⟩ := hh.medida
  obtain ⟨ha',hk⟩ := hP n (by omega) hp
  obtain ⟨h1,ht,_⟩ := hR n (by omega) hp
  have hz : Zona (X n) J b ρ M ι γ U := by
    refine ⟨hh.inicio,?_,hh.interior⟩
    intro π t hu z hleg
    exact (pasoMonitor med π t hu z hleg).trans (add_le_add le_rfl hk)
  obtain ⟨ht',hm⟩ := hS n (by omega) hp hρ hz (testigo hρ hz hh.momentos)
  refine ⟨localDesde hp hb hb1 hρ hM.le h1 ht ha' hz ?_,
    (fun π => elige π ((X n).masas π)),accion,ht',hm⟩
  exact ⟨hh.paso,(fun π z => lectura hp med π _ le_rfl z),hh.llegada,hh.salida⟩

theorem segundo : LeySegundo := by
  intro X J a ρ lam cara fuera σ P det M₂ B T E L b d₀ d₁ τ₂ τ₃ hJ hf hi hd hr ha hb hc he
  exact ReinasPaso.porPartes hJ
    (ReinasPaso.insumos (ReinasMascara.aInsumos (ReinasMascara.entrada (ingreso hf))))
    hi hd hr ha hb hc he

theorem conjunto : LeyConjunto := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr h1 h2
  exact ReinasMascara.limiteDesdePadres hJ (ingreso hf) hi hd hr h1 h2

end
end ReinasTrayecto
