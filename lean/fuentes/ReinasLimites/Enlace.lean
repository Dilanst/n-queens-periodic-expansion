import ReinasLimites.EnlaceMeta
import ReinasLimites.Arranque
import ReinasLimites.Tensor
import ReinasLimites.Univar
import ReinasLimites.Indices
import ReinasLimites.Clasicas
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000


theorem tensor : LeyTensor :=
  tensorDe centroUniforme partidaUniforme tramoMul tramoLado

theorem continuo : LeyContinuo :=
  continuoDe tensor indicesCuadradoBloque indicesRomboBloque indicesDiferenciaBloque indicesSumaBloque

theorem puente : LeyPuente := puenteDe continuo

theorem limites : LeyLimites := limitesDe puente

theorem fisicaSiete : LeyFisicaSiete := by
  intro X hx
  obtain ⟨P,_,_,hp,hn,_⟩ := limites
  obtain ⟨C,hc,hu⟩ := comparacionFisica hp hn
  exact puente hp hc (fun n h => ⟨(hx n h).1,(hu h (hx n h).1 (hx n h).2).2⟩)

theorem mismoTablero : LeyMismoTablero := by
  obtain ⟨P,Y,X,V,_,_,_,hv,_⟩ := discoTablero
  refine ⟨X,V,hv,fisicaSiete (fun n h => ⟨(hv n h).1,(hv n h).2.1⟩),?_⟩
  intro n hn
  obtain ⟨u,hu,_,_,_,_,hm,hd⟩ := arranqueFisico hv hn
  refine ⟨u,hu,hd,hm,?_⟩
  rw [←hm]
  exact ReinasEnergia.variacion _ u

theorem masPlanos {f g : ℕ → ℝ} (hf : plano2 f) (hg : plano2 g) :
    plano2 (fun n => f n + g n) := by
  obtain ⟨a,ha,_⟩ := hf
  obtain ⟨b,hb,_⟩ := hg
  apply planoDeDos (t:=a+b)
  rw [show (fun n => f n + g n - (a+b)) = (fun n => (f n-a)+(g n-b)) by funext;ring]
  exact sumarError ha hb

theorem delGrupo : LeyGrupo := by
  intro V h
  obtain ⟨a,b,c,d⟩ := h
  have hu : plano2 (grupo V) := by
    unfold grupo
    simp_rw [Fin.sum_univ_four]
    exact masPlanos (masPlanos (masPlanos a (masPlanos
      (masPlanos (masPlanos (b 0) (b 1)) (b 2)) (b 3))) c) d
  obtain ⟨t,_,ht⟩ := cortePlano hu
  exact ⟨hu,t,ht⟩

end
end ReinasLimites
