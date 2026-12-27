import ReinasEnergia.CriterioMetaV2
import ReinasEnergia.Interpolar
import ReinasEnergia.Limite
import ReinasEnergia.Energia
import ReinasEnergia.Segundo
import ReinasEnergia.StirlingPi
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas
set_option maxHeartbeats 900000

theorem creceCota {l r b B : ℝ} {f : ℝ → ℝ} (h : Cero l r b f) (hle : b ≤ B) :
    Cero l r B f :=
  ⟨h.1.trans hle,fun x hx => (h.2.1 _ hx).trans hle,
    fun x hx y hy => (h.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

theorem cotaCompartida {P : Perfil} (hp : Fisico P) : ∃ B : ℝ, ControlPerfil B P := by
  obtain ⟨r,hr⟩ := hp.r
  obtain ⟨c,hc⟩ := hp.c
  obtain ⟨d,hd⟩ := hp.d
  obtain ⟨a,ha⟩ := hp.s
  refine ⟨r+c+d+a,creceCota hr ?_,creceCota hc ?_,creceCota hd ?_,creceCota ha ?_⟩
  all_goals linarith only [hr.1,hc.1,hd.1,ha.1]

theorem debil {P : Perfil} (hp : Fisico P) : PositivoDebil P := by
  obtain ⟨⟨r,hr,er⟩,⟨c,hc,ec⟩,⟨d,hd,ed⟩,⟨a,ha,ea⟩⟩ := bandasPos hp
  exact ⟨fun t ht => hr.le.trans (er t ht), fun t ht => hc.le.trans (ec t ht),
    fun t ht => hd.le.trans (ed t ht), fun t ht => ha.le.trans (ea t ht)⟩

theorem criterio : LeyCriterio := by
  constructor
  · rintro ⟨P,hp⟩
    obtain ⟨B,hB⟩ := cotaCompartida hp
    refine ⟨fun _ => P, B, Eventually.of_forall (fun _ => ⟨hB,debil hp⟩),?_⟩
    intro ε he
    obtain ⟨N,hN⟩ := margenes hp ε he
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hn'
    exact hN n hn hn'
  · rintro ⟨U,B,hu⟩
    obtain ⟨_,P,_,_,_,_,hp⟩ := limiteFisico hu
    exact ⟨P,hp⟩

theorem criterioNodos : LeyCriterioNodos := by
  constructor
  · intro h
    obtain ⟨U,B,hu⟩ := criterio.mp h
    exact ⟨U,B,restringir hu⟩
  · rintro ⟨U,B,hu⟩
    obtain ⟨V,hv,_⟩ := interpolar hu
    exact criterio.mpr ⟨V,B,hv⟩

theorem monoMargenes {n : ℕ} {P : Perfil} {ε η : ℝ} (h : Margenes n P ε) (hle : ε ≤ η) :
    Margenes n P η :=
  ⟨fun i => (h.1 i).trans hle,fun j => (h.2.1 j).trans hle,
    fun k => (h.2.2.1 k).trans hle,fun k => (h.2.2.2 k).trans hle⟩

theorem criterioFuerte : LeyCriterioFuerte := by
  constructor
  · rintro ⟨P,hp⟩
    obtain ⟨B,hr,hc,hd,ha⟩ := cotaCompartida hp
    obtain ⟨sr,sc,sd,sa⟩ := debil hp
    obtain ⟨K,hk,hK⟩ := margenesSegundo hp
    refine ⟨fun _ => P, max B K, hk.trans (le_max_right _ _), ?_⟩
    intro n hn
    have hh (k : Fin (2*n)) : na n k ∈ Icc (0:ℝ) 2 := by
      have hn' : (0:ℝ) < n := by positivity
      unfold na
      exact ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
    have hh' (k : Fin (2*n)) : nd n k ∈ Icc (-1:ℝ) 1 := by
      change na n k - 1 ∈ _
      exact ⟨by linarith [(hh k).1],by linarith [(hh k).2]⟩
    have hle := le_max_left B K
    exact ⟨⟨restringirCampo (creceCota hr hle) sr marCentro,
      restringirCampo (creceCota hc hle) sc marCentro,
      restringirCampo (creceCota hd hle) sd hh',restringirCampo (creceCota ha hle) sa hh⟩,
      monoMargenes (hK n hn) (div_le_div_of_nonneg_right (le_max_right B K) (sq_nonneg _))⟩
  · rintro ⟨U,B,_,hu⟩
    apply criterioNodos.mpr
    refine ⟨U,B,(eventually_gt_atTop (0:ℕ)).mono fun n hn => (hu n hn).1,?_⟩
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (B/ε)
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn h
    apply monoMargenes (hu n h).2
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm]
    exact (div_le_iff₀ he).mp (hN.le.trans ((show (N:ℝ) ≤ n by exact_mod_cast hn).trans
      (by nlinarith)))

theorem cierreReducido : LeyCierreReducido := by
  intro D P₀ det ℓ a B T h hp hr ha hg
  obtain ⟨P,hf⟩ := criterioNodos.mpr h
  obtain ⟨δ,hd,hu,he⟩ := datosFisicos hf
  exact ReinasOperador.cierre P D P₀ det principalExacto coefStirling ℓ a B T hf hp hr
    stirlingPi ha (hg P hf δ hd hu he)


end
end ReinasEnergia
