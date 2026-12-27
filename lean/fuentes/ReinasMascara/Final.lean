import ReinasMascara.FinalMeta
import ReinasMascara.Caso
namespace ReinasMascara
open ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}


theorem realiza {r s : ℕ} {a : Fin s → Finset (Fin r)}
    {I : Finset (Fin s)} {J : Finset (Fin r)} {x : ℝ}
    (h : esAccion a I J x) : esAccion a I J (elegida a I J) := by
  have he : ∃ y, esAccion a I J y := ⟨x,h⟩
  rw [elegida,dif_pos he]
  exact he.choose_spec

theorem epsilonUniforme : LeyEpsilon := by
  intro C b c γ hC hb hc hγ hγ1
  obtain ⟨K,N,hK,hN⟩ := ReinasMascara.uniforme (div_pos hC hb) hc hγ
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K)
  refine ⟨fun n => K/(n:ℝ),N+M,⟨K,0,hK.le,?_⟩,?_⟩
  · intro n _ hn
    rw [pow_one,abs_of_pos (by positivity : 0 < K/(n:ℝ))]
  intro n hn hn'
  have h0 : 0 ≤ K/(n:ℝ) := by positivity
  have h1 : K/(n:ℝ) ≤ 1/2 := by
    have hmn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  refine ⟨h0,h1,?_⟩
  intro m r s a q z O hr hp
  have hctrl := hN n (by omega) hn' hr (puente hn' hC hb hγ hγ1 hp)
  have ha : esAccion a univ univ (elegida a univ univ) := by
    obtain ⟨p,w,hw,hp',_⟩ := hctrl
    exact realiza (accionAnterior hw hp')
  refine ⟨hctrl,ha,?_⟩
  intro e h4
  obtain ⟨_,_,_,hB,_,hu⟩ := ReinasMascara.incremento hctrl (hp.pos e) h4
  have hB' := realiza hB
  have hj := hu _ _ ha hB'
  exact ⟨hB',hj,(pasoAtomo h0 h1 hj).2⟩

theorem entrada : LeyEntrada := by
  intro d J lam cara fuera σ h
  obtain ⟨η,C,A,c,d₀,E,L,V,M,β,ι,γ,N,he,hC,hA,hc,hd,hE,hL,hM,hβ,hι,hγ,hγ1,h⟩ := h
  obtain ⟨ε,R,_,hR⟩ := epsilonUniforme hM hβ hι hγ hγ1
  refine ⟨η,C,A,c,d₀,E,L,V,M,β,ι,γ,N+R,he,hC,hA,hc,hd,hE,hL,hM,hβ,hι,hγ,hγ1,?_⟩
  intro n hn hn'
  obtain ⟨hl,p,U,ha,hr⟩ := h n (by omega) hn'
  refine ⟨hl,p,U,?_,hr⟩
  intro π
  refine ⟨?_,(ha π).2⟩
  intro t ht ht' z hz hs hf
  obtain ⟨r,s,a,q,g,O,j,e,hr',hp,hA,hi,hi',he'⟩ := (ha π).1 t ht ht' z hz hs hf
  obtain ⟨_,hp',hc'⟩ := (hR n (by omega) hn').2.2 hr' hp
  refine ⟨r,s,a,q,g,O,j,e,hr',hp,hA.symm ▸ hp',hi,hi',?_⟩
  intro k hk
  obtain ⟨h4,hw,hu⟩ := he' k hk
  refine ⟨h4,hw,?_⟩
  rw [hu]
  exact (hc' (e k) h4).1

theorem limiteDesdePadres : LeyFinal := by
  intro d J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr h1 h2
  exact limiteMascara hJ (entrada hf) hi hd hr h1 h2

end
end ReinasMascara
