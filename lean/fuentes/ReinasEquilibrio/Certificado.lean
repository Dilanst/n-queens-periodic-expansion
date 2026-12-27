import ReinasEquilibrio.CertificadoMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

open Filter ReinasOperador ReinasL2

theorem unaTabla (n : ℕ) (hn : 128 ≤ n) : ∃! x : Tabla n, Exacta x ∧ x.r = x.c := by
  obtain ⟨x,hx,h⟩ := minimoSimetrico n hn
  have he := interior hueco hn hx
  exact ⟨x,⟨he,h⟩,fun y hy => unica (by omega) hy.1 he hy.2 h⟩

theorem nodosCerca {V W P : Perfil} {ε : ℝ} (hn : 0 < n)
    (hi : IgualesNodos n V W) (hh : CercaPerfil ε V P) : Ajuste n W P ε := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have hu (k : Fin (2*n)) : na n k ∈ Set.Icc (0:ℝ) 2 := by
    unfold na
    exact ⟨by positivity,(div_le_iff₀ pn).mpr (by exact_mod_cast k.isLt.le)⟩
  have hv (k : Fin (2*n)) : nd n k ∈ Set.Icc (-1:ℝ) 1 := by
    change na n k - 1 ∈ _
    exact ⟨by linarith [(hu k).1],by linarith [(hu k).2]⟩
  refine ⟨fun i => ?_,fun j => ?_,fun k => ?_,fun k => ?_⟩
  · rw [← hi.1 i]; exact hh.1 _ (marCentro i)
  · rw [← hi.2.1 j]; exact hh.2.1 _ (marCentro j)
  · rw [← hi.2.2.1 k]; exact hh.2.2.1 _ (hv k)
  · rw [← hi.2.2.2 k]; exact hh.2.2.2 _ (hu k)

theorem certificado : LeyCertificado := by
  obtain ⟨X,B,_,hx,U,l,P,hl,ht,hi,he,_,hp,heq⟩ := familia
  haveI : l.NeBot := hl
  refine ⟨X,B,P,hp,?_,heq,?_,?_,datosFisicos hp,margenesSegundo hp⟩
  · let i : Fin 128 := ⟨0,by decide⟩
    have h := ((hx 128 le_rfl).2.2.1.1.1 i).2
    simp only [tablaPerfil,pasoLee (by decide : 0 < (128:ℕ)) pasoMedio] at h
    exact lt_of_lt_of_le (Real.exp_pos _) h
  · intro n hn
    obtain ⟨h,hc,hb,hm⟩ := hx n hn
    exact ⟨h,hc,fun _ hy hq => unica (by omega) hy h hq hc,hb,hm⟩
  · intro ε hε N
    obtain ⟨n,hn,hg,hc⟩ := (((eventually_ge_atTop (max 128 N)).filter_mono ht).and
      (hi.and (he ε hε))).exists
    exact ⟨n,le_of_max_le_left hn,le_of_max_le_right hn,nodosCerca (by omega) hg hc⟩

end
end ReinasEquilibrio
