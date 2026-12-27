import ReinasEnergia.MapaTramo

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia ReinasOperador Set MeasureTheory
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

theorem mapaIdent (l r : ℝ) : Lip l r 1 (fun y => y) := by
  intro a _ b _
  rw [one_mul]

theorem mapaConst (l r x : ℝ) : Lip l r 1 (fun _ => x) := by
  intro a _ b _
  rw [one_mul,sub_self,abs_zero]
  exact abs_nonneg _

theorem mapa : LeyMapa := by
  intro B P hp
  obtain ⟨R,hR,cR⟩ := mapaTramo (a:=0) (b:=1) hp
      (fun _ => 0) (fun _ => 1) (fun x _ => x) (fun _ y => y)
      continuous_const continuous_const continuous_fst continuous_snd
      (fun _ _ => zero_le_one) (fun _ h _ k => ⟨h,k⟩) (fun x => mapaConst 0 1 x) (fun _ => mapaIdent 0 1)
  obtain ⟨C,hC,cC⟩ := mapaTramo (a:=0) (b:=1) hp
      (fun _ => 0) (fun _ => 1) (fun _ x => x) (fun y _ => y)
      continuous_const continuous_const continuous_snd continuous_fst
      (fun _ _ => zero_le_one) (fun _ h _ k => ⟨k,h⟩) (fun _ => mapaIdent 0 1) (fun x => mapaConst 0 1 x)
  have hD : ∃ D, (∀ d ∈ Icc (-1:ℝ) 1, Area (max 0 (-d)) (min 1 (1-d))
      (fun y => campoM P (d+y) y) (D d)) ∧ ContinuousOn D (Icc (-1) 1) := by
    refine mapaTramo (a:=-1) (b:=1) hp (fun d => max 0 (-d)) (fun d => min 1 (1-d))
      (fun d y => d+y) (fun _ y => y) (continuous_const.max continuous_id.neg)
      (continuous_const.min (continuous_const.sub continuous_id))
      (continuous_fst.add continuous_snd) continuous_snd ?_ ?_ ?_ (fun _ => mapaIdent _ _)
    · intro x hx
      exact max_le (le_min zero_le_one (by linarith [hx.2]))
        (le_min (by linarith [hx.1]) (by linarith))
    · intro x hx y hy
      obtain ⟨a,b⟩ := max_le_iff.mp hy.1
      obtain ⟨c,d⟩ := le_min_iff.mp hy.2
      dsimp only
      exact ⟨⟨by linarith,by linarith⟩,a,c⟩
    · intro x a ha b hb
      rw [one_mul,show x+b-(x+a) = b-a by ring]
  have hA : ∃ A, (∀ q ∈ Icc (0:ℝ) 2, Area (max 0 (q-1)) (min 1 q)
      (fun y => campoM P (q-y) y) (A q)) ∧ ContinuousOn A (Icc 0 2) := by
    refine mapaTramo (a:=0) (b:=2) hp (fun q => max 0 (q-1)) (fun q => min 1 q)
      (fun q y => q-y) (fun _ y => y) (continuous_const.max (continuous_id.sub continuous_const))
      (continuous_const.min continuous_id)
      (continuous_fst.sub continuous_snd) continuous_snd ?_ ?_ ?_ (fun _ => mapaIdent _ _)
    · intro x hx
      exact max_le (le_min zero_le_one hx.1) (le_min (by linarith [hx.2]) (by linarith))
    · intro x hx y hy
      obtain ⟨a,b⟩ := max_le_iff.mp hy.1
      obtain ⟨c,d⟩ := le_min_iff.mp hy.2
      dsimp only
      exact ⟨⟨by linarith,by linarith⟩,a,c⟩
    · intro x a ha b hb
      rw [one_mul,show x-b-(x-a) = a-b by ring,abs_sub_comm]
  obtain ⟨D,eD,cD⟩ := hD
  obtain ⟨A,eA,cA⟩ := hA
  exact ⟨R,C,D,A,hR,hC,eD,eA,cR,cC,cD,cA⟩

end
end ReinasEnergia
