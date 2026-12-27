import ReinasTrayecto.NormalMeta

namespace ReinasTrayecto
open Finset ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem normal : LeyNormal := by
  intro n J X b ρ C c γ U hρ h π t ht a ha
  have hT : parada b n ≤ n := Nat.sub_le _ _
  have perfil (j : ℕ) (hj : j ≤ parada b n) (z : Posicion n) (hz : ParcialLegal π j z)
      (hf : ¬(para X b ρ).F π j z) : Perfil π j z (X.masas π j z) C c γ := by
    have hd : X.desvio π j z < ρ := lt_of_not_ge hf
    exact (h.interior π j hj z hz (by linarith only [hd,hρ])).1
  constructor
  · obtain ⟨hk,hl,hs,_⟩ := memTramo.mp ha
    unfold probRuta
    refine prod_nonneg fun j hj => ?_
    have hjk := mem_range.mp hj
    have hjT := hjk.trans_le (hk.trans ht)
    have hjn := hjT.trans_le hT
    have hp := perfil j hjT.le _ (vuelveLegal hl hjk.le) (hs j hjk)
    have hy : restringe π (j+1) a.2 ∈ sigueHijos π j (restringe π j a.2) :=
      mem_filter.mpr ⟨memPleno.mpr (vuelveLegal hl hjk), restringeDos π j.le_succ _⟩
    rw [camino, rutaPeso, leePeso, dif_pos hjn, elige, dif_pos hjn, restringeDos π j.le_succ]
    exact (hp.pos _ ((permiteViva π hjn _ _).mp (leeHijo hjn hy).1)).le
  · intro hlt
    apply conservaHijos (rutaPeso X π) ha
    intro z hz _ hf
    have htn := hlt.trans_le hT
    have hp := perfil t ht z hz hf
    have padre := padreReal (b:=0) htn.le hz (by simp) hp
    obtain ⟨j,e,hi,hi',he⟩ := rama π htn z (existeAtomo htn hp)
    let L := vivas π t z
    let q := etiquetaReal n L (X.masas π t z)
    rw [casillasHijos π t htn z hz, sum_image (inyectaColumna π t htn z).injOn]
    calc
      _ = ∑ k ∈ columnas π t htn z, q (e k) := by
        refine sum_congr rfl ?_
        intro k hk
        rw [rutaPeso, leeColumna π _ t htn z hz k hk, elige, dif_pos htn]
        exact corresponde (e:=e) (q:=X.masas π t z) htn (he k hk).2.1
      _ = ∑ i ∈ (columnas π t htn z).image e, q i := (sum_image hi).symm
      _ = 1 := by
        rw [hi']
        exact padre.eq j (mem_univ _)

end
end ReinasTrayecto
