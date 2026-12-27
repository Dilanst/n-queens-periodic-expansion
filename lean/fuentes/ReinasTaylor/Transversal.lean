import ReinasTaylor.EnunciadosTransversal
import ReinasTaylor.Integrar
import ReinasTaylor.Variacion
import ReinasTaylor.Banda
import ReinasTaylor.Aplicacion

namespace ReinasTaylor
open Set Finset ReinasExistencia

theorem derivaIntegral : LeyDerivaIntegral := derivaCon intResta intPor intCota
theorem integral : LeyIntegral := integralCon derivaIntegral intCota intResta

theorem anchos : LeyAnchos := by
  intro K l r u v h x hx
  obtain ⟨h₀,h₁,_⟩ := h x hx
  unfold ancho
  rw [sum_range_sub (fun i => K.c i x), h₁, h₀]

theorem colapso : LeyColapso := by
  intro K g i x t h
  simp [tramo, ancho, h]

theorem margenFisico : LeyMargenFisico := by
  intro a b p B S δ f I s t σ u v g hd hm
  obtain ⟨hs,l,r,K,_,hB,hI,hδ,hf,hy⟩ := hm
  refine ⟨hs,l,r,integral hB hI,⟨inv_nonneg.mpr hd.le,?_⟩,hf,hy⟩
  intro x hx
  have h : δ ≤ I x + σ :=
    intOrden (intConstante δ) (intSuma (hI x hx) (intConstante σ)) (hδ x hx)
  exact ⟨hd.trans_le h, by simpa only [one_div] using one_div_le_one_div_of_le hd h⟩

theorem sistema : LeySistema := by
  intro p a b B S δ P I L h
  exact ⟨h.intervalo,h.cota,h.escala,inv_nonneg.mpr h.positivo.le,
    margenFisico h.positivo h.fila, margenFisico h.positivo h.columna,
    margenFisico h.positivo h.resta, margenFisico h.positivo h.suma⟩

theorem cotaSistema : LeyCotaSistema := by
  intro g p B S δ P I L h
  exact cotaFisica g (sistema h)

theorem expansionSistema : LeyExpansionSistema := by
  intro g P L h
  apply integrales
  intro p
  obtain ⟨B,S,δ,I,hI⟩ := h p
  exact ⟨B,S,δ⁻¹,I,sistema hI⟩

end ReinasTaylor
