import ReinasFila.HijosMeta
import ReinasFila.Base

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem fibraOrden {n : ℕ} (X : Proceso n) (b ρ : ℝ) (t : ℕ) (v : Vista n) :
    fibraHC (tablero X b ρ) t v =
      (univ : Finset (OrdenFila n)).sigma (fun π =>
        (tramoReal π ((para X b ρ).F π) (t+1)).filter
          (fun y => vista π (prevReal π t y) = v)) := by
  ext ⟨π,y⟩
  rw [memFibra]
  change (⟨π,y⟩ ∈ (univ : Finset (OrdenFila n)).sigma
    (fun σ => tramoReal σ ((para X b ρ).F σ) (t+1)) ∧ vista π (prevReal π t y) = v) ↔ _
  simp only [mem_sigma,mem_filter,mem_univ,true_and]

theorem filtroHijos {n : ℕ} (π : OrdenFila n) (F : Freno n) (t : ℕ) (v : Vista n)
    (h : vista π v.1 = v) :
    (tramoReal π F (t+1)).filter (fun y => vista π (prevReal π t y) = v) =
      hijosReales π F t v.1 := by
  ext y
  rw [hijosReales,mem_filter,mem_filter]
  exact and_congr_right fun _ => ⟨fun h' => congrArg Prod.fst h',
    fun h' => (congrArg (vista π) h').trans h⟩

/-- En cada orden, los hijos de un padre activo son exactamente las
inserciones legales. El peso de la ruta anterior conserva todos sus factores. -/
theorem desintegra : LeyDesintegra := by
  intro n J t D X b ρ C c γ U hd hr hz ht hn v hv ha f
  let L := tablero X b ρ
  have pago (π : OrdenFila n) (s : ℕ) (hs : s ≤ parada b n)
      (y : Historia n) (hy : y ∈ tramoReal π ((para X b ρ).F π) s) :
      (L.peso ⟨π,y⟩ : ℝ) = probRuta π (rutaPeso X π) y / Fintype.card (OrdenFila n) := by
    change (((probRuta π (rutaPeso X π) y).toNNReal /
      (Fintype.card (OrdenFila n) : ℝ≥0) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_div,NNReal.coe_natCast,
      Real.coe_toNNReal _ (ReinasTrayecto.normal hr hz π s hs y hy).1]
  rw [carga,fibraOrden,sum_sigma]
  refine sum_congr rfl ?_
  intro π _
  let F := (para X b ρ).F π
  have hp := (ReinasPaso.salida π F t).2.2.1 t
  change (∑ y ∈ (tramoReal π F (t+1)).filter (fun y => vista π (prevReal π t y) = v),
    (L.peso ⟨π,y⟩ : ℝ) * f (vista π y)) = _
  rw [origenFila]
  by_cases h : v.1 ∈ tramoReal π F t ∧ vista π v.1 = v
  · rw [if_pos h]
    have he := filtroHijos π F t v h.2
    have hf : ¬ F v.1.1 v.1.2 := by
      have hg := (congrArg (radioVista D) h.2).trans_lt ha
      rw [leyRadioVista,← hd] at hg
      exact not_le_of_gt hg
    have hb := ((bifurca π F t v.1 h.1).2 hf).2
    have hl := (memTramo.mp h.1).2.1
    rw [hv] at hl
    have inj : Function.Injective (fun z : Posicion n => (t+1,z)) :=
      fun _ _ eq => congrArg Prod.snd eq
    rw [he,hb,sum_image inj.injOn,casillasHijos π t hn v.1.2 hl,
      sum_image (inyectaColumna π t hn v.1.2).injOn,fila,mul_sum]
    have cols : columnas π t hn v.1.2 = columnasDe π t v.1.2 (π ⟨t,hn⟩) := rfl
    refine sum_congr cols ?_
    intro k hk
    have hy : coloca π t hn v.1.2 k ∈ sigueHijos π t v.1.2 := by
      rw [casillasHijos π t hn v.1.2 hl]
      exact mem_image_of_mem _ hk
    have hc : (t+1,coloca π t hn v.1.2 k) ∈ hijosReales π F t v.1 := by
      rw [hb]
      exact mem_image_of_mem _ hy
    rw [leyInserta π hn v.1.2 k,pago π (t+1) ht _ (mem_filter.mp hc).1,pago π t ht.le v.1 h.1,
      probRutaHijo (rutaPeso X π) hv hy]
    have pq : rutaPeso X π t (coloca π t hn v.1.2 k) =
        X.masas π t v.1.2 (cuatro (π ⟨t,hn⟩) k) := by
      rw [rutaPeso,leeColumna π _ t hn v.1.2 hl k hk,elige,dif_pos hn]
    rw [pq]
    ring
  · rw [if_neg h,zero_mul]
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨hy,eq⟩ := mem_filter.mp hy
    have he : prevReal π t y = v.1 := congrArg Prod.fst eq
    exact (h ⟨he ▸ hp y hy,by rw [← he]; exact eq⟩).elim

end
end ReinasFila
