import ReinasMascara.PuenteMetaV2
import ReinasMascara.Axial
import ReinasMascara.Geometria
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {m r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
  {F G : Fin m → Fin r} {O : Finset (Fin r)} {π : Fin s → Option (Fin m × Fin m)}

theorem sumaActiva (T : Finset (Fin r)) (f : Fin r → ℝ)
    (h : ∀ j ∉ T, f j = 0) : (∑ j, f j) = ∑ j ∈ T, f j :=
  (sum_subset (subset_univ T) (fun j _ hj => h j hj)).symm

theorem agrupaEjes (hi : Function.Injective F) (hj : Function.Injective G)
    (hfg : Disjoint (univ.image F) (univ.image G))
    (hs : Oᶜ = univ.image F ∪ univ.image G) (f : Fin r → ℝ)
    (h : ∀ j ∈ O, f j = 0) :
    (∑ j, f j) = (∑ i, f (F i)) + ∑ i, f (G i) := by
  rw [sumaActiva Oᶜ f (fun j hj' => h j (by simpa using hj')),hs,
      sum_union hfg,sum_image hi.injOn,sum_image hj.injOn]

theorem sumaPesos (f : Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, axialDe q π i j * f i j) =
      ∑ t, q t * (match π t with
        | none => 0
        | some (u,w) => f u w) := by
  simp only [axialDe,sum_mul]
  rw [show (∑ i, ∑ j, ∑ t, (if π t = some (i,j) then q t else 0) * f i j) =
          ∑ t, ∑ i, ∑ j, (if π t = some (i,j) then q t else 0) * f i j from by
      rw [sum_comm (s := (univ : Finset (Fin s)))]
      exact sum_congr rfl fun _ _ => sum_comm]
  refine sum_congr rfl fun t _ => ?_
  cases π t with
  | none => simp
  | some p =>
    rcases p with ⟨u,w⟩
    simp [ite_mul, ite_and]

theorem margenesAxiales (hp : ∀ t, 0 < q t) (he : equilibrioEn a univ q univ)
    (hi : Function.Injective F) (hj : Function.Injective G) (hd : ∀ i j, F i ≠ G j)
    (hf : ∀ i, F i ∈ Oᶜ) (hg : ∀ j, G j ∈ Oᶜ)
    (ht : ∀ t, a t ∩ Oᶜ = match π t with
      | none => ∅
      | some (i,j) => {F i,G j}) :
    bistocastica (axialDe q π) := by
  refine ⟨fun i j => sum_nonneg (fun t _ => ite_nonneg (hp t).le le_rfl),?_,?_⟩
  · intro i
    rw [show (∑ j, axialDe q π i j) = ∑ t, if F i ∈ a t then q t else 0 from ?_,
      ←sum_filter,he (F i) (mem_univ _)]
    unfold axialDe
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [show F i ∈ a t ↔ F i ∈ a t ∩ Oᶜ by simp [hf i],ht t]
    cases π t with
    | none => simp
    | some p =>
      rcases p with ⟨u,w⟩
      simp [hd,hi.eq_iff,ite_and,show i = u ↔ u = i from eq_comm]
  · intro j
    rw [show (∑ i, axialDe q π i j) = ∑ t, if G j ∈ a t then q t else 0 from ?_,
      ←sum_filter,he (G j) (mem_univ _)]
    unfold axialDe
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [show G j ∈ a t ↔ G j ∈ a t ∩ Oᶜ by simp [hg j],ht t]
    cases π t with
    | none => simp
    | some p =>
      rcases p with ⟨u,w⟩
      have hn := (hd u j).symm
      simp [hn,hj.eq_iff,show ∀ i, (u = i ∧ w = j) ↔ (w = j ∧ u = i) from fun i => and_comm,ite_and,show j = w ↔ w = j from eq_comm]

theorem recorta (I : Finset (Fin r)) (v : Fin r → ℝ) (t : Fin s) :
    lectura a (parte I v) t = ∑ j ∈ a t ∩ I, v j := by
  have e : a t ∩ I = (a t).filter (fun j => j ∈ I) := by ext; simp
  rw [e,sum_filter]; rfl

theorem energiaAxial (hd : ∀ i j, F i ≠ G j)
    (ht : ∀ t, a t ∩ Oᶜ = match π t with
      | none => ∅
      | some (i,j) => {F i,G j}) (v : Fin r → ℝ) :
    (∑ i, ∑ j, axialDe q π i j * (v (F i) + v (G j))^2) =
      energia a univ q (parte Oᶜ v) := by
  rw [sumaPesos (fun i j => (v (F i) + v (G j))^2)]
  refine sum_congr rfl fun t _ => ?_
  rw [recorta,ht t]
  cases π t with
  | none => simp
  | some p => rcases p with ⟨u,w⟩; simp [hd]

theorem puente : LeyPuente := by
  intro m n r s a q z O C b c γ hn hC hb hγ hγ1 h
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' := (mul_pos hb hn').trans_le h.tam
  have hm : 0 < m := by exact_mod_cast hm'
  obtain ⟨L,hL,hA,hU⟩ := h.lineas
  obtain ⟨F,G,π,hi,hj,hfg,hs,hf,hg,hz,ht,hsig⟩ := h.ejes
  have hf' (i) : F i ∈ Oᶜ := by rw [hs]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hg' (i) : G i ∈ Oᶜ := by rw [hs]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hd (i j) : F i ≠ G j := fun e =>
    disjoint_left.mp hfg (mem_image_of_mem F (mem_univ i)) (e.symm ▸ mem_image_of_mem G (mem_univ j))
  refine ⟨h.aridad,choquesMascara hL hA hU,?_,?_,h.pos,h.eq,?_,h.vac,?_,h.bethe⟩
  · intro t
    have hz' : parte Oᶜ z = z := by
      funext j
      by_cases hj' : j ∈ O <;> simp [parte,hj',show j ∈ O → z j = 0 from hz j]
    calc
      lectura a z t = lectura a (parte Oᶜ z) t := by rw [hz']
      _ = 0 := by
        rw [recorta,ht t]
        cases π t with
        | none => simp
        | some p => rcases p with ⟨u,w⟩; simp [hd,hf,hg]
  · rw [agrupaEjes hi hj hfg hs z hz]; simp [hf,hg]
  · intro t h4
    rw [div_div]
    exact (h.dif t h4).trans (div_le_div_of_nonneg_left hC.le (mul_pos hb hn') h.tam)
  · intro v hv
    have hv' := hv.2
    rw [agrupaEjes hi hj hfg hs (fun j => z j*v j)
      (fun j hjo => by simp [hz j hjo])] at hv'
    simp only [hf,hg,one_mul,neg_mul,sum_neg_distrib] at hv'
    have hxy : (∑ i, v (F i)) = ∑ j, v (G j) := by linarith
    have hs2 := gapAxial hm hγ hγ1 (margenesAxiales h.pos h.eq hi hj hd hf' hg' ht) hsig
      (fun i => v (F i)) (fun j => v (G j)) hxy
    rw [energiaAxial hd ht v] at hs2
    rw [agrupaEjes hi hj hfg hs (fun j => (parte Oᶜ v j)^2)
      (fun j hjo => by simp [parte,hjo])]
    simpa only [parte,if_pos (hf' _),if_pos (hg' _)] using hs2

end
end ReinasMascara
