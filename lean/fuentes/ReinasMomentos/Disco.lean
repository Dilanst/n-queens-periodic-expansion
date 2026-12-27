import ReinasMomentos.DiscoMeta
namespace ReinasMomentos
open ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem cambioLineas {x : Tabla n} (hn : 0 < n) (hx : Exacta x)
    (v : Indice n → ℝ) :
    let y := levanta x
    giroRaiz y v ∈ espacioNewton n ∧ mantieneLineas y (giroMasa y v) ∧
      SumasCero (fun i => Real.exp (y i) - masaNueva y (giroMasa y v) i) := by
  let y := levanta x
  have hp := gramResolvente hn y v
  refine ⟨(espacioNewton n).neg_mem hp.1, ?_, ?_⟩
  · intro a ha
    rw [← (raizTabla hx).2 a ha]
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr (hp.2 a ha).symm)
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [masaNueva,giroMasa,Pi.sub_apply,y]
    ring
  · have he : (fun i => Real.exp (y i) - masaNueva y (giroMasa y v) i) =
        (fun i => Real.exp (y i) * resolvente y v i - Real.exp (y i) * v i) := by
      funext i
      simp only [masaNueva,giroMasa,Pi.sub_apply]
      ring
    rw [he]
    exact sumasFirme hp

theorem recuperaGiros {x : Tabla n} {u r : Indice n → ℝ} (hn : 0 < n) (hx : Exacta x)
    (hu : u ∈ espacioNewton n) (hr : mantieneLineas (levanta x) r) :
    giroRaiz (levanta x) (r-u) = u ∧ giroMasa (levanta x) (r-u) = r := by
  let y := levanta x
  have hp : resolvente y (r-u) = -u := by
    refine (existeFirme hn (fun i => Real.exp_pos (y i))).unique
      (gramResolvente hn y (r-u)) ⟨(espacioNewton n).neg_mem hu,?_⟩
    intro a ha
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr (((raizTabla hx).2 a ha).trans (hr a ha).symm))
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [masaNueva,Pi.sub_apply,Pi.neg_apply,y]
    ring
  change -resolvente y (r-u) = u ∧ r-u-resolvente y (r-u) = r
  rw [hp,neg_neg,sub_neg_eq_add,sub_add_cancel]
  exact ⟨rfl,rfl⟩

theorem giroRecupera (y v : Indice n → ℝ) : giroMasa y v - giroRaiz y v = v := by
  simp [giroMasa,giroRaiz]

theorem pasoEquiv (y : Indice n → ℝ) (t : ℝ) (v : Indice n → ℝ) :
    pasoDisco y t v = v ↔
    ∀ i, masaNueva y (giroMasa y v) i * (1 - t * factorCelda i * masaNueva y (giroMasa y v) i)^3 =
      Real.exp (y i + giroRaiz y v i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  have h : giroMasa y v i - giroRaiz y v i = v i := congrFun (giroRecupera y v) i
  rw [← mul_right_inj' (Real.exp_pos (y i)).ne',Real.exp_add]
  rw [← sub_eq_zero,← sub_eq_zero (a:=masaNueva _ _ _ * _)]
  suffices Real.exp (y i) * pasoDisco y t v i - Real.exp (y i) * v i =
      -(masaNueva y (giroMasa y v) i * (1 - t * factorCelda i * masaNueva y (giroMasa y v) i)^3 -
        Real.exp (y i) * Real.exp (giroRaiz y v i)) by rw [this,neg_eq_zero]
  simp only [pasoDisco,pasoLocal,masaNueva,colaExp]
  rw [← h]
  ring

theorem cambioDisco : LeyCambioDisco := by
  intro n x hn hx y
  refine ⟨cambioLineas hn hx, ?_⟩
  intro t u r
  constructor
  · rintro ⟨hu,hr,he⟩
    obtain ⟨h₁,h₂⟩ := recuperaGiros hn hx hu hr
    refine ⟨r-u,⟨(pasoEquiv y t _).mpr ?_,h₁,h₂⟩,?_⟩
    · unfold y
      rwa [h₁,h₂]
    · rintro v ⟨_,h₃,h₄⟩
      exact (giroRecupera y v).symm.trans (by rw [h₃,h₄])
  · rintro ⟨v,⟨he,rfl,rfl⟩,_⟩
    have hv := cambioLineas hn hx v
    exact ⟨hv.1,hv.2.1,(pasoEquiv _ _ _).mp he⟩

end
end ReinasMomentos
