import ReinasFibras.Hoja

namespace ReinasFibras.Hoja
open Finset ReinasComponentes.Llegada ReinasExtraccion ReinasFirmada.Fases
open ReinasDiscos.Ancla (Clase modo trazaModos totalModos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {s j : ℕ} {U : Finset (Fin s × Fin s)} {e : Fin s × Fin s}
  {D : Fin s → Fin s → ℝ} {C ρ : ℝ}

def nivel (s j : ℕ) := (parciales s).filter (fun U => U.card = j)

def libres (U : Finset (Fin s × Fin s)) :=
  (U.image Prod.fst)ᶜ ×ˢ (U.image Prod.snd)ᶜ

def ocupadas (U : Finset (Fin s × Fin s)) :=
  U.image Prod.fst ×ˢ U.image Prod.snd

def aporte (D : Fin s → Fin s → ℝ) (X : ℝ) (U : Finset (Fin s × Fin s)) :=
  X^U.card * ∏ e ∈ U, centrada D e

def grado (D : Fin s → Fin s → ℝ) (X : ℝ) (j : ℕ) : ℝ :=
  ∑ U ∈ nivel s j, aporte D X U

theorem gradoReal (D : Fin s → Fin s → ℝ) (X : ℝ) (j : ℕ) :
    coeficiente D X j = (grado D X j : ℂ) := by
  unfold coeficiente grado nivel aporte
  rw [sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : U.card = j
  · rw [if_pos h,if_pos h,Complex.ofReal_mul,Complex.ofReal_pow]
  · rw [if_neg h,if_neg h,Complex.ofReal_zero]

theorem enNivel : U ∈ nivel s j ↔ ejesLibres U ∧ U.card = j := by
  simp only [nivel,parciales,mem_filter,mem_powerset,subset_univ,true_and]

theorem aLibres (hu : U ∈ nivel s (j+1)) (he : e ∈ U) :
    U.erase e ∈ nivel s j ∧ e ∈ libres (U.erase e) := by
  obtain ⟨⟨hf,hc⟩,hj⟩ := enNivel.mp hu
  have hsub : (↑(U.erase e) : Set (Fin s × Fin s)) ⊆ ↑U :=
    fun _ h => (mem_erase.mp h).2
  refine ⟨enNivel.mpr ⟨⟨hf.mono hsub,hc.mono hsub⟩,?_⟩,
    mem_product.mpr ⟨mem_compl.mpr ?_,mem_compl.mpr ?_⟩⟩
  · rw [card_erase_of_mem he,hj,Nat.add_sub_cancel]
  · intro h
    obtain ⟨p,hp,h⟩ := mem_image.mp h
    exact (mem_erase.mp hp).1 (hf (mem_erase.mp hp).2 he h)
  · intro h
    obtain ⟨p,hp,h⟩ := mem_image.mp h
    exact (mem_erase.mp hp).1 (hc (mem_erase.mp hp).2 he h)

theorem deLibres (hu : U ∈ nivel s j) (he : e ∈ libres U) :
    e ∉ U ∧ insert e U ∈ nivel s (j+1) := by
  obtain ⟨⟨hf,hc⟩,hj⟩ := enNivel.mp hu
  obtain ⟨hf',hc'⟩ := mem_product.mp he
  have hx (p) (hp : p ∈ U) : p.1 ≠ e.1 :=
    fun h => mem_compl.mp hf' (mem_image.mpr ⟨p,hp,h⟩)
  have hy (p) (hp : p ∈ U) : p.2 ≠ e.2 :=
    fun h => mem_compl.mp hc' (mem_image.mpr ⟨p,hp,h⟩)
  have hn : e ∉ U := fun h => hx _ h rfl
  refine ⟨hn,enNivel.mpr ⟨⟨?_,?_⟩,by rw [card_insert_of_not_mem hn,hj]⟩⟩
  · intro p hp q hq h
    rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
    · rfl
    · exact (hx _ hq' h.symm).elim
    · exact (hx _ hp' h).elim
    · exact hf hp' hq' h
  · intro p hp q hq h
    rcases mem_insert.mp hp with rfl | hp' <;> rcases mem_insert.mp hq with rfl | hq'
    · rfl
    · exact (hy _ hq' h.symm).elim
    · exact (hy _ hp' h).elim
    · exact hc hp' hq' h

/-- La marca de la torre que se borra conserva su multiplicidad exacta. -/
theorem marca (s j : ℕ) (f : Finset (Fin s × Fin s) → ℝ) :
    ∑ V ∈ nivel s (j+1), ∑ _e ∈ V, f V =
      ∑ U ∈ nivel s j, ∑ e ∈ libres U, f (insert e U) := by
  rw [sum_sigma' (σ:=fun _ => Fin s × Fin s) (nivel s (j+1)) (fun V => V) (fun V _ => f V),
    sum_sigma' (σ:=fun _ => Fin s × Fin s) (nivel s j) libres (fun U e => f (insert e U))]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨V,e⟩ h
    obtain ⟨hv,he⟩ := mem_sigma.mp h
    exact mem_sigma.mpr (aLibres hv he)
  · rintro ⟨U,e⟩ h
    obtain ⟨hu,he⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨(deLibres hu he).2,mem_insert_self _ _⟩
  · rintro ⟨V,e⟩ h
    have he : e ∈ V := (mem_sigma.mp h).2
    simp only [insert_erase he]
  · rintro ⟨U,e⟩ h
    obtain ⟨hu,he⟩ := mem_sigma.mp h
    have hn : e ∉ U := (deLibres hu he).1
    simp only [erase_insert hn]
  · rintro ⟨V,e⟩ h
    have he : e ∈ V := (mem_sigma.mp h).2
    simp only [insert_erase he]

/-- Dos usos de los márgenes sustituyen el rectángulo libre por el
    ocupado. Cada uno de los dos complementos cambia el signo. -/
theorem refleja (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (U : Finset (Fin s × Fin s)) :
    ∑ e ∈ libres U, centrada D e = ∑ e ∈ ocupadas U, centrada D e := by
  have hn : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  let I := U.image Prod.fst
  let T := U.image Prod.snd
  have hi (i : Fin s) : ∑ j ∈ Tᶜ, centrada D (i,j) = -∑ j ∈ T, centrada D (i,j) := by
    have h := sum_add_sum_compl T (fun j => centrada D (i,j))
    have hz : ∑ j, centrada D (i,j) = 0 := by
      simp only [centrada,sum_sub_distrib,hf,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_inv_cancel₀ hn,sub_self]
    rw [hz] at h
    linarith only [h]
  have hj (j : Fin s) : ∑ i ∈ Iᶜ, centrada D (i,j) = -∑ i ∈ I, centrada D (i,j) := by
    have h := sum_add_sum_compl I (fun i => centrada D (i,j))
    have hz : ∑ i, centrada D (i,j) = 0 := by
      simp only [centrada,sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_inv_cancel₀ hn,sub_self]
    rw [hz] at h
    linarith only [h]
  change (∑ e ∈ Iᶜ ×ˢ Tᶜ, centrada D e) = ∑ e ∈ I ×ˢ T, centrada D e
  rw [sum_product,sum_product]
  simp_rw [hi,sum_neg_distrib]
  rw [sum_comm (s:=Iᶜ),sum_comm (s:=I)]
  simp only [hj,sum_neg_distrib,neg_neg]

def cruce (D : Fin s → Fin s → ℝ) (X : ℝ) (j : ℕ) : ℝ :=
  ∑ U ∈ nivel s j, aporte D X U * ∑ e ∈ ocupadas U, centrada D e

theorem recurrencia (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (X : ℝ) (j : ℕ) :
    ((j:ℝ)+1)*grado D X (j+1) = X * cruce D X j := by
  calc
    _ = ∑ V ∈ nivel s (j+1), ∑ _e ∈ V, aporte D X V := by
      rw [grado,mul_sum]
      refine sum_congr rfl fun V hv => ?_
      rw [sum_const,nsmul_eq_mul,(enNivel.mp hv).2,Nat.cast_add,Nat.cast_one]
    _ = _ := by
      rw [marca,cruce,mul_sum]
      refine sum_congr rfl fun U hu => ?_
      rw [← refleja hs hf hc U,mul_sum,mul_sum]
      refine sum_congr rfl fun e he => ?_
      have hn := (deLibres hu he).1
      rw [aporte,aporte,card_insert_of_not_mem hn,prod_insert hn,pow_succ]
      ring

theorem nivelCero (s : ℕ) : nivel s 0 = {∅} := by
  ext U
  rw [enNivel,card_eq_zero,mem_singleton]
  exact ⟨And.right,fun h => ⟨by simp [h,ejesLibres],h⟩⟩

theorem nivelUno (s : ℕ) : nivel s 1 =
    (univ : Finset (Fin s × Fin s)).image (fun e => {e}) := by
  ext U
  rw [enNivel,mem_image]
  constructor
  · intro h
    obtain ⟨e,rfl⟩ := card_eq_one.mp h.2
    exact ⟨e,mem_univ _,rfl⟩
  · rintro ⟨e,_,rfl⟩
    simp [ejesLibres]

theorem lineal (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (X : ℝ) : coeficiente D X 1 = 0 := by
  have h : grado D X 1 = 0 := by
    simpa [cruce,nivelCero,ocupadas] using recurrencia hs hf hc X 0
  rw [gradoReal,h,Complex.ofReal_zero]

theorem segundo (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (X : ℝ) : grado D X 2 = X^2 / 2 * ∑ i, modo D i := by
  have h := recurrencia hs hf hc X 1
  have hi : Function.Injective (fun e : Fin s × Fin s => ({e} : Finset _)) :=
    fun _ _ h => singleton_inj.mp h
  have hu (e : Fin s × Fin s) :
      aporte D X {e} * (∑ p ∈ ocupadas {e}, centrada D p) = X * (centrada D e)^2 := by
    rw [ocupadas,sum_product]
    simp [aporte]
    ring
  rw [cruce,nivelUno,sum_image hi.injOn] at h
  simp only [hu] at h
  rw [← mul_sum,Fintype.sum_prod_type] at h
  rw [trazaModos,sum_comm]
  norm_num at h
  linarith only [h]

theorem cotaSegundo (hd : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (X : ℝ) :
    ‖coeficiente D X 2‖ ≤ X^2 / 2 * C^2 := by
  have hn : 0 ≤ ∑ i, modo D i := by
    rw [trazaModos]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [gradoReal,Complex.norm_real,Real.norm_eq_abs,segundo hd.tam hf hc,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (totalModos hd) (by positivity)

theorem tresPrimeros (hd : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (X : ℝ) :
    (∑ j ∈ range 3, ‖coeficiente D X j‖^2) ≤ 1 + (X^2 / 2 * C^2)^2 := by
  have h0 : coeficiente D X 0 = 1 := by
    rw [gradoReal,grado,nivelCero,sum_singleton]
    simp [aporte]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (cotaSegundo hd hf hc X) 2
  simpa [sum_range_succ,h0,lineal hd.tam hf hc] using
    (add_le_add_right h2 (1:ℝ))

def intermedios (D : Fin s → Fin s → ℝ) (C ρ Y X : ℝ) : ℝ :=
  ∑ j ∈ ((range (s+1)).filter (bajo s C ρ Y X)).filter (fun j => 2 < j),
    (X*cruce D X (j-1)/(j:ℝ))^2

/-- Queda una suma de cruces ocupados con 3 ≤ j y j ≤ constante·√s.
    Se mantienen juntos los emparejamientos de cada grado. -/
theorem cotaPrefijo (hd : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (Y X : ℝ) :
    prefijo D C ρ Y X ≤ 1 + (X^2/2*C^2)^2 + intermedios D C ρ Y X := by
  let S := (range (s+1)).filter (bajo s C ρ Y X)
  have hS : S.filter (fun j => ¬ 2 < j) ⊆ range 3 := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hj).2))
  rw [prefijo,← sum_filter_add_sum_filter_not S (fun j => 2 < j),add_comm]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    (tresPrimeros hd hf hc X)) (le_of_eq ?_)
  unfold intermedios
  refine sum_congr rfl fun j hj => ?_
  have hj' : 2 < j := (mem_filter.mp hj).2
  have hpos : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hr := recurrencia hd.tam hf hc X (j-1)
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel (by omega : 1 ≤ j)] at hr
  have he : grado D X j = X * cruce D X (j-1) / j :=
    (eq_div_iff hpos.ne').mpr ((mul_comm _ _).trans hr)
  rw [gradoReal,Complex.norm_real,Real.norm_eq_abs,sq_abs,he]

end
end ReinasFibras.Hoja
