import ReinasRecorte
import Mathlib.Logic.Equiv.Fintype

namespace ReinasExtraccion
open Finset ReinasRecorte ReinasOperador ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {s : ℕ}

/-- Etiquetas vivas tras prescribir las filas S. Las columnas vivas son
las imágenes por τ. El orden de éstas no interviene en el peso. -/
def libres (S : Finset (Fin s)) : Fin (s-S.card) ≃ ↥(Sᶜ) :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥(Sᶜ) = s-S.card by
    simp [Finset.card_compl])).symm

def completa (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s))
    (ρ : Equiv.Perm (Fin (s-S.card))) : Equiv.Perm (Fin s) :=
  τ * Equiv.Perm.ofSubtype ((libres S).permCongr ρ)

theorem completa_en (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s))
    (ρ : Equiv.Perm (Fin (s-S.card))) (i : Fin s) (hi : i ∈ S) :
    completa S τ ρ i = τ i := by
  rw [completa,Equiv.Perm.mul_apply,Equiv.Perm.ofSubtype_apply_of_not_mem _ (by
    simpa using hi : i ∉ Sᶜ)]

theorem completa_libre (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s))
    (ρ : Equiv.Perm (Fin (s-S.card))) (i : Fin (s-S.card)) :
    completa S τ ρ (libres S i) = τ (libres S (ρ i)) := by
  simp [completa]

theorem completa_inyectiva (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s)) :
    Function.Injective (completa S τ) := by
  intro ρ ρ' he
  exact (libres S).permCongr.injective
    (Equiv.Perm.ofSubtype_injective (mul_left_cancel he))

theorem completa_sobre (S : Finset (Fin s)) (τ σ : Equiv.Perm (Fin s))
    (hf : ∀ i ∈ S, σ i = τ i) :
    ∃ ρ, completa S τ ρ = σ := by
  let p := τ⁻¹ * σ
  have hp (i : Fin s) (hi : i ∈ S) : p i = i := by
    simp [p,hf i hi]
  have hm (i : Fin s) : i ∈ Sᶜ ↔ p i ∈ Sᶜ := by
    rw [mem_compl,mem_compl]
    apply not_congr
    refine ⟨fun h => (hp i h).symm ▸ h,?_⟩
    intro h
    have he := p.injective (hp (p i) h)
    rwa [he] at h
  have hn (i : Fin s) (hi : p i ≠ i) : i ∈ Sᶜ :=
    mem_compl.mpr (fun h => hi (hp i h))
  let x := p.subtypePerm hm
  refine ⟨(libres S).permCongr.symm x,?_⟩
  rw [completa,Equiv.apply_symm_apply]
  dsimp only [x]
  rw [Equiv.Perm.ofSubtype_subtypePerm hm hn]
  exact mul_inv_cancel_left _ _

/-- Biyectividad en forma de cambio de variable para cualquier peso. -/
theorem sumaPrescrita {K : Type} [AddCommMonoid K] (S : Finset (Fin s))
    (τ : Equiv.Perm (Fin s)) (F : Equiv.Perm (Fin s) → K) :
    (∑ σ : Equiv.Perm (Fin s), if ∀ i ∈ S, σ i = τ i then F σ else 0) =
      ∑ ρ : Equiv.Perm (Fin (s-S.card)), F (completa S τ ρ) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun ρ _ => completa S τ ρ) ?_ ?_ ?_ ?_
  · intro ρ _
    exact mem_filter.mpr ⟨mem_univ _,completa_en S τ ρ⟩
  · intro ρ _ ρ' _ he
    exact completa_inyectiva S τ he
  · intro σ hσ
    obtain ⟨ρ,hρ⟩ := completa_sobre S τ σ (mem_filter.mp hσ).2
    exact ⟨ρ,mem_univ _,hρ⟩
  · intros; rfl

def menor (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s))
    (D : Fin s → Fin s → ℝ) (i j : Fin (s-S.card)) : ℝ :=
  D (libres S i) (τ (libres S j))

/-- No requiere que D sea positiva, ni que su permanente sea distinta de cero. -/
theorem sumaMenor (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s))
    (D : Fin s → Fin s → ℝ) :
    (∑ σ : Equiv.Perm (Fin s), if ∀ i ∈ S, σ i = τ i then
      ∏ i : Fin s, D i (σ i) else 0) =
      (∏ i ∈ S, D i (τ i)) * perHoja (menor S τ D) := by
  rw [sumaPrescrita S τ (fun σ => ∏ i : Fin s, D i (σ i)),perHoja,mul_sum]
  apply sum_congr rfl
  intro ρ _
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [completa_en S τ ρ i hi]
  · rw [prod_subtype Sᶜ (p:=fun x => x ∈ Sᶜ) (fun _ => Iff.rfl)]
    symm
    apply Fintype.prod_equiv (libres S)
    intro i
    rw [completa_libre]
    rfl

theorem sumaUniforme (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s)) (d : ℝ) :
    (∑ σ : Equiv.Perm (Fin s), if ∀ i ∈ S, σ i = τ i then
      ∏ _i : Fin s, d else 0) = ((s-S.card).factorial:ℝ) * d^s := by
  rw [sumaPrescrita S τ (fun _ => ∏ _i : Fin s, d)]
  simp [Fintype.card_perm]

theorem uniformeFondo (S : Finset (Fin s)) (τ : Equiv.Perm (Fin s)) :
    (∑ σ : Equiv.Perm (Fin s), if ∀ i ∈ S, σ i = τ i then
      ∏ _i ∈ Sᶜ, (s:ℝ)⁻¹ else 0) /
    (∑ _σ : Equiv.Perm (Fin s), ∏ _i : Fin s, (s:ℝ)⁻¹) =
      fondo s S.card / fondo s 0 := by
  rw [sumaPrescrita S τ (fun _ => ∏ _i ∈ Sᶜ, (s:ℝ)⁻¹)]
  have he (k : ℕ) : fondo s k =
      Real.exp s * (∑ _σ : Equiv.Perm (Fin (s-k)), (s:ℝ)⁻¹ ^ (s-k)) := by
    simp [fondo,div_eq_mul_inv,inv_pow]
    ring
  rw [he,he, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp [Finset.card_compl]

/-- Compatibilidad sólo en los dos ejes, tal como se requiere para
inclusión. Una diagonal compartida no invalida una prescripción. -/
def ejesLibres (U : Finset (Fin s × Fin s)) : Prop :=
  Set.InjOn Prod.fst (↑U : Set (Fin s × Fin s)) ∧
  Set.InjOn Prod.snd (↑U : Set (Fin s × Fin s))

def enPerm (U : Finset (Fin s × Fin s)) (σ : Equiv.Perm (Fin s)) : Prop :=
  ∀ e ∈ U, σ e.1 = e.2

def masaPrescrita (D : Fin s → Fin s → ℝ) (U : Finset (Fin s × Fin s)) : ℝ :=
  ∑ σ : Equiv.Perm (Fin s), if enPerm U σ then ∏ i : Fin s, D i (σ i) else 0

theorem compatiblePerm {U : Finset (Fin s × Fin s)} {σ : Equiv.Perm (Fin s)}
    (h : enPerm U σ) : ejesLibres U := by
  constructor
  · intro a ha b hb he
    exact Prod.ext he (by rw [← h a ha, ← h b hb, he])
  · intro a ha b hb he
    exact Prod.ext (σ.injective (by rw [h a ha,h b hb,he])) he

theorem imposiblePerm (D : Fin s → Fin s → ℝ) {U : Finset (Fin s × Fin s)}
    (h : ¬ ejesLibres U) : masaPrescrita D U = 0 := by
  exact sum_eq_zero fun _ _ => if_neg (fun h' => h (compatiblePerm h'))

def proyectaEje (U : Finset (Fin s × Fin s)) (a : Fin s × Fin s → Fin s)
    (h : Set.InjOn a (↑U : Set (Fin s × Fin s))) : ↥U ≃ ↥(U.image a) :=
  Equiv.ofBijective (fun e : ↥U => (⟨a e,mem_image_of_mem a e.property⟩ : ↥(U.image a))) (by
    constructor
    · intro e e' he
      exact Subtype.ext (h e.property e'.property (congrArg Subtype.val he))
    · intro j
      obtain ⟨e,he,hj⟩ := mem_image.mp j.property
      exact ⟨⟨e,he⟩,Subtype.ext hj⟩)

def prolonga {U : Finset (Fin s × Fin s)} (h : ejesLibres U) : Equiv.Perm (Fin s) :=
  ((proyectaEje U Prod.fst h.1).symm.trans (proyectaEje U Prod.snd h.2)).extendSubtype

theorem prolonga_en {U : Finset (Fin s × Fin s)} (h : ejesLibres U) :
    enPerm U (prolonga h) := by
  intro e he
  let a := proyectaEje U Prod.fst h.1
  let b := proyectaEje U Prod.snd h.2
  let x := (⟨e,he⟩ : ↥U)
  change (a.symm.trans b).extendSubtype (a x) = (b x : Fin s)
  rw [Equiv.extendSubtype_apply_of_mem _ _ (a x).property]
  change (b (a.symm (a x)) : Fin s) = (b x : Fin s)
  rw [Equiv.symm_apply_apply]

theorem masaConMenor (D : Fin s → Fin s → ℝ) {U : Finset (Fin s × Fin s)}
    (h : ejesLibres U) :
    masaPrescrita D U =
      (∏ e ∈ U, D e.1 e.2) * perHoja (menor (U.image Prod.fst) (prolonga h) D) := by
  have he (σ : Equiv.Perm (Fin s)) :
      enPerm U σ ↔ ∀ i ∈ U.image Prod.fst, σ i = prolonga h i := by
    constructor
    · intro hz i hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      rw [hz e he,prolonga_en h e he]
    · intro hz e he
      rw [hz e.1 (mem_image_of_mem _ he),prolonga_en h e he]
  unfold masaPrescrita
  simp_rw [he]
  rw [sumaMenor,prod_image h.1]
  apply congrArg (· * _)
  exact prod_congr rfl fun e he => by rw [prolonga_en h e he]

/-- La inversión se hace en las casillas de la misma permutación.
No se divide por una permanente que pudiera anularse. -/
theorem activaDesdeMenores (D : Fin s → Fin s → ℝ) (F : Finset (Fin s × Fin s))
    (g : Finset (Fin s × Fin s) → ℝ) :
    (∑ σ : Equiv.Perm (Fin s), (∏ i : Fin s, D i (σ i)) *
      g (F.filter (fun e => σ e.1 = e.2))) =
      ∑ U ∈ F.powerset, diferenciaActiva g U * masaPrescrita D U := by
  unfold masaPrescrita
  simp_rw [mul_sum]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  let Y := F.filter (fun e => σ e.1 = e.2)
  have hy : Y ⊆ F := filter_subset _ _
  change (∏ i : Fin s, D i (σ i)) * g Y = _
  rw [← invierteActiva g Y,extiendeActiva hy,mul_sum]
  apply sum_congr rfl
  intro U hu
  have he : U ⊆ Y ↔ enPerm U σ := by
    refine ⟨fun h e he => (mem_filter.mp (h he)).2,?_⟩
    intro h e he
    exact mem_filter.mpr ⟨mem_powerset.mp hu he,h e he⟩
  by_cases h : U ⊆ Y
  · rw [if_pos h,if_pos (he.mp h),mul_comm]
  · rw [if_neg h,if_neg (mt he.mpr h),mul_zero,mul_zero]

/-- En la máscara con permanente no nula, ésta es la probabilidad de
inclusión. La fórmula sin división es masaConMenor. -/
def pIncluye (D : Fin s → Fin s → ℝ) (U : Finset (Fin s × Fin s)) : ℝ :=
  masaPrescrita D U / perHoja D

theorem inclusionMenor (D : Fin s → Fin s → ℝ) {U : Finset (Fin s × Fin s)}
    (h : ejesLibres U) :
    pIncluye D U = (∏ e ∈ U, D e.1 e.2) *
      (perHoja (menor (U.image Prod.fst) (prolonga h) D) / perHoja D) := by
  rw [pIncluye,masaConMenor D h,mul_div_assoc]

def activaMenor (D : Fin s → Fin s → ℝ) (g : Finset (Fin s × Fin s) → ℝ)
    (F : Finset (Fin s × Fin s)) : ℝ :=
  (∑ σ : Equiv.Perm (Fin s), (∏ i : Fin s, D i (σ i)) *
    g (F.filter (fun e => σ e.1 = e.2))) / perHoja D

theorem extraeZeta {κ : Type} (f c : Finset κ → ℝ)
    (hf : ∀ V, f V = ∑ T ∈ V.powerset, c T) (U : Finset κ) :
    diferenciaActiva f U = c U := by
  calc
    _ = ∑ V ∈ U.powerset, ∑ T ∈ U.powerset,
          (-1:ℝ)^(U.card-V.card) * (if T ⊆ V then c T else 0) := by
      apply sum_congr rfl
      intro V hv
      rw [hf V,extiendeActiva (mem_powerset.mp hv) c,mul_sum]
    _ = ∑ T ∈ U.powerset, if T = U then c T else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun T _ => diferenciaZeta (W:=U) (T:=T) (c T)
    _ = _ := by simp

/-- Identificación de los coeficientes de la activación normalizada,
antes de tomar logaritmos. Para g se puede usar el indicador diagonal. -/
theorem diferenciaMenor (D : Fin s → Fin s → ℝ)
    (g : Finset (Fin s × Fin s) → ℝ) (U : Finset (Fin s × Fin s)) :
    diferenciaActiva (activaMenor D g) U = diferenciaActiva g U * pIncluye D U := by
  refine extraeZeta _ (fun T => diferenciaActiva g T * pIncluye D T) ?_ U
  intro V
  rw [activaMenor,activaDesdeMenores,sum_div]
  exact sum_congr rfl fun T _ => mul_div_assoc _ _ _

end
end ReinasExtraccion
