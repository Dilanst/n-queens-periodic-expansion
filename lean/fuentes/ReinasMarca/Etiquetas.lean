import ReinasMarca.Sitios
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000

variable {ι β A B : Type*} [DecidableEq ι] [DecidableEq β]
  {U Y : Finset β} {l : ℕ}

/-- Soporte de la palabra, olvidando orden y repeticiones. -/
def olvida (U : Finset β) (f : Fin l → ↥U) : Finset β :=
  univ.image (fun j => (f j).1)

theorem caeEnSoporte (f : Fin l → ↥U) (hi : Function.Injective f) :
    olvida U f ∈ U.powersetCard l := by
  apply mem_powersetCard.mpr
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact (f j).2
  · rw [olvida,card_image_of_injective (f:=fun j => (f j).val) univ (fun _ _ he => hi (Subtype.ext he)),
      card_univ,Fintype.card_fin]

def etiqueta (hY : Y ⊆ U) (e : Fin l ≃ ↥Y) : Fin l → ↥U :=
  fun j => ⟨(e j).1,hY (e j).2⟩

omit [DecidableEq β] in
theorem etiquetaInyectiva (hY : Y ⊆ U) :
    Function.Injective (etiqueta (l:=l) hY) := by
  intro e e' he
  apply Equiv.ext
  intro j
  apply Subtype.ext
  exact congrArg (fun t : ↥U => t.val) (congrFun he j)

theorem olvidaEtiqueta (hY : Y ⊆ U) (e : Fin l ≃ ↥Y) :
    olvida U (etiqueta hY e) = Y := by
  ext t
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (e j).2
  · intro ht
    obtain ⟨j,hj⟩ := e.surjective ⟨t,ht⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg (fun v : ↥Y => v.val) hj⟩

/-- Las etiquetas que representan un soporte de cardinal l se describen
    sin ordenarlas mediante equivalencias. También vale para l=0. -/
theorem fibraDeSoporte (hY : Y ⊆ U) (e₀ : Fin l ≃ ↥Y) :
    univ.filter (fun f : Fin l → ↥U => olvida U f = Y) =
      univ.image (etiqueta (l:=l) hY) := by
  ext f
  constructor
  · intro hf
    have him := (mem_filter.mp hf).2
    have hv (j : Fin l) : (f j).val ∈ Y := by
      rw [← him]
      exact mem_image_of_mem (fun k => (f k).val) (mem_univ j)
    let g : Fin l → ↥Y := fun j => ⟨(f j).val,hv j⟩
    have hs : Function.Surjective g := by
      intro t
      have ht : t.val ∈ olvida U f := by rw [him]; exact t.2
      obtain ⟨j,_,hj⟩ := mem_image.mp ht
      exact ⟨j,Subtype.ext hj⟩
    let e := Equiv.ofBijective g ⟨hs.injective_of_fintype e₀,hs⟩
    exact mem_image.mpr ⟨e,mem_univ _,rfl⟩
  · intro hf
    obtain ⟨e,_,rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨mem_univ _,olvidaEtiqueta hY e⟩

theorem usosDeEtiqueta (hY : Y ⊆ U) (e : Fin l ≃ ↥Y) (a : β → Finset ι) :
    usos univ (fun j => a (etiqueta hY e j)) = usos Y a := by
  funext i
  have hp (V : Finset β) : usos V a i = ∑ t ∈ V, if i ∈ a t then 1 else 0 := by simp [usos]
  have hi : Function.Injective (fun j => (etiqueta hY e j).val) :=
    fun _ _ he => e.injective (Subtype.ext he)
  conv_rhs => rw [hp Y,← olvidaEtiqueta hY e,olvida,sum_image (s:=univ) (g:=fun j => (etiqueta hY e j).val) (fun _ _ _ _ h => hi h)]
  simp [usos]

theorem productoDeEtiqueta [CommMonoid A] (hY : Y ⊆ U) (e : Fin l ≃ ↥Y) (p : β → A) :
    (∏ j, p (etiqueta hY e j)) = ∏ t ∈ Y, p t := by
  have hi : Function.Injective (fun j => (etiqueta hY e j).val) :=
    fun _ _ he => e.injective (Subtype.ext he)
  calc
    _ = ∏ t ∈ olvida U (etiqueta hY e), p t := (prod_image (f:=p) (s:=univ) (g:=fun j => (etiqueta hY e j).val) (fun _ _ _ _ h => hi h)).symm
    _ = _ := by rw [olvidaEtiqueta]

omit [DecidableEq β] in
theorem etiquetasDistintas (S : Finset ι) (a : β → Finset ι)
    (ha : ∀ t ∈ U, a t ⊆ S) (hn : ∀ t ∈ U, (a t).Nonempty)
    (f : Fin l → ↥U) (h : ∀ i ∈ S, usos univ (fun j => a (f j)) i ≤ 1) :
    Function.Injective f := by
  have hd := (sinRepeticion (a:=fun j => a (f j)) (Y:=univ)
    (fun j _ => ha _ (f j).2)).mp h
  intro j k hjk
  by_contra hj
  obtain ⟨i,hi⟩ := hn _ (f j).2
  exact disjoint_left.mp (hd (mem_univ j) (mem_univ k) hj) hi (by change i ∈ a (f k); rw [← hjk]; exact hi)

/-- Paso del grado l del exponencial a los subconjuntos. El funcional φ
    lee las multiplicidades, mientras lee puede tomar un coeficiente del
    producto entero de masas. No se supone aditividad de esas lecturas. -/
theorem desordenaEtiquetas [CommMonoid A] [CommSemiring B]
    (U : Finset β) (S : Finset ι) (a : β → Finset ι) (p : β → A)
    (lee : A → B) (φ : (ι → ℕ) → B)
    (ha : ∀ t ∈ U, a t ⊆ S) (hn : ∀ t ∈ U, (a t).Nonempty)
    (hz : ∀ v, ¬(∀ i ∈ S, v i ≤ 1) → φ v = 0) (l : ℕ) :
    (∑ f : Fin l → ↥U, φ (usos univ (fun j => a (f j))) * lee (∏ j, p (f j))) =
      (l.factorial:B) * ∑ Y ∈ U.powersetCard l, φ (usos Y a) * lee (∏ t ∈ Y,p t) := by
  let F := fun f : Fin l → ↥U => φ (usos univ (fun j => a (f j))) * lee (∏ j, p (f j))
  have hf : ∑ f, F f = ∑ f ∈ univ.filter (fun f => olvida U f ∈ U.powersetCard l), F f := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro f hf hn'
    have hs : ¬(∀ i ∈ S, usos univ (fun j => a (f j)) i ≤ 1) :=
      fun h => hn' (mem_filter.mpr ⟨hf,caeEnSoporte f (etiquetasDistintas S a ha hn f h)⟩)
    exact mul_eq_zero_of_left (hz _ hs) _
  change ∑ f, F f = _
  rw [hf,← sum_fiberwise_eq_sum_filter univ (U.powersetCard l) (olvida U) F,mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hY
  let e₀ : Fin l ≃ ↥Y := Fintype.equivOfCardEq (by simp [hcard])
  rw [fibraDeSoporte hsub e₀,sum_image (g:=etiqueta (l:=l) hsub) (fun _ _ _ _ h => etiquetaInyectiva hsub h)]
  have hv (e : Fin l ≃ ↥Y) : F (etiqueta hsub e) =
      φ (usos Y a) * lee (∏ t ∈ Y, p t) := by
    unfold F
    rw [usosDeEtiqueta,productoDeEtiqueta]
  rw [sum_congr rfl (fun e _ => hv e),sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_equiv e₀,Fintype.card_fin]

/-- Suma completa del exponencial. Las longitudes mayores que el número
    de átomos no aportan nada por desordenaEtiquetas y powersetCard. -/
theorem expEtiquetas [CommMonoid A] [Field B] [CharZero B]
    (U : Finset β) (S : Finset ι) (a : β → Finset ι) (p : β → A)
    (lee : A → B) (φ : (ι → ℕ) → B)
    (ha : ∀ t ∈ U, a t ⊆ S) (hn : ∀ t ∈ U, (a t).Nonempty)
    (hz : ∀ v, ¬(∀ i ∈ S, v i ≤ 1) → φ v = 0) :
    (∑ l ∈ range (U.card+1), (l.factorial:B)⁻¹ *
      ∑ f : Fin l → ↥U, φ (usos univ (fun j => a (f j))) * lee (∏ j, p (f j))) =
      ∑ Y ∈ U.powerset, φ (usos Y a) * lee (∏ t ∈ Y,p t) := by
  rw [sum_powerset]
  refine sum_congr rfl fun l _ => ?_
  have hne : (l.factorial:B) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [desordenaEtiquetas U S a p lee φ ha hn hz l,← mul_assoc,inv_mul_cancel₀ hne,one_mul]

end
end ReinasMarca
