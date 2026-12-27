import ReinasDiscos.Ancla
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace ReinasDiscos
open Finset ReinasComponentes.Llegada
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

namespace Wick

open ReinasExtraccion
variable {s : ℕ} {S T : Finset (Fin s)} {i j : Fin s}
  {U : Finset (Fin s × Fin s)}

/-- Emparejamientos parciales, incluidos los que no usan ninguna fila. -/
def libresST (S T : Finset (Fin s)) :=
  (S ×ˢ T).powerset.filter ejesLibres

def generador (K : Fin s → Fin s → ℂ) (S T : Finset (Fin s)) : ℂ :=
  ∑ U ∈ libresST S T, ∏ e ∈ U, K e.1 e.2

theorem enLibres : U ∈ libresST S T ↔ U ⊆ S ×ˢ T ∧ ejesLibres U := by
  rw [libresST,mem_filter,mem_powerset]

theorem sinFila (hi : i ∉ S) (T : Finset (Fin s)) :
    (libresST (insert i S) T).filter (fun U => ¬∃ j, (i,j) ∈ U) = libresST S T := by
  ext U
  rw [mem_filter,enLibres,enLibres]
  constructor
  · rintro ⟨⟨hs,he⟩,hn⟩
    refine ⟨?_,he⟩
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp (hs h)
    exact mem_product.mpr ⟨(mem_insert.mp hx).resolve_left
      (fun heq => hn ⟨y,by change x = i at heq; subst x; exact h⟩),hy⟩
  · rintro ⟨hs,he⟩
    refine ⟨⟨?_,he⟩,?_⟩
    · intro e h
      obtain ⟨hx,hy⟩ := mem_product.mp (hs h)
      exact mem_product.mpr ⟨mem_insert_of_mem hx,hy⟩
    · rintro ⟨j,hj⟩
      exact hi (mem_product.mp (hs hj)).1

theorem restaPar (h : U ∈ libresST (insert i S) T) (he : (i,j) ∈ U) :
    j ∈ T ∧ U.erase (i,j) ∈ libresST S (T.erase j) := by
  obtain ⟨hs,hf,hc⟩ := enLibres.mp h
  have hsub : (↑(U.erase (i,j)) : Set (Fin s × Fin s)) ⊆ ↑U := by
    intro a ha
    exact (mem_erase.mp ha).2
  refine ⟨(mem_product.mp (hs he)).2,enLibres.mpr ⟨?_,hf.mono hsub,hc.mono hsub⟩⟩
  intro e hx
  obtain ⟨hn,hu⟩ := mem_erase.mp hx
  obtain ⟨hr,ht⟩ := mem_product.mp (hs hu)
  exact mem_product.mpr ⟨(mem_insert.mp hr).resolve_left (fun h => hn (hf hu he h)),
    mem_erase.mpr ⟨fun h => hn (hc hu he h),ht⟩⟩

theorem anadePar (hi : i ∉ S) (hj : j ∈ T) (h : U ∈ libresST S (T.erase j)) :
    (i,j) ∉ U ∧ insert (i,j) U ∈ libresST (insert i S) T := by
  obtain ⟨hs,hf,hc⟩ := enLibres.mp h
  have hx (e) (he : e ∈ U) : e.1 ≠ i :=
    fun h => hi (h ▸ (mem_product.mp (hs he)).1)
  have hy (e) (he : e ∈ U) : e.2 ≠ j :=
    (mem_erase.mp (mem_product.mp (hs he)).2).1
  refine ⟨fun he => hx _ he rfl,enLibres.mpr ⟨?_,?_,?_⟩⟩
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact mem_product.mpr ⟨mem_insert_self _ _,hj⟩
    obtain ⟨h1,h2⟩ := mem_product.mp (hs he)
    exact mem_product.mpr ⟨mem_insert_of_mem h1,(mem_erase.mp h2).2⟩
  · intro e he f hF hh
    rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hF with rfl|hF
    · rfl
    · exact (hx _ hF hh.symm).elim
    · exact (hx _ he hh).elim
    · exact hf he hF hh
  · intro e he f hF hh
    rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hF with rfl|hF
    · rfl
    · exact (hy _ hF hh.symm).elim
    · exact (hy _ he hh).elim
    · exact hc he hF hh

theorem fila (K : Fin s → Fin s → ℂ) (hi : i ∉ S) (T : Finset (Fin s)) :
    generador K (insert i S) T = generador K S T +
      ∑ j ∈ T, K i j * generador K S (T.erase j) := by
  unfold generador
  rw [← sum_filter_not_add_sum_filter (libresST (insert i S) T)
    (fun U => ∃ j, (i,j) ∈ U),sinFila hi]
  apply congrArg (fun z : ℂ => (∑ U ∈ libresST S T, ∏ e ∈ U, K e.1 e.2) + z)
  simp only [mul_sum]
  rw [sum_sigma' T (fun j => libresST S (T.erase j))
    (fun j U => K i j * ∏ e ∈ U, K e.1 e.2)]
  symm
  refine sum_bij (fun p _ => insert (i,p.1) p.2) ?_ ?_ ?_ ?_
  · rintro ⟨j,U⟩ h
    obtain ⟨hj,hu⟩ := mem_sigma.mp h
    exact mem_filter.mpr ⟨(anadePar hi hj hu).2,j,mem_insert_self _ _⟩
  · rintro ⟨j,U⟩ h ⟨j',U'⟩ h' he
    obtain ⟨hj,hu⟩ := mem_sigma.mp h
    obtain ⟨hj',hu'⟩ := mem_sigma.mp h'
    change insert (i,j) U = insert (i,j') U' at he
    have hm : (i,j) ∈ insert (i,j') U' := he ▸ mem_insert_self _ _
    have heq : (i,j) = (i,j') := (enLibres.mp (anadePar hi hj' hu').2).2.1
      hm (mem_insert_self _ _) rfl
    have hjj : j = j' := congrArg Prod.snd heq
    subst j'
    have he' := congrArg (fun V : Finset (Fin s × Fin s) => V.erase (i,j)) he
    simp only [erase_insert (anadePar hi hj hu).1,erase_insert (anadePar hi hj' hu').1] at he'
    rw [he']
  · intro U h
    obtain ⟨hu,j,hj⟩ := mem_filter.mp h
    exact ⟨⟨j,U.erase (i,j)⟩,mem_sigma.mpr (restaPar hu hj),insert_erase hj⟩
  · rintro ⟨j,U⟩ h
    obtain ⟨hj,hu⟩ := mem_sigma.mp h
    exact (prod_insert (f:=fun e : Fin s × Fin s => K e.1 e.2) (anadePar hi hj hu).1).symm

open MvPolynomial

abbrev Pol (s : ℕ) := MvPolynomial (Fin s) ℂ

/-- Un factor lineal por columna. Cada derivación consume su columna. -/
def columnas (T : Finset (Fin s)) : Pol s := ∏ j ∈ T, (1 + X j)

theorem noDeriva (hj : j ∉ T) : pderiv j (columnas T) = 0 := by
  induction T using Finset.induction_on with
  | empty => rw [columnas,prod_empty,pderiv_one]
  | @insert k T hk ih =>
    obtain ⟨hne,hn⟩ := not_or.mp (mt mem_insert.mpr hj)
    have he : columnas (insert k T) = (1+X k) * columnas T := prod_insert hk
    rw [he,pderiv_mul,map_add,pderiv_one,pderiv_X_of_ne (Ne.symm hne),ih hn]
    simp

theorem deriva (hj : j ∈ T) : pderiv j (columnas T) = columnas (T.erase j) := by
  have he : columnas T = (1+X j) * columnas (T.erase j) :=
    (mul_prod_erase T (fun i => (1 + X i : Pol s)) hj).symm
  rw [he,pderiv_mul,map_add,pderiv_one,pderiv_X_self,noDeriva (not_mem_erase _ _)]
  simp

/-- Sustitución de una pata izquierda por la suma de las contracciones
    contra una pata derecha. El término identidad deja libre la fila. -/
def paso (K : Fin s → Fin s → ℂ) (i : Fin s) : Pol s →ₗ[ℂ] Pol s :=
  LinearMap.id + ∑ j, K i j • (pderiv j : Derivation ℂ (Pol s) (Pol s)).toLinearMap

theorem aplicaPaso (K : Fin s → Fin s → ℂ) (i : Fin s) (F : Pol s) :
    paso K i F = F + ∑ j, K i j • pderiv j F := by
  simp only [paso,LinearMap.add_apply,LinearMap.id_apply,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem pasoColumnas (K : Fin s → Fin s → ℂ) (i : Fin s) (T : Finset (Fin s)) :
    paso K i (columnas T) = columnas T + ∑ j ∈ T, K i j • columnas (T.erase j) := by
  rw [aplicaPaso]
  apply congrArg (columnas T + ·)
  calc
    _ = ∑ j ∈ T, K i j • pderiv j (columnas T) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      rw [noDeriva hj,smul_zero]
    _ = _ := sum_congr rfl fun j hj => by rw [deriva hj]

def contrae (K : Fin s → Fin s → ℂ) : List (Fin s) → (Pol s →ₗ[ℂ] Pol s)
  | [] => LinearMap.id
  | i::l => (contrae K l).comp (paso K i)

def evalua (s : ℕ) : Pol s →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ : Fin s => (0:ℂ))

/-- Identidad algebraica de Wick para las dos familias. Las columnas
    no consumidas dan uno al evaluar en cero. El resultado no depende
    del orden de las derivaciones ni de una descomposición singular. -/
theorem wickRectangulo (K : Fin s → Fin s → ℂ) (l : List (Fin s)) (hl : l.Nodup)
    (T : Finset (Fin s)) :
    evalua s (contrae K l (columnas T)) = generador K l.toFinset T := by
  induction l generalizing T with
  | nil =>
    have h : ejesLibres (∅ : Finset (Fin s × Fin s)) := by simp [ejesLibres]
    simp [contrae,evalua,columnas,generador,libresST,filter_singleton,h]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    rw [contrae,LinearMap.comp_apply,pasoColumnas,List.toFinset_cons,fila K hi']
    simp only [map_add,map_sum,map_smul,smul_eq_mul,ih hn]

def bilineal (D : Fin s → Fin s → ℝ) (y : ℂ) (i j : Fin s) : ℂ :=
  y * (centrada D (i,j):ℂ)

theorem generadorCuadrado (D : Fin s → Fin s → ℝ) (y : ℂ) :
    generador (bilineal D y) univ univ = parcialesZ D y := by
  have he : (univ : Finset (Fin s)) ×ˢ (univ : Finset (Fin s)) = univ := by
    ext e
    simp
  rw [generador,libresST,he,parcialesZ,parciales]
  refine sum_congr rfl fun U _ => ?_
  unfold bilineal
  rw [prod_mul_distrib,prod_const,Complex.ofReal_prod]

theorem wickParcialesZ (D : Fin s → Fin s → ℝ) (y : ℂ) :
    parcialesZ D y = evalua s (contrae (bilineal D y) univ.toList (columnas univ)) := by
  rw [wickRectangulo _ _ (nodup_toList _),toList_toFinset,generadorCuadrado]

end Wick
end
end ReinasDiscos
