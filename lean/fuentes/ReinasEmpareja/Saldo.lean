import ReinasEmpareja.Oblicuas

namespace ReinasEmpareja.Saldo
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasRamas.Perdidas ReinasRamas.Incidencia ReinasEmpareja.Oblicuas
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {κ : Type} {D : κ → κ → Prop} {A S : Finset κ} {i j : κ}
  {Z P : Finset κ → ℝ}

def precioPar (P : Finset κ → ℝ) (i j : κ) := P {i,j}

def lineal (D : κ → κ → Prop) (P : Finset κ → ℝ) (i : κ) (S : Finset κ) :=
  ∑ j ∈ toca D i S, precioPar P i j

def defecto (D : κ → κ → Prop) (P Z : Finset κ → ℝ) (i : κ) (S : Finset κ) :=
  diferenciaActiva Z (insert i S) + diferenciaActiva (fun U => lineal D P i U * Z U) S

theorem producto (D : κ → κ → Prop) (P Z : Finset κ → ℝ) (i : κ) (S : Finset κ) :
    diferenciaActiva (fun U => lineal D P i U * Z U) S =
      ∑ j ∈ toca D i S, precioPar P i j *
        (diferenciaActiva Z S + diferenciaActiva Z (S.erase j)) := by
  have h (T : Finset κ) (ht : T ⊆ S) : lineal D P i T =
      ∑ j ∈ toca D i S, if j ∈ T then precioPar P i j else 0 := by
    have ha : (toca D i S).filter (fun j => j ∈ T) = toca D i T := by
      ext j; simp only [toca,mem_filter]
      exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨ht e.1,e.2⟩,e.1⟩⟩
    rw [← sum_filter,ha]; rfl
  calc
    _ = ∑ T ∈ S.powerset, ∑ j ∈ toca D i S, (-1:ℝ)^(S.card-T.card) *
        ((if j ∈ T then precioPar P i j else 0)*Z T) := by
      rw [diferenciaActiva]
      refine sum_congr rfl fun T ht => ?_
      rw [h T (mem_powerset.mp ht),sum_mul,mul_sum]
    _ = ∑ j ∈ toca D i S, diferenciaActiva
        (fun T => (if j ∈ T then precioPar P i j else 0)*Z T) S := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_filter.mp hj).1
      have hn : j ∉ S.erase j := not_mem_erase _ _
      have hh := diferenciaInserta hn Z
      rw [insert_erase hj'] at hh
      have hz : diferenciaActiva Z S + diferenciaActiva Z (S.erase j) =
          diferenciaActiva (fun T => Z (insert j T)) (S.erase j) := by
        rw [hh]
        simp only [diferenciaActiva,mul_sub,sum_sub_distrib,sub_add_cancel]
      have hf := diferenciaInserta hn (fun T => (if j ∈ T then precioPar P i j else 0)*Z T)
      rw [insert_erase hj'] at hf
      rw [hf,hz,diferenciaActiva,diferenciaActiva,mul_sum]
      refine sum_congr rfl fun T ht => ?_
      have hx : j ∉ T := fun hm => hn (mem_powerset.mp ht hm)
      rw [if_pos (mem_insert_self _ _),if_neg hx]; ring

theorem firmado (hs : Symmetric D) (hi : i ∉ S)
    (hf : ∀ U, diferenciaActiva Z U = diferenciaActiva (legal D) U * P U) :
    defecto D P Z i S =
      ((-1:ℝ)^(toca D i S).card * diferenciaActiva (legal D) (libre D i S)
        - diferenciaActiva (legal D) S) * P (insert i S) +
      ∑ j ∈ toca D i S, precioPar P i j *
        (diferenciaActiva (legal D) S * P S + diferenciaActiva (legal D) (S.erase j) * P (S.erase j)) := by
  rw [defecto,producto]
  simp only [hf,recurrencia hs hi]

theorem sinVecino (hs : Symmetric D) (hi : i ∉ S) (he : toca D i S = ∅)
    (hf : ∀ U, diferenciaActiva Z U = diferenciaActiva (legal D) U * P U) :
    defecto D P Z i S = 0 := by
  have hg (j) (hj : j ∈ S) : ¬D i j := fun hd =>
    (not_mem_empty j) (he ▸ (show j ∈ toca D i S from mem_filter.mpr ⟨hj,hd⟩))
  rw [defecto,producto,he,sum_empty,hf,aislada hs hi hg];ring

/-- Un único contacto con i y ninguna otra arista en ese par.
Queda exactamente la covarianza de dos prescripciones disjuntas. -/
theorem covarianza (hs : Symmetric D) (hi : i ∉ S) (hj : j ∈ S)
    (hu : toca D i S = {j}) (ha : ∀ k ∈ S.erase j, ¬D j k)
    (hf : ∀ U, diferenciaActiva Z U = diferenciaActiva (legal D) U * P U) :
    defecto D P Z i S =
      diferenciaActiva (legal D) (S.erase j) *
      (precioPar P i j * P (S.erase j) - P (insert i S)) := by
  have hv := aislada hs (not_mem_erase j S) ha
  rw [insert_erase hj] at hv
  have hl : Oblicuas.libre D i S = S.erase j := by
    ext k
    have h : k ∈ S ∧ D i k ↔ k = j := by
      rw [← mem_singleton,← hu]; exact (mem_filter).symm
    rw [Oblicuas.libre,mem_filter,mem_erase]
    exact ⟨fun e => ⟨fun hm => e.2 (h.mpr hm).2,e.1⟩,
      fun e => ⟨e.2,fun hm => e.1 (h.mp ⟨e.2,hm⟩)⟩⟩
  rw [firmado hs hi hf,hu,hl,hv,card_singleton,sum_singleton];ring

theorem ordenUno (hs : Symmetric D) (hi : i ∉ S) (hc : S.card ≤ 1)
    (hf : ∀ U, diferenciaActiva Z U = diferenciaActiva (legal D) U * P U)
    (hp : P ∅ = 1) : defecto D P Z i S = 0 := by
  rcases (toca D i S).eq_empty_or_nonempty with h|⟨j,hj⟩
  · exact sinVecino hs hi h hf
  have hj' := (mem_filter.mp hj).1
  have he : S = {j} := by
    ext a
    rw [mem_singleton];exact ⟨fun ha => card_le_one.mp hc _ ha _ hj',fun h => h.symm ▸ hj'⟩
  have ht : toca D i S = {j} := by
    apply Subset.antisymm
    · intro a ha
      rw [← he]
      exact (mem_filter.mp ha).1
    · exact singleton_subset_iff.mpr hj
  have hx : S.erase j = ∅ := by simp [he]
  rw [covarianza hs hi hj' ht (by simp [hx]) hf,hx,hp,he,precioPar];ring

end
end ReinasEmpareja.Saldo
