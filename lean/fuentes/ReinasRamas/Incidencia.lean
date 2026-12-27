import ReinasFibras

namespace ReinasRamas.Incidencia
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {κ : Type} {A U V T : Finset κ} {i : κ} {Z p : Finset κ → ℝ}

/-- Al fijar V se suman los coeficientes de Z en el intervalo
    comprendido entre el complemento relativo de V y U. -/
def tramo (a : Finset κ → ℝ) (U V : Finset κ) : ℝ :=
  ∑ T ∈ U.powerset, if U \ V ⊆ T then a T else 0

def intervalo (Z : Finset κ → ℝ) (U V : Finset κ) : ℝ :=
  tramo (diferenciaActiva Z) U V

theorem cubre (hV : V ⊆ U) (hT : T ⊆ U) : V ∪ T = U ↔ U \ V ⊆ T := by
  constructor
  · intro h j hj
    obtain ⟨hj',hne⟩ := mem_sdiff.mp hj
    have hu : j ∈ V ∪ T := by rwa [h]
    exact (mem_union.mp hu).resolve_left hne
  · intro h
    refine Subset.antisymm (union_subset hV hT) ?_
    intro j hj
    by_cases hv : j ∈ V
    · exact mem_union.mpr (Or.inl hv)
    exact mem_union.mpr (Or.inr (h (mem_sdiff.mpr ⟨hj,hv⟩)))

theorem diagonal (Z : Finset κ → ℝ) (U : Finset κ) : intervalo Z U U = Z U := by
  simp [intervalo,tramo,invierteActiva]

theorem coeficiente (p Z : Finset κ → ℝ) (U : Finset κ) :
    diferenciaActiva (fun S => p S * Z S) U =
      ∑ V ∈ U.powerset, diferenciaActiva p V * intervalo Z U V := by
  rw [productosSitios p Z (Subset.refl U)]
  refine sum_congr rfl fun V hV => ?_
  rw [intervalo,tramo,mul_sum]
  refine sum_congr rfl fun T hT => ?_
  simp only [cubre (mem_powerset.mp hV) (mem_powerset.mp hT),mul_ite,mul_zero]

/-- Los soportes con i y sin i se agrupan por pares, sin dividir por Z. -/
theorem variacion [DecidableEq κ] (hi : i ∉ A)
    (he : ∀ S ⊆ A, Z (insert i S) = Z S * (1 - p S)) (hU : U ⊆ A) :
    diferenciaActiva (fun S => p S * Z S) U = -diferenciaActiva Z (insert i U) := by
  have hn : i ∉ U := fun h => hi (hU h)
  rw [diferenciaActiva,diferenciaActiva,sum_powerset_insert hn,← sum_add_distrib,
    ← sum_neg_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hs : i ∉ S := fun h => hn (mem_powerset.mp hS h)
  have hle := card_le_card (mem_powerset.mp hS)
  rw [he S ((mem_powerset.mp hS).trans hU),card_insert_of_not_mem hn,
    card_insert_of_not_mem hs,
    show U.card + 1 - (S.card + 1) = U.card - S.card by omega,
    show U.card + 1 - S.card = U.card - S.card + 1 by omega,pow_succ]
  ring

/-- La diagonal vale la masa de la cara. El resto usa sólo variaciones
    en subconjuntos estrictos. La identidad se mantiene si la masa es cero. -/
theorem triangular [DecidableEq κ] (hi : i ∉ A)
    (he : ∀ S ⊆ A, Z (insert i S) = Z S * (1 - p S)) (hU : U ⊆ A) :
    Z U * diferenciaActiva p U = -diferenciaActiva Z (insert i U) -
      ∑ V ∈ U.powerset.erase U, diferenciaActiva p V * intervalo Z U V := by
  have hv := variacion hi he hU
  have hm : U ∈ U.powerset := mem_powerset.mpr (Subset.refl _)
  rw [coeficiente,← sum_erase_add _ _ hm,diagonal] at hv
  linarith only [hv]

/-- En una máscara de casillas se expresan todas las diferencias de masa
    mediante los coeficientes de la restricción g y los menores prescritos. -/
theorem triangularMenores {s : ℕ} (D : Fin s → Fin s → ℝ)
    (g : Finset (Fin s × Fin s) → ℝ) {A U : Finset (Fin s × Fin s)}
    {i : Fin s × Fin s} {p : Finset (Fin s × Fin s) → ℝ} (hi : i ∉ A)
    (he : ∀ S ⊆ A, activaMenor D g (insert i S) = activaMenor D g S * (1 - p S))
    (hU : U ⊆ A) :
    activaMenor D g U * diferenciaActiva p U =
      -(diferenciaActiva g (insert i U) * pIncluye D (insert i U)) -
      ∑ V ∈ U.powerset.erase U, diferenciaActiva p V *
        tramo (fun T => diferenciaActiva g T * pIncluye D T) U V := by
  simpa only [intervalo,tramo,diferenciaMenor] using
    triangular (Z:=activaMenor D g) (p:=p) hi he hU

end
end ReinasRamas.Incidencia
