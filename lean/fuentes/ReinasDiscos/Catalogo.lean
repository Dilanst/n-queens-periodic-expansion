import ReinasComponentes

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}

/-- Este conteo sólo usa el inventario de puertos. No se invoca el cotejo
    de la expansión física con el catálogo, ni siquiera en grado cero. -/
theorem unaMarca (h : D.marca ≠ none) : D.xb + D.xd = 1 := by
  have hm : D.marca.isSome = true := by
    cases he : D.marca with
    | none => exact (h he).elim
    | some x => rfl
  cases ht : D.tipo .marca <;> simp [Diagrama.xb, Diagrama.xd,ht,hm]

theorem rangoMarcado (A : Ficha D) (hv : D.Valido) (hm : D.marca ≠ none) :
    1 ≤ gradoAuxiliar A ∧
    (libres A).card + 1 ≤ 2*gradoAuxiliar A ∧
    paresElementales A + 1 ≤ 3*gradoAuxiliar A := by
  obtain ⟨_,h₁,h₂⟩ := gradoSinTruncar A hv
  rw [conservaMarca,unaMarca hm] at h₁ h₂
  exact ⟨by omega,h₁,h₂⟩

/-- En grado uno sólo sobreviven cuatro tipos antes de comprimir.
    El primer índice identifica la marca de identidad. -/
theorem cuatroTipos (A : Ficha D) (hv : D.Valido) (hm : D.marca ≠ none)
    (hg : gradoAuxiliar A = 1) :
    let x := (marcaIdentidad A).card
    let f := (libres A).card
    let p := paresElementales A
    (x = 1 ∧ f = 0 ∧ p = 0) ∨ (x = 0 ∧ f = 0 ∧ p = 1) ∨
    (x = 1 ∧ f = 1 ∧ p = 1) ∨ (x = 0 ∧ f = 1 ∧ p = 2) := by
  have hu := (gradoSinTruncar A hv).1
  have hf := (rangoMarcado A hv hm).2.1
  have hx := (conservaMarca A).trans (unaMarca hm)
  dsimp only
  omega

theorem sinGradoCero (F : Fichas X) (j a : ℕ) :
    conMarca X (grados F) j a 0 = 0 := by
  unfold conMarca redes
  refine sum_eq_zero fun D hD => ?_
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas j T).2.choose_spec.1 D).mp hD
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  have h₁ : gradoAuxiliar (F D i) = 0 :=
    congrArg Prod.snd (mem_filter.mp hi).2
  have h₂ := (rangoMarcado (F D i) hv hm).1
  omega

theorem sinGradoCeroV (M : Motor s K) (l a : ℕ) :
    lee (serieV M l) a 0 = 0 := by
  simp only [serieV,leeDilata,ReinasUnica.pos,leeFin,leeDos,ordenes,sinGradoCero,
    sum_const_zero,mul_zero]

theorem localCero (M : Motor s K) (b : Serie2) (a : ℕ) :
    LocalV M (fondoW b) (marcaWick b) a 0 := by
  rw [LocalV, gradoCeroV,sinGradoCeroV]

theorem contraeCero (E : Serie2) (a : ℕ) :
    contraeNombres E true a 0 = 0 := by
  simp [contraeNombres]

theorem localCeroNombres (M : Motor s K) (E : Serie2) (a : ℕ) :
    LocalV M (contraeNombres E false) (contraeNombres E true) a 0 := by
  rw [LocalV,sinGradoCeroV]
  simp [aisladoV,leePor,estrella,leeDos,contraeCero]

/-- Se elimina toda la fila de grado cero para el catálogo y para cualquier
    tabla física, incluso la componente que no recibe nombres. -/
theorem pruebaSinCero (M : Motor s K) (E : Serie2) (N G : ℕ) :
    PruebaNombres M E N G ↔
    (∀ a < N, ∀ g ≤ G, LocalU M (contraeNombres E false) a g) ∧
    (∀ a ≤ N, ∀ g ∈ Icc 1 G,
      LocalV M (contraeNombres E false) (contraeNombres E true) a g) := by
  constructor
  · exact fun h => ⟨h.1,fun i hi k hk => h.2 i hi k (mem_Icc.mp hk).2⟩
  · rintro ⟨hu,hv⟩
    refine ⟨hu,?_⟩
    intro i hi k hk
    rcases Nat.eq_zero_or_pos k with h|h
    · subst k; exact localCeroNombres M E i
    · exact hv i hi k (mem_Icc.mpr ⟨h,hk⟩)

end
end ReinasDiscos
