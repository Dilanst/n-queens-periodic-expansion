import ReinasC2Restos

/-! Artículo 6, inserciones. Una ventana de coeficientes sólo corta la
    suma por coste. El corte se puede retirar en cada fibra por separado. -/
namespace ReinasC2Pesos.Ventanas
open Finset ReinasCoste ReinasRecorte ReinasCorrespondencia ReinasUnica
open ReinasExtraccion hiding lee leeSuma
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} (M : Motor s K)

def signo (m : Bool) (D : Diagrama) : Prop :=
  if m then D.marca ≠ none else D.marca = none

def tramo (m : Bool) (L : ℕ) := range (if m then L else L+1)

def lista (m : Bool) (j : ℕ) : Finset Diagrama :=
  if m then (sumasFinitas (j+1) M.T).2.choose else (sumasFinitas j M.T).1.choose

theorem mem_lista (m : Bool) (j : ℕ) (D : Diagrama) :
    D ∈ lista M m j ↔ D.Valido ∧ D.Conexo ∧ signo m D ∧
      D.coste = ((if m then j+1 else j : ℕ) : ℤ) := by
  cases m
  · exact (sumasFinitas j M.T).1.choose_spec.1 D
  · exact (sumasFinitas (j+1) M.T).2.choose_spec.1 D

def todos (m : Bool) (L : ℕ) := (tramo m L).biUnion (lista M m)

theorem mem_todos (m : Bool) (L : ℕ) (D : Diagrama) :
    D ∈ todos M m L ↔ D.Valido ∧ D.Conexo ∧ signo m D ∧ D.coste ≤ (L : ℤ) := by
  simp only [todos, mem_biUnion, tramo, mem_range, mem_lista]
  constructor
  · rintro ⟨j,hj,hv,hc,hm,he⟩
    refine ⟨hv,hc,hm,?_⟩
    split_ifs at * <;> omega
  · rintro ⟨hv,hc,hm,hl⟩
    have hh := costeCeroFinal D hv hc
    cases m
    · refine ⟨D.coste.toNat, ?_,hv,hc,hm,?_⟩ <;> simp only [Bool.false_eq_true, if_false] <;> omega
    · have hp := hh.2.2 hm
      refine ⟨D.coste.toNat-1,?_,hv,hc,hm,?_⟩ <;> simp only [if_true] <;> omega

def peso (D : Diagrama) (a g : ℕ) :=
  porGrados (redAbierta M.X D) (ordenes M D) a g

/-- El truncamiento se prueba antes de la suma. No se deduce de
una cancelación entre diagramas del mismo coste. -/
theorem truncada (D : Diagrama) (hv : D.Valido) (hc : D.Conexo)
    (a g : ℕ) (h : ((a + 3*g : ℕ) : ℤ) < D.coste) : peso M D a g = 0 := by
  have hn := (costeCeroFinal D hv hc).1
  have hr : Registradas M.X (ordenes M) := registradas M.X (fichasRed M.etiquetas)
  have q := cabeRed hr D.coste.toNat {D} (by
    intro E he
    obtain rfl := mem_singleton.mp he
    exact ⟨hv,hc, by omega⟩)
  by_contra hne
  have hp : redes M.X (ordenes M) {D} a g ≠ 0 := by
    simpa only [redes, sum_singleton, peso] using hne
  have := (q a g hp).2
  omega

theorem suma (m : Bool) (L a g : ℕ) :
    (∑ D ∈ todos M m L, peso M D a g) =
    ∑ j ∈ tramo m L, redes M.X (ordenes M) (lista M m j) a g := by
  unfold todos
  rw [sum_biUnion]
  · rfl
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro D hi hj
    have x := ((mem_lista M m i D).mp hi).2.2.2
    have y := ((mem_lista M m j D).mp hj).2.2.2
    split_ifs at * <;> omega

/-- Los ciclos sin vértice no se repiten en las fibras. -/
theorem lectura (m : Bool) (L a g : ℕ) :
    lee (if m then serieV M L else serieU M L) a g =
      (s : ℂ)^g * ((∑ D ∈ todos M m L, peso M D a g) +
        if m then 0 else M.ciclos a g) := by
  rw [suma]
  cases m
  · simp only [Bool.false_eq_true, if_false,serieU,leeDilata,tot,leeFin,
      leeDos,sinMarca,tramo,lista,sum_add_distrib]
    simp
  · simp only [if_true,serieV,leeDilata,pos,leeFin,leeDos,conMarca,tramo,lista,add_zero]

end
end ReinasC2Pesos.Ventanas
