import ReinasC2Pesos.Ventanas
import ReinasC2Pesos.Puertos

/-! La fibra de un emparejamiento se toma entera, sin suponer que
cambiar una entrada de identidad por una de campo conserve el coste. -/
namespace ReinasC2Pesos.Fibras
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica
open ReinasC2Pesos.Puertos ReinasC2Pesos.Ventanas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

variable {s : ℕ} {K : ℝ} (M : Motor s K)

def bases (m : Bool) (a g : ℕ) := (todos M m (a+3*g)).image clave

theorem propiedad {m : Bool} {a g : ℕ} {D : Diagrama}
    (h : D ∈ bases M m a g) : D.Valido ∧ D.Conexo ∧ signo m D ∧ clave D = D := by
  obtain ⟨E,he,rfl⟩ := mem_image.mp h
  obtain ⟨hv,hc,hm,_⟩ := (mem_todos M _ _ E).mp he
  exact ⟨claveValida E hv, (claveConexa E).mpr hc, hm, claveClave E⟩

/-- El representante no se cobra con multiplicidad y tampoco se obliga
    a que su propio coste entre en la ventana. -/
theorem enFibra {m : Bool} {a g : ℕ} {D : Diagrama} (hd : D ∈ bases M m a g)
    (E : Diagrama) : E ∈ catalogo D ↔ E.Valido ∧ clave E = D := by
  have h := propiedad M hd
  rw [mem_catalogo D h.1 E, h.2.2.2]

theorem agrupa (m : Bool) (a g : ℕ) :
    (∑ E ∈ todos M m (a+3*g), peso M E a g) =
    ∑ D ∈ bases M m a g, ∑ S ∈ elecciones D, peso M (elige D S) a g := by
  let F : Diagrama → ℂ := fun E => peso M E a g
  have hd : ∀ D ∈ bases M m a g, ∀ E ∈ bases M m a g, D ≠ E →
      Disjoint (catalogo D) (catalogo E) := by
    intro D hD E hE hne
    refine disjoint_left.mpr ?_
    intro A i j
    exact hne (((enFibra M hD A).mp i).2.symm.trans ((enFibra M hE A).mp j).2)
  calc
    _ = ∑ E ∈ (bases M m a g).biUnion catalogo, F E := by
      refine sum_subset ?_ ?_
      · intro E he
        have hv := ((mem_todos M _ _ E).mp he).1
        have hk : clave E ∈ bases M m a g := mem_image_of_mem clave he
        exact mem_biUnion.mpr ⟨_,hk,(enFibra M hk E).mpr ⟨hv,rfl⟩⟩
      · intro E he hout
        obtain ⟨D,hD,hE⟩ := mem_biUnion.mp he
        obtain ⟨hv,rfl⟩ := (enFibra M hD E).mp hE
        have hh := propiedad M hD
        have hc := (claveConexa E).mp hh.2.1
        refine truncada M E hv hc a g (lt_of_not_ge ?_)
        exact fun hl => hout ((mem_todos M _ _ E).mpr ⟨hv,hc,hh.2.2.1,hl⟩)
    _ = _ := by
      rw [sum_biUnion hd]
      exact sum_congr rfl fun D hD => porEleccion D (propiedad M hD).1 F

/-- Coeficiente calculado a partir de los emparejamientos sin decorar.
    El orden auxiliar se lee DESPUÉS de elegir las aristas. -/
def fuente (m : Bool) (a g : ℕ) : ℂ :=
  (s:ℂ)^g * ((∑ D ∈ bases M m a g, ∑ S ∈ elecciones D, peso M (elige D S) a g)
    + if m then 0 else M.ciclos a g)

theorem exacta (m : Bool) (L a g : ℕ) (hl : a + 3*g ≤ L) :
    lee (if m then serieV M L else serieU M L) a g = fuente M m a g := by
  have e : (∑ D ∈ todos M m (a+3*g), peso M D a g) =
      ∑ D ∈ todos M m L, peso M D a g := by
    refine sum_subset ?_ ?_
    · intro D hD
      obtain ⟨hv,hc,hm,hd⟩ := (mem_todos M _ _ D).mp hD
      exact (mem_todos M _ _ D).mpr ⟨hv,hc,hm,by omega⟩
    · intro D hD ho
      obtain ⟨hv,hc,hm,_⟩ := (mem_todos M _ _ D).mp hD
      exact truncada M D hv hc a g (lt_of_not_ge fun h =>
        ho ((mem_todos M _ _ D).mpr ⟨hv,hc,hm,h⟩))
  rw [lectura,← e,agrupa,fuente]

end
end ReinasC2Pesos.Fibras
