import ReinasEnlace.Tres

namespace ReinasRealiza.Perfiles
open Finset ReinasCoste ReinasEnlace.Tres
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 9000000

/-- Enumeración en tres letras. No se enumeran tableros ni diagramas. -/
abbrev Letras := Option Fam × Option Fam × Option Fam

def lee (w : Letras) : Fin 3 → Option Fam := ![w.1,w.2.1,w.2.2]

def candidatas (p : ℕ × ℕ) : Finset Letras :=
  univ.filter fun w =>
    let I := direcciones (lee w)
    ((llenas I).card,(medias I).card) = p ∧
      ∀ F ∈ medias I, ∃ i j : Fin 3, i ≠ j ∧ F ∈ I i ∧ F ∈ I j

theorem cardinal (p : ℕ × ℕ) : (opciones p).card = (candidatas p).card := by
  classical
  symm
  refine card_bij (fun w _ => lee w) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  · rintro ⟨x,y,z⟩ _ ⟨a,b,c⟩ _ he
    exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))
  · intro f hf
    let w : Letras := (f 0,f 1,f 2)
    have e : lee w = f := by funext i; fin_cases i <;> rfl
    refine ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
    change ((llenas (direcciones (lee w))).card,(medias (direcciones (lee w))).card) = p ∧
      dobles (direcciones (lee w))
    rw [e]
    exact (mem_filter.mp hf).2

theorem cuenta (p : ℕ × ℕ) (hp : p ∈ clases) :
    (opciones p).card = patrones p := by
  rw [cardinal]
  simp only [clases,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem cota (p : ℕ × ℕ) (hp : p ∈ clases) : cantidad p ≤ pedidos p := by
  unfold pedidos
  rw [← cuenta p hp]
  exact cotaFinita p

theorem exacta (p : ℕ × ℕ) (hp : p ∈ clases)
    (h : (opciones p).card * p.1.factorial * 6^p.1 ≤ cantidad p) :
    cantidad p = pedidos p := by
  rw [cuenta p hp] at h
  exact le_antisymm (cota p hp) h

end
end ReinasRealiza.Perfiles
