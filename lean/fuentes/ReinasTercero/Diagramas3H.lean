import ReinasTercero.Diagramas3E
import ReinasTercero.Diagramas3G
import ReinasTercero.Diagramas3FB

/-! # Los diagramas como armazones, 8: la carta de una forma

Las etiquetas de los sitios son las dos, tres o cuatro primeras coordenadas de `Forma.casilla`. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-- Cuántas etiquetas hacen falta para las raíces. -/
def di_dim : Forma → ℕ
  | .una => 2 | .dos => 4 | .linea _ => 3 | .cuatro _ => 3

theorem di_dimCuatro (φ : Forma) : di_dim φ ≤ 4 := by cases φ <;> simp [di_dim]

def di_hueco (φ : Forma) (j : Fin (di_dim φ)) : Fin 4 := Fin.castLE (di_dimCuatro φ) j

/-- Lo que sube cada coordenada cuando todas las casillas suben una fila, y cuando suben una columna. -/
def di_sube (φ : Forma) (i : Fin 4) : ℤ := if i = 0 ∨ (φ = .dos ∧ i = 2) then 1 else 0
def di_corre (φ : Forma) (i : Fin 4) : ℤ := if i = 1 ∨ (φ = .dos ∧ i = 3) then 1 else 0

variable {D : Diagrama} {φ : Forma} {ρ : Fin D.q → ℕ}

def di_carta (φ : Forma) (ρ : Fin D.q → ℕ) : di_Carta D where
  d := di_dim φ
  fil := fun i j => (φ.casilla (ρ i) (di_e (di_hueco φ j))).1
  col := fun i j => (φ.casilla (ρ i) (di_e (di_hueco φ j))).2
  sube := fun j => di_sube φ (di_hueco φ j)
  corre := fun j => di_corre φ (di_hueco φ j)

/-- Lo que da `LeyForma` de un diagrama, con las etiquetas libres contadas. -/
structure di_DeForma (D : Diagrama) (φ : Forma) (ρ : Fin D.q → ℕ) : Prop where
  menor : ∀ i, ρ i < φ.raices
  todas : ∀ k < φ.raices, ∃ i, ρ i = k
  cumple : ∀ pos, Cumple D pos ↔ ∃ x, ∀ i, pos i = φ.casilla (ρ i) x
  libres : φ ≠ .una → IsEmpty (di_L D)
  una : φ = .una → Subsingleton (di_L D)

/-! ## 1. La casilla de cada sitio -/

theorem di_sumaBase (φ : Forma) {k : ℕ} (hk : k < φ.raices) (w : Fin 4 → ℤ) :
    ∑ j, (φ.casilla k (di_e (di_hueco φ j))).1 * w (di_hueco φ j) = (φ.casilla k w).1 ∧
      ∑ j, (φ.casilla k (di_e (di_hueco φ j))).2 * w (di_hueco φ j) = (φ.casilla k w).2 := by
  have h2 (f : Fin 2 → ℤ) : ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two f
  have h3 (f : Fin 3 → ℤ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  have h4 (f : Fin 4 → ℤ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  have e (i j : Fin 4) : di_e i j = if j = i then 1 else 0 := rfl
  rcases φ with _ | _ | F | (_ | _) <;> simp only [Forma.raices] at hk <;> interval_cases k <;>
    (try cases F) <;> constructor <;> first
      | refine (h2 _).trans ?_
      | refine (h3 _).trans ?_
      | refine (h4 _).trans ?_
  all_goals
    simp only [Forma.casilla,rumbo,e]
    simp (decide := true) only [di_hueco,Fin.castLE]
    norm_num
  all_goals rfl

/-- Los valores de las etiquetas, prolongados por cero a cuatro coordenadas. -/
def di_llena (φ : Forma) (y : Fin (di_dim φ) → ℤ) (i : Fin 4) : ℤ := if h : i.val < di_dim φ then y ⟨i,h⟩ else 0

theorem di_llenaVale (y : Fin (di_dim φ) → ℤ) (j : Fin (di_dim φ)) : di_llena φ y (di_hueco φ j) = y j :=
  dif_pos j.isLt

section Carta
variable (h : di_DeForma D φ ρ)
include h

theorem di_cartaCas (i : Fin D.q) (w : Fin 4 → ℤ) :
    (di_carta φ ρ).cas i (fun j => w (di_hueco φ j)) = φ.casilla (ρ i) w :=
  Prod.ext (di_sumaBase φ (h.menor i) w).1 (di_sumaBase φ (h.menor i) w).2

theorem di_cartaLlena (i : Fin D.q) (y : Fin (di_dim φ) → ℤ) :
    (di_carta φ ρ).cas i y = φ.casilla (ρ i) (di_llena φ y) := by
  rw [← di_cartaCas h]
  exact congrArg _ (funext fun j => (di_llenaVale y j).symm)

/-- La carta de una forma es buena. -/
theorem di_cartaBuena : (di_carta φ ρ).Buena where
  une := fun F i i' hu j => (h.cumple _).mpr ⟨di_e (di_hueco φ j),fun _ => rfl⟩ F i i' hu
  llega := fun pos hp => by
    obtain ⟨x,hx⟩ := (h.cumple pos).mp hp
    exact ⟨fun j => x (di_hueco φ j),fun i => (hx i).trans (di_cartaCas h i x).symm⟩
  unica := fun y y' he => by
    have r (k : ℕ) (hk : k < φ.raices) : φ.casilla k (di_llena φ y) = φ.casilla k (di_llena φ y') := by
      obtain ⟨i,rfl⟩ := h.todas k hk
      rw [← di_cartaLlena h,← di_cartaLlena h]
      exact he i
    have fin (i : Fin 4) (hi : i.val < di_dim φ) : di_llena φ y i = di_llena φ y' i := by
      generalize di_llena φ y = w at r ⊢
      generalize di_llena φ y' = w' at r ⊢
      have r0 := r 0 (by cases φ <;> simp [Forma.raices])
      by_cases hu : 1 < φ.raices
      · have r1 := r 1 hu
        rcases φ with _ | _ | F | (_ | _) <;> (try cases F) <;>
          simp only [Forma.casilla,Forma.raices,rumbo,di_dim,Prod.mk.injEq] at r0 r1 hi hu <;>
          fin_cases i <;> simp at hi ⊢ <;> omega
      · cases φ <;> simp only [Forma.casilla,Forma.raices,di_dim,Prod.mk.injEq] at r0 hi hu <;>
          fin_cases i <;> simp at hi hu ⊢ <;> omega
    funext j
    have := fin (di_hueco φ j) j.isLt
    rwa [di_llenaVale,di_llenaVale] at this
  caja := fun n y hy => by
    have r (k : ℕ) (hk : k < φ.raices) : (0 ≤ (φ.casilla k (di_llena φ y)).1 ∧
        (φ.casilla k (di_llena φ y)).1 < n) ∧ 0 ≤ (φ.casilla k (di_llena φ y)).2 ∧
          (φ.casilla k (di_llena φ y)).2 < n := by
      obtain ⟨i,rfl⟩ := h.todas k hk
      rw [← di_cartaLlena h]
      exact hy i
    have fin (i : Fin 4) (hi : i.val < di_dim φ) : |di_llena φ y i| ≤ 2*n := by
      generalize di_llena φ y = w at r ⊢
      have r0 := r 0 (by cases φ <;> simp [Forma.raices])
      rw [abs_le]
      by_cases hu : 1 < φ.raices
      · have r1 := r 1 hu
        rcases φ with _ | _ | F | (_ | _) <;> (try cases F) <;>
          simp only [Forma.casilla,Forma.raices,rumbo,di_dim] at r0 r1 hi hu <;>
          fin_cases i <;> simp at hi ⊢ <;> omega
      · cases φ <;> simp only [Forma.casilla,Forma.raices,di_dim] at r0 hi hu <;>
          fin_cases i <;> simp at hi hu ⊢ <;> omega
    intro j
    have := fin (di_hueco φ j) j.isLt
    rwa [di_llenaVale] at this
  bloque := fun i => by
    have k := h.menor i
    constructor
    · refine (di_cartaCas h i (di_sube φ)).trans ?_
      generalize ρ i = m at k ⊢
      rcases φ with _ | _ | F | (_ | _) <;> simp only [Forma.raices] at k <;> interval_cases m <;>
        simp [Forma.casilla,di_sube]
    · refine (di_cartaCas h i (di_corre φ)).trans ?_
      generalize ρ i = m at k ⊢
      rcases φ with _ | _ | F | (_ | _) <;> simp only [Forma.raices] at k <;> interval_cases m <;>
        simp [Forma.casilla,di_corre]

end Carta

end
end ReinasTercero
