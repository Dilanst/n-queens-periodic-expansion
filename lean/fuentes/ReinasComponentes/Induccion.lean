import ReinasUnica
namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}


/-- Dos leyes finitas en el mismo rectángulo. La extracción de una inserción
    consume un nombre. El corte de la marca puede consumir cero. -/
def Inserta (N G : ℕ) (A : Dos) (Y : Serie2) : Prop :=
  ∀ a < N, ∀ g ≤ G, ((a:ℂ)+1)*Y (a+1) g =
    ∑ i ∈ range (a+1), ((i:ℂ)+1)*estrella (lee A (i+1)) (Y (a-i)) g

def Une (N G : ℕ) (B : Dos) (Y Z : Serie2) : Prop :=
  ∀ a ≤ N, ∀ g ≤ G, Z a g = prodZ (lee B) Y a g

theorem insertaUnica {F : Serie2} (hf : Inserta N G A F) (hy : Inserta N G A Y)
    (h0 : ∀ g ≤ G, F 0 g = Y 0 g) (a : ℕ) (ha : a ≤ N) (g : ℕ) (hg : g ≤ G) :
    F a g = Y a g := by
  induction a using Nat.strong_induction_on generalizing g with
  | h a ih =>
    cases a with
    | zero => exact h0 _ hg
    | succ a =>
      apply mul_left_cancel₀ (show (a:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero a)
      rw [hf a ha g hg,hy a ha g hg]
      refine sum_congr rfl fun i hi => ?_
      unfold estrella
      apply congrArg (((i:ℂ)+1)*·)
      refine sum_congr rfl fun k hk => ?_
      rw [ih (a-i) (by omega) (by omega) (g-k) (by omega)]

def leeVacio (N : ℕ) (A B : Dos) (Y : Serie2) (a g : ℕ) : ℂ :=
  (∑ u, pesoSin N (Canon.carga N false) (Canon.peso N A B) (Canon.libre Y) a u g) /
    (a.factorial:ℂ)

def leeMarca (N : ℕ) (A B : Dos) (Y : Serie2) (a g : ℕ) : ℂ :=
  (∑ u, pesoUna N (Canon.carga N false) (Canon.carga N true) (Canon.peso N A B)
    (Canon.libre Y) a u g) / (a.factorial:ℂ)

theorem leyDelVacio (N G : ℕ) (A B : Dos) (Y : Serie2) :
    Inserta N G A (leeVacio N A B Y) := by
  unfold Inserta
  refine porInsercion (U:=fun i => lee A (i+1))
    (desmontaInsercion N G (Canon.carga N false) (Canon.peso N A B) (Canon.libre Y)) ?_ ?_
  · intro a ha g hg
    rw [leeVacio,mul_div_cancel₀ _ (show (a.factorial:ℂ) ≠ 0 by
      exact_mod_cast Nat.factorial_ne_zero a)]
  · intro i hi g hg
    exact Canon.unaRaiz false A B i (i+1) g hi (fun j => Canon.carga N false (j+1))
      (fun _ => Iff.rfl)

theorem recuperaVacio (B : Dos) (h : Inserta N G A Y) (a : ℕ) (ha : a ≤ N)
    (g : ℕ) (hg : g ≤ G) :
    (∑ u, pesoSin N (Canon.carga N false) (Canon.peso N A B) (Canon.libre Y) a u g) =
      (a.factorial:ℂ)*Y a g := by
  have e := insertaUnica (leyDelVacio N G A B Y) h (by
    intro k hk
    rw [leeVacio,Canon.sinNombres,Nat.factorial_zero,Nat.cast_one,one_mul,div_one]) a ha g hg
  rw [leeVacio,div_eq_iff (show (a.factorial:ℂ) ≠ 0 by
    exact_mod_cast Nat.factorial_ne_zero a),mul_comm] at e
  exact e

/-- La segunda suma se reduce por el corte de la raíz con marca. No se
    repite la enumeración de los componentes sin marca. -/
theorem deLasDos (h : Inserta N G A Y) (k : Une N G B Y Z) :
    Canon.Coincide N G A B Y Z := by
  have h0 := recuperaVacio B h
  refine ⟨h0,?_⟩
  have e := porMarca (Y₁:=leeMarca N A B Y) (V:=lee B)
    (desmontaMarca N G (Canon.carga N false) (Canon.carga N true)
      (Canon.peso N A B) (Canon.libre Y)) h0
    (by
      intro a ha g hg
      rw [leeMarca,mul_div_cancel₀ _ (show (a.factorial:ℂ) ≠ 0 by
        exact_mod_cast Nat.factorial_ne_zero a)])
    (fun i hi g _ => Canon.unaRaiz true A B i i g hi (Canon.carga N true) (fun _ => Iff.rfl))
  intro a ha g hg
  have ee := (e a ha g hg).trans (k a ha g hg).symm
  rw [leeMarca,div_eq_iff (show (a.factorial:ℂ) ≠ 0 by
    exact_mod_cast Nat.factorial_ne_zero a),mul_comm] at ee
  exact ee

theorem leyesIff :
    Canon.Coincide N G A B Y Z ↔ Inserta N G A Y ∧ Une N G B Y Z := by
  constructor
  · rintro ⟨h0,h1⟩
    exact ⟨porInsercion (U:=fun i => lee A (i+1))
      (desmontaInsercion N G (Canon.carga N false) (Canon.peso N A B) (Canon.libre Y)) h0
      (fun i hi g _ => Canon.unaRaiz false A B i (i+1) g hi
        (fun j => Canon.carga N false (j+1)) (fun _ => Iff.rfl)),
      porMarca (V:=lee B)
        (desmontaMarca N G (Canon.carga N false) (Canon.carga N true)
          (Canon.peso N A B) (Canon.libre Y)) h0 h1
        (fun i hi g _ => Canon.unaRaiz true A B i i g hi
          (Canon.carga N true) (fun _ => Iff.rfl))⟩
  · exact fun h => deLasDos h.1 h.2
end
end ReinasComponentes
