import Elemental
import ExistenciaC2
open Finset ReinasExistencia
theorem legalIff {n : ℕ} (x : Equiv.Perm (Fin n)) : Legal x ↔ Elemental.Correcta (x : Fin n → Fin n) := by
  constructor
  · intro h i j hij
    have := h i j hij
    unfold distancia at this
    exact ⟨fun e => hij (x.injective e),by constructor <;> intro e <;> omega⟩
  · intro h i j hij
    have := h i j hij
    have hv : (x i).val ≠ (x j).val := fun e => this.1 (Fin.ext e)
    have hw : i.val ≠ j.val := fun e => hij (Fin.ext e)
    unfold distancia
    omega

/-- La cuenta del proyecto es la elemental. -/
theorem mismaCuenta (n : ℕ) : Q n = (Elemental.cuenta n : ℝ) := by
  classical
  unfold Q Elemental.cuenta soluciones
  congr 1
  refine card_bij (fun x _ i => x i) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(legalIff x).mp (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact Equiv.ext (congrFun h)
  · intro x hx
    have h := (mem_filter.mp hx).2
    have hi : Function.Injective x := fun i j e => by
      by_contra hij
      exact (h i j hij).1 e
    refine ⟨Equiv.ofBijective x (Finite.injective_iff_bijective.mp hi),mem_filter.mpr ⟨mem_univ _,
      (legalIff _).mpr h⟩,rfl⟩

/-- Recuento por permutaciones, decidible. -/
theorem porPermutaciones (n : ℕ) :
    Q n = ((univ.filter fun x : Equiv.Perm (Fin n) => Elemental.Correcta (x : Fin n → Fin n)).card : ℝ) := by
  classical
  unfold Q soluciones
  congr 1
  convert rfl using 3
  exact funext fun x => propext (legalIff x).symm

example : Q 0 = 1 := by rw [porPermutaciones]; norm_cast
example : Q 1 = 1 := by rw [porPermutaciones]; norm_cast
example : Q 2 = 0 := by rw [porPermutaciones]; norm_cast
example : Q 3 = 0 := by rw [porPermutaciones]; norm_cast
theorem q4 : Q 4 = 2 := by rw [porPermutaciones]; norm_cast
theorem q5 : Q 5 = 10 := by
  rw [porPermutaciones]
  have : (univ.filter fun x : Equiv.Perm (Fin 5) => Elemental.Correcta (x : Fin 5 → Fin 5)).card = 10 := by
    decide +kernel
  rw [this]; norm_num
theorem q6 : Q 6 = 4 := by
  rw [porPermutaciones]
  have : (univ.filter fun x : Equiv.Perm (Fin 6) => Elemental.Correcta (x : Fin 6 → Fin 6)).card = 4 := by
    decide +kernel
  rw [this]; norm_num
#print axioms mismaCuenta
#print axioms q4
#print axioms q6
