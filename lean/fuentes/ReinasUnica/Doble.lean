import ReinasMarca
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open PowerSeries

abbrev Aux := PowerSeries ℂ
abbrev Dos := PowerSeries Aux
abbrev dz := PowerSeries.derivative Aux
def fija : ℂ →+* Dos := (C Aux).comp (C ℂ)
def dos (f : Serie2) : Dos :=
  PowerSeries.mk fun a => PowerSeries.mk (f a)
def lee (X : Dos) (a g : ℕ) : ℂ := coeff ℂ g (coeff Aux a X)

theorem leeDos (f : Serie2) (a g : ℕ) : lee (dos f) a g = f a g := by
  rw [lee,dos,coeff_mk,coeff_mk]

theorem dosLee (X : Dos) : dos (lee X) = X := by
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  intro g
  exact leeDos (lee X) a g

theorem extDos {X Y : Dos} (h : ∀ a g, lee X a g = lee Y a g) : X = Y := by
  rw [← dosLee X,← dosLee Y,show lee X = lee Y from funext fun a => funext (h a)]

theorem leeCero (a g : ℕ) : lee 0 a g = 0 := by rw [lee,map_zero,map_zero]
theorem leeUno (a g : ℕ) : lee 1 a g = if a = 0 ∧ g = 0 then 1 else 0 := by
  rw [lee,coeff_one]
  by_cases h : a = 0 <;> simp [h,coeff_one]

theorem leeSuma (X Y : Dos) (a g : ℕ) : lee (X+Y) a g = lee X a g + lee Y a g := by
  simp only [lee,map_add]

theorem leeResta (X Y : Dos) (a g : ℕ) : lee (X-Y) a g = lee X a g - lee Y a g := by
  simp only [lee,map_sub]

theorem leeFin {ι : Type*} (s : Finset ι) (F : ι → Dos) (a g : ℕ) :
    lee (∑ i ∈ s, F i) a g = ∑ i ∈ s, lee (F i) a g := by
  simp only [lee,map_sum]

theorem leeFija (x : ℂ) (X : Dos) (a g : ℕ) :
    lee (fija x * X) a g = x * lee X a g := by
  change coeff ℂ g (coeff Aux a (C Aux (C ℂ x)*X)) = _
  rw [coeff_C_mul,coeff_C_mul]
  rfl

theorem leeD (X : Dos) (a g : ℕ) :
    lee (dz X) a g = ((a:ℂ)+1) * lee X (a+1) g := by
  unfold lee dz
  rw [coeff_derivative,show (a:Aux)+1 = C ℂ ((a:ℂ)+1) by rw [map_add,map_natCast,map_one],
    coeff_mul_C,mul_comm]

theorem leePor (X Y : Dos) (a g : ℕ) :
    lee (X*Y) a g = ∑ i ∈ range (a+1), estrella (lee X i) (lee Y (a-i)) g := by
  unfold lee estrella
  rw [coeff_mul,map_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem dosConv (f h : Serie2) : dos (conv f h) = dos f * dos h := by
  apply extDos
  intro a g
  simp only [leeDos,leePor,estrella,conv]

def Cerca (N G : ℕ) (X Y : Dos) : Prop :=
  ∀ a < N, ∀ g ≤ G, lee X a g = lee Y a g

variable {N G : ℕ} {F H J : Dos}

theorem Cerca.refl (X : Dos) : Cerca N G X X := fun _ _ _ _ => rfl
theorem Cerca.sim (h : Cerca N G F H) : Cerca N G H F :=
  fun a ha g hg => (h a ha g hg).symm
theorem Cerca.trans (u : Cerca N G F H) (v : Cerca N G H J) : Cerca N G F J :=
  fun a ha g hg => (u a ha g hg).trans (v a ha g hg)

theorem Cerca.baja (h : Cerca (N+1) G F H) : Cerca N G F H :=
  fun a ha g hg => h a (by omega) g hg

theorem Cerca.deriva (h : Cerca (N+1) G F H) : Cerca N G (dz F) (dz H) := by
  intro a ha g hg
  rw [leeD,leeD,h (a+1) (by omega) g hg]

theorem Cerca.por (h : Cerca N G F H) (R : Dos) : Cerca N G (F*R) (H*R) := by
  intro a ha g hg
  rw [leePor,leePor]
  refine sum_congr rfl fun i hi => ?_
  unfold estrella
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [h i (by omega) j (by omega)]

theorem Cerca.mas {X Y : Dos} (h : Cerca N G F H) (e : Cerca N G X Y) :
    Cerca N G (F+X) (H+Y) := by
  intro a ha g hg
  rw [leeSuma,leeSuma,h a ha g hg,e a ha g hg]

theorem leePorD (Z F : Dos) (a g : ℕ) :
    lee (dz F * Z) a g =
      ∑ i ∈ range (a+1), ((i:ℂ)+1) * estrella (lee F (i+1)) (lee Z (a-i)) g := by
  rw [leePor]
  refine sum_congr rfl fun i _ => ?_
  simp only [estrella, leeD, mul_sum,mul_assoc]

end
end ReinasUnica
