import ReinasCatalogo.Bloque
import ReinasCatalogo.Lectura
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! El propagador restringido es único en el germen del origen. -/
namespace ReinasCatalogo.Canonico
open ReinasCatalogo.Masa ReinasComponentes.Llegada Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2200

variable {s k : ℕ}

def axial (Y : Fin k → Fin k → ℝ) : Matrix (Lado k) (Lado k) ℂ :=
  Matrix.of fun i j => match i,j with
  | .inl r,.inr c => (centrada Y (r,c) : ℂ)
  | .inr c,.inl r => (centrada Y (r,c) : ℂ)
  | _,_ => 0

theorem nula (Y : Fin k → Fin k → ℝ) (i : Lado k) : axial Y i i = 0 := by
  cases i <;> rfl

def libre (A : Matrix (Lado k) (Lado k) ℂ) (z : ℂ) :=
  (1 + z • A)⁻¹ * (z • A)

theorem resuelto (A : Matrix (Lado k) (Lado k) ℂ)
    (G : ℂ → Matrix (Lado k) (Lado k) ℂ)
    (h : ∀ i j, ∀ᶠ z : ℂ in 𝓝 0, G z i j =
      z * (A i j - ∑ t, A i t * G z t j)) : G =ᶠ[𝓝 0] libre A := by
  have hm : Continuous (fun z : ℂ => (1 : Matrix (Lado k) (Lado k) ℂ) + z • A) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hu : ∀ᶠ z : ℂ in 𝓝 0, (1 + z • A).det ≠ 0 :=
    hm.matrix_det.continuousAt.eventually_ne (by simp : (1 + (0:ℂ) • A).det ≠ 0)
  have hall : ∀ᶠ z : ℂ in 𝓝 0, ∀ i j, G z i j = z * (A i j - ∑ t, A i t * G z t j) :=
    eventually_all.mpr (fun i => eventually_all.mpr (h i))
  filter_upwards [hu,hall] with z hz hh
  have hh' : (1 + z • A) * G z = z • A := by
    rw [add_mul,one_mul,smul_mul_assoc]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    rw [hh i j]
    ring
  unfold libre
  calc
    G z = (1 + z • A)⁻¹ * ((1 + z • A) * G z) := by
      rw [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz),one_mul]
    _ = _ := by rw [hh']

theorem suma {e : Lado k → Lado s} {w : Lado s → ℂ}
    (hi : Function.Injective e) (hw : Bloque.carga e w) (u v : Lado s → ℂ) :
    (∑ t, u t * w t * v t) = ∑ i, u (e i) * v (e i) := by
  have hs : univ.image e ⊆ univ := subset_univ _
  rw [← sum_subset hs, sum_image hi.injOn]
  · exact sum_congr rfl fun i _ => by rw [hw.1,mul_one]
  intro i _ hn
  have hh : i ∉ Set.range e := fun ⟨j,hj⟩ => hn (mem_image.mpr ⟨j,mem_univ _,hj⟩)
  rw [hw.2 i hh,mul_zero,zero_mul]

theorem unico (Y : Fin k → Fin k → ℝ) {e : Lado k → Lado s} {w : Lado s → ℂ}
    (hi : Function.Injective e) (hw : Bloque.carga e w)
    (A : Lado s → Lado s → ℂ) (K : ℂ → Lado s → Lado s → ℂ)
    (ha : ∀ i j, A (e i) (e j) = axial Y i j)
    (hk : ∀ i j, ∀ᶠ z : ℂ in 𝓝 0,
      K z i j = z * (A i j - ∑ t, A i t * w t * K z t j)) :
    (fun z => Matrix.of (fun i j => K z (e i) (e j))) =ᶠ[𝓝 0] libre (axial Y) := by
  apply resuelto
  intro i j
  filter_upwards [hk (e i) (e j)] with z hz
  have hsum := suma hi hw (A (e i)) (fun t => K z t (e j))
  simp only [Matrix.of_apply]
  rw [hz,hsum]
  simp only [ha]

theorem lectura {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (j : ℕ) :
    Lectura.lee j f = Lectura.lee j g := by
  induction j generalizing f g with
  | zero => exact h.self_of_nhds
  | succ j ih =>
    apply ih (f:=dslope f 0) (g:=dslope g 0)
    filter_upwards [h] with z hz
    by_cases he : z = 0
    · subst z
      rw [dslope_same,dslope_same,h.deriv_eq]
    apply mul_left_cancel₀ he
    rw [Lectura.diferencia,Lectura.diferencia,hz,h.self_of_nhds]

end
end ReinasCatalogo.Canonico
