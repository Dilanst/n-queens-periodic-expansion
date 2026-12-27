import ReinasEstabilidad.NewtonMeta

namespace ReinasEstabilidad
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

def covector (V : Submodule ℝ (ι → ℝ)) (b : ι → ℝ) : V →ₗ[ℝ] ℝ where
  toFun v := ∑ i, b i * v.val i
  map_add' u v := by
    change (∑ i, b i * (u.val i + v.val i)) = _
    simp only [mul_add, sum_add_distrib]
  map_smul' r u := by
    change (∑ i, b i * (r * u.val i)) = r * ∑ i, b i * u.val i
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def gram (V : Submodule ℝ (ι → ℝ)) (w : ι → ℝ) : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) where
  toFun u := covector V (fun i => w i * u.val i)
  map_add' u v := by
    apply LinearMap.ext
    intro z
    change (∑ i, w i * (u.val i + v.val i) * z.val i) =
      (∑ i, w i * u.val i * z.val i) + ∑ i, w i * v.val i * z.val i
    simp only [mul_add,add_mul,sum_add_distrib]
  map_smul' r u := by
    apply LinearMap.ext
    intro z
    change (∑ i, w i * (r * u.val i) * z.val i) = r * ∑ i, w i * u.val i * z.val i
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

/-- Al evaluar contra el vector del núcleo se obtiene una suma de cuadrados
con coeficientes positivos, incluso cuando V no ocupa todo el espacio. -/
theorem gramInyectiva (V : Submodule ℝ (ι → ℝ)) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Function.Injective (gram V w) := by
  intro u v he
  let d := u - v
  have hd : gram V w d = 0 := by rw [show d = u-v by rfl, map_sub, he, sub_self]
  have h : (∑ i, w i * d.val i * d.val i) = 0 := LinearMap.congr_fun hd d
  simp only [mul_assoc, ← sq] at h
  have hp (i : ι) (_ : i ∈ univ) : 0 ≤ w i * (d.val i)^2 :=
    mul_nonneg (hw i).le (sq_nonneg _)
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext i
  have h0 := (sum_eq_zero_iff_of_nonneg hp).mp h i (mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (hw i).ne')

theorem gramBiyectiva (V : Submodule ℝ (ι → ℝ)) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Function.Bijective (gram V w) := by
  have hd : Module.finrank ℝ V = Module.finrank ℝ (V →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hi := gramInyectiva V w hw
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

/-- Newton equivale a resolver la forma de Gram con el término constante
trasladado al segundo miembro. No hace falta suponer que y pertenece a V. -/
theorem ecuacionGram (V : Submodule ℝ (ι → ℝ)) (w b y : ι → ℝ) (s : V) :
    PasoNewton V w b y s.val ↔
      gram V (fun i => w i * Real.exp (y i)) s =
      covector V (fun i => b i - w i * Real.exp (y i) * (1 - y i)) := by
  have balance (t : V) :
      (∑ i, w i * (Real.exp (y i) + Real.exp (y i) * (s.val i - y i)) * t.val i) -
        (∑ i, b i * t.val i) =
      gram V (fun i => w i * Real.exp (y i)) s t -
        covector V (fun i => b i - w i * Real.exp (y i) * (1 - y i)) t := by
    change _ = (∑ i, w i * Real.exp (y i) * s.val i * t.val i) -
      ∑ i, (b i - w i * Real.exp (y i) * (1 - y i)) * t.val i
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  constructor
  · intro h
    apply LinearMap.ext
    intro t
    exact sub_eq_zero.mp ((balance t).symm.trans (sub_eq_zero.mpr (h.2 t.val t.property)))
  · intro h
    refine ⟨s.property,?_⟩
    intro t ht
    exact sub_eq_zero.mp ((balance ⟨t,ht⟩).trans
      (sub_eq_zero.mpr (LinearMap.congr_fun h _)))

theorem proyeccion : LeyProyeccion := by
  intro ι _ V w b y hw
  have h := gramBiyectiva V (fun i => w i * Real.exp (y i))
    (fun i => mul_pos (lt_of_lt_of_le zero_lt_one (hw i)) (Real.exp_pos _))
  obtain ⟨s,hs⟩ := h.2 (covector V (fun i => b i - w i * Real.exp (y i) * (1 - y i)))
  refine ⟨s.val,(ecuacionGram V w b y s).mpr hs,?_⟩
  intro t ht
  have he := (ecuacionGram V w b y ⟨t,ht.1⟩).mp ht
  exact congrArg Subtype.val (h.1 (he.trans hs.symm))

end
end ReinasEstabilidad
