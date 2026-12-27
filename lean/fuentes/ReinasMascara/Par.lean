import ReinasMascara.MinimoMeta
namespace ReinasMascara
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
open Filter
open scoped Topology
variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {x : Fin s → ℝ} {g : Fin r → ℝ} {δ γ : ℝ}

/-- La misma doble suma se lee sobre átomos y sobre líneas retenidas. -/
theorem parMargen (h : ∀ i ∈ I, a i ⊆ J) (y : Fin s → ℝ) (v : Fin r → ℝ) :
    (∑ i ∈ I, y i * lectura a v i) = ∑ j ∈ J, margen a I y j * v j := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ a i then y i * v j else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      have he : (J.filter fun j => j ∈ a i) = a i := by
        ext j
        exact mem_filter.trans ⟨fun q => q.2,fun q => ⟨h i hi q,q⟩⟩
      rw [←sum_filter,he,lectura,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro j _
      rw [margen,←sum_filter,sum_mul]


end
end ReinasMascara
