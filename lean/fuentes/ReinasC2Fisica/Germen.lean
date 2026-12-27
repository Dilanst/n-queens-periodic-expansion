import ReinasC2Fisica.Ancla
import ReinasContraccion.Junta
import ReinasContraccion.Vacio

/-! Artículo 6, A4a. En el menor de tamaño vivo s, los dos márgenes
bastan para el germen. La identidad finita de Junta incluye los grados
cero, uno y dos, sin condiciones sobre el truncamiento q. -/
namespace ReinasC2Fisica.Ancla
open ReinasCatalogo ReinasCatalogo.Masa ReinasTransferencias ReinasNudos
open ReinasInserta ReinasComponentes.Llegada ReinasDiscos.Ancla
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 2800

variable {s : ℕ} (D : Fin s → Fin s → ℝ)

/-- La divisibilidad es tres órdenes mejor que la pedida en la carta. -/
theorem restoGermen (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (q : ℕ) :
    DivisibleOrigen (q+3) (fun z => parcialesZ D z -
      Piernas.S (fun _ : Lado s => (1:ℂ)) (Wick.propagador D z) (raiz D z) q) := by
  have hp (z : ℂ) (i j : Lado s) :
      Wick.propagador D z i j = z * Matriz.R D z i j := by
    unfold Wick.propagador Canonico.libre Matriz.R Matriz.O
    rw [mul_smul_comm]
    rfl
  have h₁ (i j : Lado s) : DivisibleOrigen 1 (fun z => Wick.propagador D z i j) := by
    refine ⟨fun z => Matriz.R D z i j,(Matriz.regular D i j).differentiableAt,
      Eventually.of_forall fun z => ?_⟩
    simpa only [pow_one] using hp z i j
  have hr (i j : Lado s) : AnalyticAt ℂ (fun z => Wick.propagador D z i j) 0 := by
    simp_rw [hp]
    exact analyticAt_id.fun_mul (Matriz.regular D i j)
  let w := fun _ : Lado s => (1:ℂ)
  have hS (a : ℕ) :
      AnalyticAt ℂ (fun z => Piernas.S w (Wick.propagador D z) (raiz D z) a) 0 :=
    Piernas.regularS (w:=fun _ => w) (K:=Wick.propagador D) (fun _ => analyticAt_const)
      hr (Matriz.raizRegular D) a
  have hZ : AnalyticAt ℂ (parcialesZ D) 0 := by
    unfold parcialesZ
    apply Finset.analyticAt_sum
    intro i _
    exact ((show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id).fun_pow _).fun_mul analyticAt_const
  refine Lectura.suficiente hZ (hS q) ?_
  intro j hj
  have htail := Corte.cola w (K:=Wick.propagador D) h₁
    (ReinasContraccion.Vacio.diagonal D) (Matriz.raizRegular D).differentiableAt
    (show j-2 ≤ q by omega)
  have hs := Lectura.necesaria (hS q) (hS (j-2)) htail j (by omega)
  refine Eq.trans ?_ hs.symm
  change Lectura.lee j (parcialesZ D) = Matriz.precio D j
  rw [Wick.algebraico,ReinasContraccion.Junta.identidad D hf hc,Wick.lectura]

theorem germenFisico (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (q : ℕ) :
    ReinasEtiquetas.Comun.Germen q D (fun z =>
      Piernas.S (fun _ : Lado s => (1:ℂ))
        (Canonico.libre (Canonico.axial D) z) (raiz D z) q) :=
  ⟨ReinasCatalogo.Gauss.campos hf hc, Corte.baja (Nat.le_add_right q 3) (restoGermen D hf hc q)⟩

end
end ReinasC2Fisica.Ancla
