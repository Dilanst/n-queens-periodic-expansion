import ReinasMalla.Inversa
import ControlMallas
import TrayectoriasK

/-! # Ensamblaje: las leyes de `MallaR8Meta` dan los dos enunciados originales, sin cambiarlos, y `TodosK`. -/
namespace ReinasMalla
open Finset Filter ReinasCoste ReinasConjunto ReinasExistencia ReinasFila.Fisico ReinasEnergia ReinasPuente
open ReinasTaylor ReinasGanancia
noncomputable section
open scoped Classical

/-- La tabla de la raíz está a distancia O(1/n²) del perfil muestreado. Es `casoFisico` y `tablaDeExacta`. -/
theorem raizCerca : ∃ P : Perfil, Fisico P ∧ ∃ (a : ℝ) (N : ℕ), 0 ≤ a ∧ ∀ n ≥ N, 0 < n →
    ∀ i j, |tablaRaiz n i j - peso P i j| ≤ a/(n:ℝ)^2 := by
  obtain ⟨P,X,C,hP,_,hC,hX⟩ := ReinasEstabilidad.casoFisico
  refine ⟨P,hP,C,128,hC,fun n hn hp i j => ?_⟩
  obtain ⟨h1,_,_,h2⟩ := hX n hn
  rw [tablaDeExacta hp (X n) h1 i j]
  exact h2 i j

/-- La inversa de la raíz. -/
theorem inversaRaiz (hI : LeyInversaMansa) (hM : LeyMasas) (F F' : Fam) :
    Mansa (nucleoZ (inversaFis tablaRaiz) F F') := by
  obtain ⟨P,hP,h⟩ := raizCerca
  exact mansaInversa (hI hP tablaRaiz hM h) F F'

/-- Primer enunciado original. -/
theorem mallasDiagramas (hS : LeySuma) (hI : LeyInversaMansa) (hM : LeyMasas) : MallasDiagramas := by
  refine RevisionMallas.diagramasIff.mpr fun j _ D hv hc hj p => ?_
  have h := diagramasDeSuma hS tablaRaiz hM.mansa (mansaCampo (inversaRaiz hI hM)) D
  obtain ⟨τ,hτ⟩ := RevisionMallas.diagramaPlano j D hv hc hj
  obtain ⟨M,hM'⟩ := eventually_atTop.mp RevisionMallas.tableroRaiz
  obtain ⟨N,hN⟩ := hτ 1 one_pos
  refine corteDeMansa (fun n => (n:ℝ)^j * valor (tableroFis n (tablaRaiz n)) D)
    ((mansa_n j).por h) ⟨1+|τ|,max M N,by positivity,fun n hn hp => ?_⟩ p
  have h1 := hN n (le_of_max_le_right hn) hp
  dsimp only at h1 ⊢
  rw [hM' n (le_of_max_le_left hn)] at h1
  have hp1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  rw [abs_mul,Nat.abs_cast] at h1
  have h2 := (le_mul_of_one_le_left (abs_nonneg _) hp1).trans h1
  calc _ = |((n:ℝ)^j * valor (tableroFis n (tablaRaiz n)) D - τ) + τ| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 le_rfl)

/-- Segundo enunciado original. -/
theorem mallasEstacionarias (hI : LeyInversaMansa) (hM : LeyMasas) (hE : LeyEstacionarias) :
    Mallas (estacionarios Efis Lfis bfis) := fun j hj p =>
  corteDeMansa _ (hE hM.mansa (inversaRaiz hI hM) j hj) (RevisionMallas.estacionariaAcotada j hj) p

/-- Los dos enunciados desde las cuatro leyes y las dos reducciones que quedan por demostrar. -/
theorem dosEnunciados (hS : LeySuma) (hD : LeyDebilFuerte) (hG : LeyGana) (hQ : LeyIteradas)
    (rM : ReduccionMasas) (rE : ReduccionEstacionarias) :
    Mallas (estacionarios Efis Lfis bfis) ∧ MallasDiagramas := by
  have hI : LeyInversaMansa := inversaMansa hS (potencias hD hG) hQ
  have hM : LeyMasas := rM hS (perfilManso hD) hI
  exact ⟨mallasEstacionarias hI hM (rE hS),mallasDiagramas hS hI hM⟩

/-- Con ellos sale la expansión a todo orden. -/
theorem todosK (hS : LeySuma) (hD : LeyDebilFuerte) (hG : LeyGana) (hQ : LeyIteradas)
    (rM : ReduccionMasas) (rE : ReduccionEstacionarias) : TodosK := by
  obtain ⟨h1,h2⟩ := dosEnunciados hS hD hG hQ rM rE
  exact ReinasOrdenK.expansion h1 h2

end
end ReinasMalla
#print axioms ReinasMalla.dosEnunciados
#print axioms ReinasMalla.todosK
