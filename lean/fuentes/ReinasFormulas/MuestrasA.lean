import ReinasFormulas.Comun
import ReinasTercero.Cierre3
import ReinasTercero.DoceValorD
import ReinasTercero.Filas3B
import ReinasCoste.Malla

/-! # Muestras, parte A: la tabla de la raíz y la media en las casillas

La raíz es regular (`leyMasasRegular`) y está a distancia O(1/n²) del perfil en los centros (`co_raizCerca`); el
perfil es lipschitziano. La media en las casillas es la red de una casilla sin igualdades de `mallaCasillas`. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasExistencia
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-! ## 1. La raíz -/

/-- La raíz está muestreada por el perfil físico. -/
theorem leyRaizMuestra : LeyRaizMuestra := by
  obtain ⟨P,hP,_,a,N,ha,h⟩ := co_raizCerca
  obtain ⟨B,q,hq,e⟩ := dv_envuelve hP false
  have hB : 0 ≤ B := zero_le_one.trans hq.uno
  refine ⟨leyMasasRegular,pP P,⟨B,fun x y x' y' hx hy hx' hy' => ?_⟩,a,N,ha,fun n hn hp i j => h n hn hp i j⟩
  have e1 : pP P x y = q x y := e x hx y hy
  have e2 : pP P x' y' = q x' y' := e x' hx' y' hy'
  rw [e1,e2]
  exact hq.lip x' y' x y

/-! ## 2. La media en las casillas -/

/-- La red de una casilla. -/
def mu_red : RedCasillas where
  c := 1
  a := 0
  ecs := []
  r := 1
  lee := fun _ => 0
  peso := 1
  d := 2

theorem mu_redBien : mu_red.Bien := by
  refine ⟨?_,fun E hE => absurd hE List.not_mem_nil⟩
  have : mu_red.rango = 0 := by
    unfold RedCasillas.rango
    haveI : IsEmpty (Fin mu_red.ecs.length) := (inferInstance : IsEmpty (Fin 0))
    rw [Set.range_eq_empty,Submodule.span_empty]
    exact finrank_bot ℝ _
  rw [this]; rfl

theorem mu_redVale (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    mu_red.valorRC T n = (∑ i, ∑ j, T n i j)/(n:ℝ)^2 := by
  have hi : mu_red.indices n = univ := by
    unfold RedCasillas.indices
    exact filter_true_of_mem fun z _ E hE => absurd hE List.not_mem_nil
  unfold RedCasillas.valorRC ReinasExistencia.normalizada ReinasOperador.red
  rw [hi]
  change (∑ z : (Fin 1 → Fin n × Fin n) × (Fin 0 → Fin n), (1:ℝ) * ∏ _k : Fin 1, T n (z.1 0).1 (z.1 0).2)/
    (n:ℝ)^2 = _
  congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.prodUnique _ _).trans (Equiv.funUnique (Fin 1) _)) _ _ fun z => ?_
  simp

/-- La media en las casillas de una tabla muestreada tiene límite con error o(1/n). -/
theorem leyCasillasMuestra : LeyCasillasMuestra := by
  intro T hT
  obtain ⟨p,hp⟩ := hT.perfil
  obtain ⟨t,ht⟩ := mallaCasillas mu_red mu_redBien p T hp
  exact ⟨t,fc_plano_congr (fun n _ => mu_redVale T n) ht⟩

end
end ReinasTercero
#print axioms ReinasTercero.leyRaizMuestra
#print axioms ReinasTercero.leyCasillasMuestra
