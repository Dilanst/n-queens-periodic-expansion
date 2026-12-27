import ReinasRefina.Acopla

namespace ReinasFirmada
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla ReinasRefina ReinasRefina.Centros
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

/-- Las columnas físicas representan clases. La fórmula para la acción
de una sección conserva el valor de esa sección en cada punto. -/
theorem seccionesPotencial (hN : nucleoFisicoJ P N) :
    Secciones N ReinasL2.Representa := by
  obtain ⟨hp,hH,hc,hq,hK⟩ := hN
  obtain ⟨_,_,_,d⟩ := datosFisicos hp
  unfold Secciones
  rw [hH,hc,hq,hK]
  exact ⟨d.resta,d.fila,d.accion⟩

theorem representaHoja (hp : Fisico P) :
    ReinasL2.Representa (areaHoja P) (ReinasL2.clase (areaHoja P)) := by
  letI : IsFiniteMeasure tab := ReinasL2.finita
  obtain ⟨B,_,h⟩ := cotaAreaHoja hp
  have hm : AEStronglyMeasurable (areaHoja P) tab := (medibleAreaHoja hp).aestronglyMeasurable
  apply ReinasL2.representaClase
  exact MemLp.of_bound hm B (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact h y)

theorem inversaPotencial (N : Nucleo Linea ReinasL2.Espacio) (v : ReinasL2.Espacio) :
    N.L v + N.K (N.L v) = v := by
  have e := LinearMap.congr_fun N.der v
  simpa only [Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply] using e

theorem adjuntoPotencial (N : Nucleo Linea ReinasL2.Espacio) (u v : ReinasL2.Espacio) :
    N.q u (N.L v) = N.q (N.L u) v := by
  calc
    _ = N.q (N.L u + N.K (N.L u)) (N.L v) := by rw [inversaPotencial]
    _ = N.q (N.L u) (N.L v + N.K (N.L v)) := by
      rw [map_add,LinearMap.add_apply,N.adj,map_add]
    _ = _ := by rw [inversaPotencial]

/-- Para cada x se empareja la fila J(x,·) con el área, y se pasa la
inversa autoadjunta al segundo argumento. -/
theorem formulaPotencial (hN : nucleoFisicoJ P N) (x : Linea) :
    potencial P N x = -(N.q (N.c x) (N.L (ReinasL2.clase (areaHoja P)))) := by
  have sec := seccionesPotencial hN
  have hj := (ReinasGanancia.caras N sec).2.2.1 x
  have he := (ReinasL2.integralClase hj (representaHoja hN.choose)).2
  have hq : N.q = innerₗ ReinasL2.Espacio := hN.choose_spec.2.2.1
  rw [← hq,map_neg,LinearMap.neg_apply,← adjuntoPotencial] at he
  exact he.symm

theorem representaCarga (hN : nucleoFisicoJ P N) :
    ReinasL2.Representa (fun y => areaHoja P y + potencial P N y)
      (N.L (ReinasL2.clase (areaHoja P))) := by
  let a := ReinasL2.clase (areaHoja P)
  have sec := seccionesPotencial hN
  have h := sec.1 _ _ _ _ (representaHoja hN.choose) (sec.2.2 (N.L a))
  have e : a - N.K (N.L a) = N.L a :=
    sub_eq_iff_eq_add.mpr (inversaPotencial N a).symm
  have eq : (fun y => areaHoja P y + potencial P N y) =
      (fun y => areaHoja P y - N.q (N.c y) (N.L a)) := by
    funext y
    rw [formulaPotencial hN,sub_eq_add_neg]
    <;> rfl
  rw [eq]
  rw [e] at h
  exact h

theorem parCarga (hN : nucleoFisicoJ P N) (x : Linea) :
    Integrable (fun y => N.H x y * (areaHoja P y + potencial P N y)) tab ∧
      N.q (N.c x) (N.L (ReinasL2.clase (areaHoja P))) =
        ∫ y, N.H x y * (areaHoja P y + potencial P N y) ∂tab := by
  have hq : N.q = innerₗ ReinasL2.Espacio := hN.choose_spec.2.2.1
  have hf : N.H x = (fun y => N.H y x) := funext (N.simH x)
  rw [hf,hq]
  exact ReinasL2.integralClase ((seccionesPotencial hN).2.1 x) (representaCarga hN)

theorem integrableCarga (hN : nucleoFisicoJ P N) (x : Linea) :
    Integrable (fun y => N.H x y * (areaHoja P y + potencial P N y)) tab :=
  (parCarga hN x).1

/-- Igualdad puntual, incluso en las diagonales y en las líneas extremas.
La igualdad entre representantes sólo se usa bajo el signo integral. -/
theorem ecuacionPotencial (hN : nucleoFisicoJ P N) (x : Linea) :
    potencial P N x = -(∫ y, N.H x y * (areaHoja P y + potencial P N y) ∂tab) := by
  rw [formulaPotencial hN x,(parCarga hN x).2]

/-- Un representante medible basta para integrar la carga. La integral
en la segunda variable no cambia para ningún valor de la primera. -/
theorem mediblePotencial (hN : nucleoFisicoJ P N) : Measurable (potencial P N) := by
  letI : IsFiniteMeasure tab := ReinasL2.finita
  let f := fun y => areaHoja P y + potencial P N y
  have hf : AEStronglyMeasurable f tab := (representaCarga hN).1.aestronglyMeasurable
  let g := hf.mk f
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hH : Measurable (fun p : Linea × Linea => N.H p.1 p.2) := by
    rw [hN.choose_spec.1]
    exact ReinasL2.medibleH hN.choose
  have hh : Measurable (fun p : Linea × Linea => N.H p.1 p.2 * g p.2) :=
    hH.mul (hg.comp measurable_snd)
  have eq : potencial P N = (fun x => -(∫ y, N.H x y * g y ∂tab)) := by
    funext x
    rw [ecuacionPotencial hN x]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with y hy
    exact congrArg (N.H x y * ·) hy
  rw [eq]
  exact (hh.stronglyMeasurable.integral_prod_right' (ν:=tab)).measurable.neg

theorem cotaPotencial (hN : nucleoFisicoJ P N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Linea, |potencial P N x| ≤ B := by
  obtain ⟨M,hM⟩ := controlH hN.choose
  let v := N.L (ReinasL2.clase (areaHoja P))
  refine ⟨Real.sqrt (6*M^2*‖v‖^2),Real.sqrt_nonneg _,?_⟩
  intro x
  have hq : N.q = innerₗ ReinasL2.Espacio := hN.choose_spec.2.2.1
  have hc : N.c = ReinasL2.columnas P := hN.choose_spec.2.1
  rw [formulaPotencial hN,hq,hc,abs_neg,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (ReinasL2.cotaPuntual hN.choose hM v x)

/-- La carga completa es medible y acotada en todas las hojas.
Su continuidad se afirma sólo dentro de cada intervalo físico. -/
theorem controlesCarga (hN : nucleoFisicoJ P N) :
    ∃ B : ℝ, 0 ≤ B ∧ Measurable (fun x => areaHoja P x + potencial P N x) ∧
      (∀ x : Linea, |areaHoja P x + potencial P N x| ≤ B) ∧
      ∀ i s t, Dom i s → Dom i t →
        |(areaHoja P (i,t) + potencial P N (i,t)) -
          (areaHoja P (i,s) + potencial P N (i,s))| ≤ B*|t-s| := by
  obtain ⟨A,ha,hA,hl⟩ := controlesAreaHoja hN.choose
  obtain ⟨U,hu,hU⟩ := cotaPotencial hN
  obtain ⟨D,hd,hD⟩ := variacionRespuesta hN ha hA
    (fun y hy => by rw [areaHoja,if_neg hy]) (fun x _ => integrableRespuesta hN x)
  refine ⟨A+U+D,by positivity,(medibleAreaHoja hN.choose).add (mediblePotencial hN),?_,?_⟩
  · intro x
    exact (abs_add_le _ _).trans ((add_le_add (hA x) (hU x)).trans (le_add_of_nonneg_right hd))
  · intro i s t hs ht
    rw [add_sub_add_comm]
    have h : |potencial P N (i,t) - potencial P N (i,s)| ≤ D*|t-s| := hD i s t hs ht
    refine (abs_add_le _ _).trans ((add_le_add (hl i s t hs ht) h).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end
end ReinasFirmada
