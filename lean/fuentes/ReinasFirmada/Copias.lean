import ReinasFirmada.Potencial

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
set_option maxHeartbeats 650000
variable {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

/-- La paridad se invierte a la vez en las dos familias oblicuas. -/
def cambiaHoja (i : Fin 6) : Fin 6 :=
  if i = 2 then 3 else if i = 3 then 2 else if i = 4 then 5 else if i = 5 then 4 else i

theorem cambiaDos (i : Fin 6) : cambiaHoja (cambiaHoja i) = i := by
  fin_cases i <;> decide

def permutaHojas : Fin 6 ≃ Fin 6 := ⟨cambiaHoja,cambiaHoja,cambiaDos,cambiaDos⟩

def otraCopia : Linea ≃ᵐ Linea where
  toEquiv := Equiv.prodCongr permutaHojas (Equiv.refl ℝ)
  measurable_toFun := ((measurable_of_finite cambiaHoja).comp measurable_fst).prodMk measurable_snd
  measurable_invFun := ((measurable_of_finite cambiaHoja).comp measurable_fst).prodMk measurable_snd

theorem otraPrimera (x : Linea) : (otraCopia x).1 = cambiaHoja x.1 := rfl
theorem otraSegunda (x : Linea) : (otraCopia x).2 = x.2 := rfl

theorem datosCopia (i : Fin 6) :
    origenHoja (cambiaHoja i) = origenHoja i ∧ anchoHoja (cambiaHoja i) = anchoHoja i ∧
    ax (cambiaHoja i) = ax i ∧ ay (cambiaHoja i) = ay i ∧
    omegaRC (cambiaHoja i) = omegaRC i := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem copiasConservan : MeasurePreserving otraCopia tab tab := by
  have una (j : Fin 6) (S : Set Linea) (h : MeasurableSet S) :
      medidaHoja j S = escHoja j *
        (volume.restrict (intervalo j)) ((Prod.mk j : ℝ → Linea) ⁻¹' S) := by
    have m : Measurable (Prod.mk j : ℝ → Linea) := measurable_const.prodMk measurable_id
    rw [medidaHoja,Measure.smul_apply,smul_eq_mul,simple,Measure.map_apply m h]
  refine ⟨otraCopia.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply otraCopia.measurable hS,tab,
    Measure.finset_sum_apply,Measure.finset_sum_apply]
  refine Eq.trans ?_ (Equiv.sum_comp permutaHojas (fun i => medidaHoja i S))
  refine sum_congr rfl ?_
  intro j _
  change medidaHoja j (otraCopia ⁻¹' S) = medidaHoja (cambiaHoja j) S
  rw [una _ _ (hS.preimage otraCopia.measurable),una _ _ hS]
  simp only [escHoja,intervalo,finHoja,(datosCopia j).1,(datosCopia j).2.1]
  rfl

theorem integralOtra (f : Linea → ℝ) :
    (∫ y, f (otraCopia y) ∂tab) = ∫ y, f y ∂tab :=
  copiasConservan.integral_comp' f

theorem areaOtra (P : Perfil) (x : Linea) : areaHoja P (otraCopia x) = areaHoja P x := by
  rcases x with ⟨i,t⟩
  fin_cases i <;> first | rfl | norm_num [areaHoja,otraPrimera,otraSegunda,cambiaHoja,Dom,geo3val,geo4val,geo5val,Fin.ext_iff]

theorem detCopia (i j : Fin 6) : detL (cambiaHoja i) (cambiaHoja j) = detL i j := by
  rw [detL,detL,(datosCopia i).2.2.1,(datosCopia i).2.2.2.1,
    (datosCopia j).2.2.1,(datosCopia j).2.2.2.1]

theorem enlaceCopia (i j : Fin 6) :
    ReinasOperador.enlace (cambiaHoja i) (cambiaHoja j) ↔ ReinasOperador.enlace i j := by
  rw [ReinasOperador.enlace,ReinasOperador.enlace,detCopia]
  apply and_congr_right
  intro _
  fin_cases i <;> fin_cases j <;> decide

theorem rectaCopia (x : Linea) (j : Fin 6) :
    ReinasOperador.recta (otraCopia x) (cambiaHoja j) = ReinasOperador.recta x j := by
  simp only [ReinasOperador.recta,otraPrimera,otraSegunda,detCopia,(datosCopia x.1).2.2.1,
    (datosCopia x.1).2.2.2.1,(datosCopia j).2.2.1,(datosCopia j).2.2.2.1]

theorem activaCopia (x : Linea) (j : Fin 6) : activo (otraCopia x) (cambiaHoja j) = activo x j := by
  simp only [activo,otraPrimera,enlaceCopia,rectaCopia]

theorem nucleoOtra (hN : nucleoFisicoJ P N) (x y : Linea) :
    N.H (otraCopia x) (otraCopia y) = N.H x y := by
  rw [hN.choose_spec.1]
  simp only [Hfis,otraPrimera,otraSegunda,activaCopia,rectaCopia,proy,
    (datosCopia x.1).2.2.2.2,(datosCopia y.1).2.2.2.2]

/-- La unicidad en L² se transfiere a todos los puntos mediante la
ecuación de la carga, sin elegir un valor puntual en una clase. -/
theorem unicaCarga (hN : nucleoFisicoJ P N) {Q : Linea → ℝ}
    (hQ : MemLp Q 2 tab) (he : ∀ x, Q x = areaHoja P x - ∫ y, N.H x y * Q y ∂tab) :
    ∀ x, Q x = areaHoja P x + potencial P N x := by
  let w := ReinasL2.clase Q
  let a := ReinasL2.clase (areaHoja P)
  have sec := seccionesPotencial hN
  have hw : ReinasL2.Representa Q w := ReinasL2.representaClase hQ
  have par (x : Linea) : N.q (N.c x) w = ∫ y, N.H x y * Q y ∂tab := by
    rw [hN.choose_spec.2.2.1,show N.H x = (fun y => N.H y x) from funext (N.simH x)]
    exact (ReinasL2.integralClase (sec.2.1 x) hw).2
  have e : Q = (fun x => areaHoja P x - N.q (N.c x) w) := by
    funext x
    rw [he x,par x]
  have h := sec.1 _ _ _ _ (representaHoja hN.choose) (sec.2.2 w)
  rw [← e] at h
  have eq : a - N.K w = w := Lp.ext (h.2.symm.trans hw.2)
  have inv : N.L a = w := by
    have hi := LinearMap.congr_fun N.izq w
    simpa only [Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,
      ← sub_eq_iff_eq_add.mp eq] using hi
  intro x
  rw [he x,← par x,formulaPotencial hN]
  change areaHoja P x - N.q (N.c x) w = areaHoja P x + -(N.q (N.c x) (N.L a))
  rw [inv,sub_eq_add_neg]

theorem cargaOtra (hN : nucleoFisicoJ P N) (x : Linea) :
    areaHoja P (otraCopia x) + potencial P N (otraCopia x) =
      areaHoja P x + potencial P N x := by
  let Q := fun y => areaHoja P (otraCopia y) + potencial P N (otraCopia y)
  have hQ : MemLp Q 2 tab := by
    letI : IsFiniteMeasure tab := ReinasL2.finita
    obtain ⟨B,_,hm,hb,_⟩ := controlesCarga hN
    have m : Measurable Q := hm.comp otraCopia.measurable
    exact MemLp.of_bound m.aestronglyMeasurable B (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hb _)
  refine unicaCarga hN hQ ?_ x
  intro z
  have hz := ecuacionPotencial hN (otraCopia z)
  rw [← integralOtra] at hz
  simp only [nucleoOtra hN] at hz
  change areaHoja P (otraCopia z) + potencial P N (otraCopia z) = _
  rw [areaOtra,hz,sub_eq_add_neg]

theorem potencialOtra (hN : nucleoFisicoJ P N) (x : Linea) :
    potencial P N (otraCopia x) = potencial P N x := by
  have h := cargaOtra hN x
  rw [areaOtra] at h
  exact add_left_cancel h

theorem cargasOblicuas (hN : nucleoFisicoJ P N) (t : ℝ) :
    areaHoja P (3,t) + potencial P N (3,t) = areaHoja P (2,t) + potencial P N (2,t) ∧
    areaHoja P (5,t) + potencial P N (5,t) = areaHoja P (4,t) + potencial P N (4,t) :=
  ⟨cargaOtra hN (2,t),cargaOtra hN (4,t)⟩

end
end ReinasFirmada
