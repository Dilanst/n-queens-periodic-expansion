import ReinasFirmada.Copias
import ReinasFirmada.Algebra
namespace ReinasFirmada.Doble
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


variable {n : ℕ} {P : Perfil} {N : NucleoL}

open MeasureTheory

/-- Unicidad de la solución de la ecuación de columna en todos los puntos.
La hipótesis de igualdad se pide en todos los puntos, incluida la diagonal. -/
theorem unicaColumna (hN : nucleoFisicoJ P N) (y : Linea) {q : Linea → ℝ}
    (hq : MemLp q 2 tab)
    (he : ∀ x, q x = N.H x y - ∫ z, N.H x z * q z ∂tab) :
    ∀ x, q x = - N.J x y := by
  let w := ReinasL2.clase q
  have sec := seccionesPotencial hN
  have hw : ReinasL2.Representa q w := ReinasL2.representaClase hq
  have par (x : Linea) : N.q (N.c x) w = ∫ z, N.H x z * q z ∂tab := by
    rw [hN.choose_spec.2.2.1,show N.H x = (fun z => N.H z x) from funext (N.simH x)]
    exact (ReinasL2.integralClase (sec.2.1 x) hw).2
  have e : q = (fun x => N.H x y - N.q (N.c x) w) := by
    funext x
    rw [he x,par x]
  have h := sec.1 _ _ _ _ (sec.2.1 y) (sec.2.2 w)
  rw [← e] at h
  have eq : N.c y - N.K w = w := Lp.ext (h.2.symm.trans hw.2)
  have inv : N.L (N.c y) = w := by
    have hi := LinearMap.congr_fun N.izq w
    simpa only [Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,
      ← sub_eq_iff_eq_add.mp eq] using hi
  intro x
  rw [he x,← par x,Nucleo.J,inv]
  ring

theorem inversaOtra (hN : nucleoFisicoJ P N) (x y : Linea) :
    N.J (otraCopia x) (otraCopia y) = N.J x y := by
  let q := fun z => -N.J (otraCopia z) (otraCopia y)
  have hq : MemLp q 2 tab :=
    (((ReinasGanancia.caras N (seccionesPotencial hN)).2.1 (otraCopia y)).1.comp_measurePreserving
      copiasConservan).neg
  have eq (u : Linea) : q u = N.H u y - ∫ z, N.H u z * q z ∂tab := by
    have hv := (integralPar hN (otraCopia u) (otraCopia y)).2
    rw [← integralOtra] at hv
    simp only [parContinuo,nucleoOtra hN] at hv
    simp only [q,mul_neg,integral_neg,hv]
    ring
  exact neg_injective (unicaColumna hN y hq eq x)

def fija : Fin 4 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5

theorem ambas (p : PuntoV n) (i : Fin 4) :
    ReinasEnergia.caras p.1 p.2 i =
      if parCentro p = 0 then centroHoja p (fija i)
      else otraCopia (centroHoja p (fija i)) := by
  have hn : 0<n := Nat.zero_lt_of_lt p.1.isLt
  have h : ((ReinasEnergia.caras p.1 p.2 2).1,(ReinasEnergia.caras p.1 p.2 3).1) =
      if parCentro p = 0 then (2,5) else (3,4) := by
    rw [← fotoCeldaV hn p 2,← fotoCeldaV hn p 3]
    exact hojasConjuntasV hn p
  rw [← centroCara p i]
  by_cases h₀ : parCentro p = 0
  · rw [if_pos h₀] at h ⊢
    have hd := congrArg Prod.fst h
    have ha := congrArg Prod.snd h
    change (ReinasEnergia.caras p.1 p.2 2).1 = 2 at hd
    change (ReinasEnergia.caras p.1 p.2 3).1 = 5 at ha
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (centroHoja p) hd
    · exact congrArg (centroHoja p) ha
  · rw [if_neg h₀] at h ⊢
    have hd := congrArg Prod.fst h
    have ha := congrArg Prod.snd h
    change (ReinasEnergia.caras p.1 p.2 2).1 = 3 at hd
    change (ReinasEnergia.caras p.1 p.2 3).1 = 4 at ha
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (centroHoja p) hd
    · exact congrArg (centroHoja p) ha

theorem muestraUnica (hN : nucleoFisicoJ P N) (p : PuntoV n) (i j : Fin 4) :
    caraJ N i j n p = N.J (centroHoja p (fija i)) (centroHoja p (fija j)) := by
  rw [caraJ,ambas p i,ambas p j]
  split
  · rfl
  · exact inversaOtra hN _ _

theorem potencialUnico (hN : nucleoFisicoJ P N) (p : PuntoV n) (i : Fin 4) :
    potencial P N (ReinasEnergia.caras p.1 p.2 i) =
      potencial P N (centroHoja p (fija i)) := by
  rw [ambas p i]
  split
  · rfl
  · exact potencialOtra hN _

end
end ReinasFirmada.Doble
