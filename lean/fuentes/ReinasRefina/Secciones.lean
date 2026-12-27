import ReinasRefina.Regular

namespace ReinasRefina
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {n m : ℕ}

/-- La cota del perfil a lo largo de rectas se aplica primero a una
fila y luego a una columna. No hay hipótesis de equilibrio discreto. -/
theorem pesoLipschitz {P : Perfil} (hp : Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m),
      |ReinasEnergia.peso P q.1 q.2 - ReinasEnergia.peso P p.1 p.2| ≤ B*distanciaCentro p q := by
  obtain ⟨B,hB⟩ := cotaM hp
  have h₁ : Lip 0 1 1 (fun t => t) := by intro a _ b _; rw [one_mul]
  have h₂ (z : ℝ) : Lip 0 1 1 (fun _ => z) := by
    intro a _ b _
    rw [sub_self,abs_zero,one_mul]
    exact abs_nonneg _
  have h₀ := (hB 0 1 (fun t => t) (fun t => t) (fun _ h => h) (fun _ h => h) h₁ h₁).1
  refine ⟨B,h₀,?_⟩
  intro n m p q
  have e := (hB 0 1 (fun t => t) (fun _ => medio q.2) (fun _ h => h)
    (fun _ _ => geoMedio q.2) h₁ (h₂ _)).2.2 _ (geoMedio p.1) _ (geoMedio q.1)
  have f := (hB 0 1 (fun _ => medio p.1) (fun t => t) (fun _ _ => geoMedio p.1)
    (fun _ h => h) (h₂ _) h₁).2.2 _ (geoMedio p.2) _ (geoMedio q.2)
  rw [distanciaCentro,mul_add]
  exact (abs_sub_le _ (campoM P (medio p.1) (medio q.2)) _).trans (add_le_add e f)

/-- Dentro de una casilla la parte discontinua tiene una lectura exacta.
En caras iguales sólo queda la proyección. -/
theorem valorHCaras (P : Perfil) (p : PuntoV n) (i j : Fin 4) :
    Hfis P (ReinasEnergia.caras p.1 p.2 i) (ReinasEnergia.caras p.1 p.2 j) =
      (if i = j then 0 else ReinasEnergia.peso P p.1 p.2) +
        proy (ReinasEnergia.caras p.1 p.2 i).1 (ReinasEnergia.caras p.1 p.2 j).1 := by
  by_cases he : i = j
  · have fuera (x : Linea) : x.2 ∉ activo x x.1 := by
      intro hx
      exact hx.1.1 (by rw [detL,mul_comm,sub_self])
    subst j
    rw [Hfis,if_neg (fuera _),if_pos rfl]
  · have e := geoCoefCaras P (fun _ => 1) p.1 p.2 he
    simp only [geoCoef,mul_one] at e
    rw [if_neg he]
    exact sub_eq_iff_eq_add.mp e

theorem parCentroSuma {p : PuntoV n} {q : PuntoV m}
    (h : (p.1.val+p.2.val)%2 = (q.1.val+q.2.val)%2) : parCentro p = parCentro q := by
  unfold parCentro
  omega

theorem restaHCaras {p : PuntoV n} {q : PuntoV m} (h : parCentro p = parCentro q)
    (P : Perfil) (i j : Fin 4) :
    |Hfis P (ReinasEnergia.caras q.1 q.2 i) (ReinasEnergia.caras q.1 q.2 j) -
      Hfis P (ReinasEnergia.caras p.1 p.2 i) (ReinasEnergia.caras p.1 p.2 j)| ≤
      |ReinasEnergia.peso P q.1 q.2 - ReinasEnergia.peso P p.1 p.2| := by
  rw [valorHCaras,valorHCaras,hojasCarasCentro h i,hojasCarasCentro h j,add_sub_add_comm,sub_self,add_zero]
  split
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  · exact le_rfl

/-- Sobre una pareja de caras de la misma casilla no se necesita
excluir bandas de borde para pasar de J+H a J. -/
theorem jotaLipschitz {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m),
      parCentro p = parCentro q →
      |ReinasEnergia.peso P q.1 q.2 - ReinasEnergia.peso P p.1 p.2| ≤ D*distanciaCentro p q ∧
      ∀ i j : Fin 4, |N.J (ReinasEnergia.caras q.1 q.2 i) (ReinasEnergia.caras q.1 q.2 j) -
        N.J (ReinasEnergia.caras p.1 p.2 i) (ReinasEnergia.caras p.1 p.2 j)| ≤
        D*distanciaCentro p q := by
  obtain ⟨B,hb,hB⟩ := pesoLipschitz hN.choose
  obtain ⟨C,hC⟩ := moduloRegular hN
  have hc := hC.1
  have hH : N.H = Hfis P := hN.choose_spec.1
  refine ⟨2*C+B,by positivity,?_⟩
  intro n m p q he
  have hd : 0 ≤ distanciaCentro p q := by unfold distanciaCentro; positivity
  have hw := hB p q
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right (by linarith) hd),?_⟩
  intro i j
  have e := hC.caras he he i j
  have f := (restaHCaras he P i j).trans hw
  unfold ReinasOperador.correccion at e
  rw [hH,add_sub_add_comm] at e
  rw [abs_le] at e f
  rw [abs_le]
  constructor <;> linarith only [e.1,e.2,f.1,f.2]

theorem cambioCaras {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m),
      (p.1.val+p.2.val)%2 = (q.1.val+q.2.val)%2 →
      |medio q.1 - medio p.1| ≤ 3/(n:ℝ) → |medio q.2 - medio p.2| ≤ 3/(n:ℝ) →
      |ReinasEnergia.peso P q.1 q.2 - ReinasEnergia.peso P p.1 p.2| ≤ C/n ∧
      ∀ i j : Fin 4, |N.J (ReinasEnergia.caras q.1 q.2 i) (ReinasEnergia.caras q.1 q.2 j) -
        N.J (ReinasEnergia.caras p.1 p.2 i) (ReinasEnergia.caras p.1 p.2 j)| ≤ C/n := by
  obtain ⟨D,hd,hD⟩ := jotaLipschitz hN
  refine ⟨6*D,by positivity,?_⟩
  intro n m p q he hx hy
  have ht : D*distanciaCentro p q ≤ 6*D/(n:ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) hd).trans_eq (by ring)
  obtain ⟨hw,hj⟩ := hD p q (parCentroSuma he)
  exact ⟨hw.trans ht,fun i j => (hj i j).trans ht⟩

end
end ReinasRefina
