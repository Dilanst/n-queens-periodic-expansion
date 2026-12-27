import ReinasFirmada.Simetria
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

def comun (u : Valor) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m),
    |u m q - u n p| ≤ D * distanciaCentro p q

variable {u v : Valor}

theorem comun.acota (hu : comun u) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {m} (p : PuntoV m), |u m p| ≤ B := by
  obtain ⟨D,hD,h⟩ := hu
  let a : PuntoV 1 := (0,0)
  refine ⟨2*D+|u 1 a|,by positivity,?_⟩
  intro m p
  have hd : distanciaCentro a p ≤ 2 := by
    have ha := geoMedio a.1
    have hb := geoMedio a.2
    have hx := geoMedio p.1
    have hy := geoMedio p.2
    unfold distanciaCentro
    have e : |medio p.1 - medio a.1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1,ha.2,hx.1,hx.2]
    have f : |medio p.2 - medio a.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hb.1,hb.2,hy.1,hy.2]
    linarith
  have ht := abs_add_le (u m p-u 1 a) (u 1 a)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add ((h a p).trans
    ((mul_le_mul_of_nonneg_left hd hD).trans_eq (by ring))) le_rfl)

theorem comun.fijaC (a : ℝ) : comun (fun _ _ => a) :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

theorem comun.suma (a : comun u) (b : comun v) : comun (fun n x => u n x + v n x) := by
  obtain ⟨D,hd,h⟩ := a
  obtain ⟨C,hc,t⟩ := b
  refine ⟨D+C,by positivity,?_⟩
  intro n m p q
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h p q) (t p q))

theorem comun.resta (a : comun u) (b : comun v) : comun (fun n x => u n x - v n x) := by
  obtain ⟨D,hd,h⟩ := a
  obtain ⟨C,hc,t⟩ := b
  refine ⟨D+C,by positivity,?_⟩
  intro n m p q
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h p q) (t p q))

theorem comun.prod (a : comun u) (b : comun v) : comun (fun n x => u n x * v n x) := by
  obtain ⟨B,hb,hB⟩ := a.acota
  obtain ⟨A,ha,hA⟩ := b.acota
  obtain ⟨D,hd,h⟩ := a
  obtain ⟨C,hc,t⟩ := b
  refine ⟨D*A+B*C,by positivity,?_⟩
  intro n m p q
  rw [show u m q * v m q - u n p * v n p =
    (u m q-u n p)*v m q + u n p*(v m q-v n p) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (productoAbsoluto (h p q) (hA q))
      (productoAbsoluto (hB p) (t p q))).trans_eq (by ring))

theorem sumaComun {ι : Type} (s : Finset ι) (g : ι → Valor) (h : ∀ i, comun (g i)) :
    comun (fun n p => ∑ i ∈ s, g i n p) := by
  induction s using Finset.induction_on with
  | empty => simpa using comun.fijaC 0
  | @insert i t hi ih => simpa only [sum_insert hi] using (h i).suma ih

theorem proyeccionFija (p : PuntoV n) (i j : Fin 4) :
    proy (ReinasEnergia.caras p.1 p.2 i).1 (ReinasEnergia.caras p.1 p.2 j).1 =
      proy (fija i) (fija j) := by
  rw [ambas p i,ambas p j]
  split
  · rfl
  · simp only [proy,otraPrimera,(datosCopia (centroHoja p (fija i)).1).2.2.2.2,
      (datosCopia (centroHoja p (fija j)).1).2.2.2.2]
    rfl

theorem comunJ (hN : nucleoFisicoJ P N) (i j : Fin 4) : comun (caraJ N i j) := by
  obtain ⟨B,hb,hB⟩ := pesoLipschitz hN.choose
  obtain ⟨C,hC⟩ := moduloRegular hN
  have hc := hC.1
  have hH : N.H = Hfis P := hN.choose_spec.1
  refine ⟨2*C+B,by positivity,?_⟩
  intro n m p q
  have e := hC.centros p p q q (fija i) (fija j)
  have hf {k : ℕ} (z : PuntoV k) :
      N.H (centroHoja z (fija i)) (centroHoja z (fija j)) =
        (if i=j then 0 else ReinasEnergia.peso P z.1 z.2) + proy (fija i) (fija j) := by
    have hh := valorHCaras P z i j
    rw [← hH,proyeccionFija z,ambas z i,ambas z j] at hh
    split at hh
    · exact hh
    · rw [nucleoOtra hN] at hh
      exact hh
  have f := hB p q
  have hh : |N.H (centroHoja q (fija i)) (centroHoja q (fija j)) -
      N.H (centroHoja p (fija i)) (centroHoja p (fija j))| ≤ B*distanciaCentro p q := by
    rw [hf,hf,add_sub_add_right_eq_sub]
    split
    · rw [sub_self,abs_zero]; exact (abs_nonneg _).trans f
    · exact f
  unfold ReinasOperador.correccion at e
  rw [add_sub_add_comm,abs_le] at e
  rw [abs_le] at hh
  rw [muestraUnica hN,muestraUnica hN,abs_le]
  constructor <;> linarith only [e.1,e.2,hh.1,hh.2]

theorem comunU (hN : nucleoFisicoJ P N) (i : Fin 4) :
    comun (fun _ p => potencial P N (ReinasEnergia.caras p.1 p.2 i)) := by
  obtain ⟨B,hb,hB⟩ := cotaAreaHoja hN.choose
  obtain ⟨_,_,_,_,h⟩ := regularRespuesta hN
  obtain ⟨D,hd,hD⟩ := variacionRespuesta hN hb hB
    (fun y hy => by rw [areaHoja, if_neg hy]) (fun x hx => (h x hx).1)
  refine ⟨D,hd,?_⟩
  intro n m p q
  change |potencial P N (ReinasEnergia.caras q.1 q.2 i) -
    potencial P N (ReinasEnergia.caras p.1 p.2 i)| ≤ D*distanciaCentro p q
  rw [potencialUnico hN q i,potencialUnico hN p i]
  have hh := hD (fija i) _ _ (domPuntoHoja (fija i) (geoMedio p.1) (geoMedio p.2))
    (domPuntoHoja (fija i) (geoMedio q.1) (geoMedio q.2))
  exact hh.trans (mul_le_mul_of_nonneg_left (distanciaPuntoHoja (fija i) _ _ _ _) hd)

theorem comunArea (hN : nucleoFisicoJ P N) : comun (areaV P) := by
  obtain ⟨B,hb,hr,hc,hd,hs⟩ := regularAreas hN.choose
  refine ⟨3*B,by positivity,?_⟩
  intro n m p q
  have d {k : ℕ} (r : PuntoV k) : medio r.1 - medio r.2 ∈ Set.Icc (-1:ℝ) 1 := by
    obtain ⟨a,b⟩ := geoMedio r.1
    obtain ⟨c,e⟩ := geoMedio r.2
    constructor <;> linarith only [a,b,c,e]
  have s {k : ℕ} (r : PuntoV k) : medio r.1 + medio r.2 ∈ Set.Icc (0:ℝ) 2 := by
    obtain ⟨a,b⟩ := geoMedio r.1
    obtain ⟨c,e⟩ := geoMedio r.2
    constructor <;> linarith only [a,b,c,e]
  have h₁ := hr.2.2 _ (geoMedio p.1) _ (geoMedio q.1)
  have h₂ := hc.2.2 _ (geoMedio p.2) _ (geoMedio q.2)
  have h₃ := hd.2.2 _ (d p) _ (d q)
  rw [show medio q.1 - medio q.2 - (medio p.1 - medio p.2) =
    medio q.1 - medio p.1 - (medio q.2 - medio p.2) by ring] at h₃
  have h₄ := hs.2.2 _ (s p) _ (s q)
  rw [add_sub_add_comm] at h₄
  have r := h₃.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hb)
  have t := h₄.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hb)
  unfold areaV distanciaCentro
  rw [cuatroAreas,cuatroAreas,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) r)) t) ?_
  exact le_of_eq (by ring)

theorem comunLectura (hN : nucleoFisicoJ P N) :
    comun (fun m p => ReinasMetas.Malla.lectura (pesoV P m p)
      (∑ i, ∑ j, caraJ N i j m p) (∑ i, caraJ N i i m p) (areaV P m p)
      (∑ i, potencial P N (ReinasEnergia.caras p.1 p.2 i))) := by
  have w : comun (pesoV P) := pesoLipschitz hN.choose
  have w2 : comun (fun n x => (pesoV P n x)^2) := by simpa only [sq] using w.prod w
  have e := sumaComun univ (fun i n x => ∑ j, caraJ N i j n x)
    (fun i => sumaComun univ (caraJ N i) (comunJ hN i))
  have b := sumaComun univ (fun i => caraJ N i i) (fun i => comunJ hN i i)
  have a := comunArea hN
  have z := sumaComun univ (fun i n x => potencial P N (ReinasEnergia.caras x.1 x.2 i)) (comunU hN)
  let c := comun.fijaC
  have t := ((c 3 |>.prod e).resta ((c (3/2)).prod b)).prod w2
  have r := (((c (3/2)).prod (e.resta b)).prod w).prod a
  have u := ((c (9/2)).prod w2).suma (((e.resta b).prod w).prod (c (1/2)))
  exact (t.resta r).resta (((c 3).prod u).prod z)

end
end ReinasFirmada.Doble
