import ReinasFirmada.Cargas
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

/-- El primer índice queda fijado. Se conservan la celda, su cara de
entrada y la de salida, sin promediar la última variable. -/
def estrella (hn : 0<n) (i : Etiqueta n hn) :=
  univ.filter fun t : ParGeo n => validoGeo t ∧ (geoMapa hn t).2 = i

def desdeCeldas (P : Perfil) (hn : 0<n) (i : Etiqueta n hn) (f : Linea → ℝ) :=
  (∑ j : Etiqueta n hn, proy (hojaFis i) (hojaFis j) * f (lineaFis j)) +
    ∑ t ∈ estrella hn i, ReinasEnergia.peso P t.1 t.2.1 *
      f (ReinasEnergia.caras t.1 t.2.1 t.2.2.2)

theorem unaFila (P : Perfil) (hn : 0<n) (i : Etiqueta n hn) (f : Linea → ℝ) :
    (∑ j : Etiqueta n hn, Hfis P (lineaFis i) (lineaFis j) * f (lineaFis j)) =
      desdeCeldas P hn i f := by
  let G := fun j : Etiqueta n hn =>
    (Hfis P (lineaFis i) (lineaFis j) - proy (hojaFis i) (hojaFis j)) * f (lineaFis j)
  have e : (∑ j, G j) = ∑ j ∈ univ.filter (fun j => activoGeo (j,i)), G j := by
    symm
    apply Finset.sum_subset (filter_subset _ _)
    intro j hj h
    have hz : (lineaFis j).2 ∉ activo (lineaFis i) (lineaFis j).1 :=
      fun t => h (mem_filter.mpr ⟨hj,t⟩)
    unfold G
    rw [Hfis,if_neg hz,zero_add]
    change (proy (hojaFis i) (hojaFis j) - proy (hojaFis i) (hojaFis j)) * _ = 0
    rw [sub_self,zero_mul]
  unfold desdeCeldas
  rw [add_comm (∑ j : Etiqueta n hn, proy (hojaFis i) (hojaFis j) * f (lineaFis j)),
    ← sub_eq_iff_eq_add,← sum_sub_distrib]
  simp_rw [← sub_mul]
  change ∑ j, G j = _
  rw [e]
  symm
  apply Finset.sum_bij (fun t _ => (geoMapa hn t).1)
  · intro t ht
    obtain ⟨hv,hi⟩ := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← hi]
    exact geoImg hn t hv
  · intro p hp q hq h
    obtain ⟨vp,ip⟩ := (mem_filter.mp hp).2
    obtain ⟨vq,iq⟩ := (mem_filter.mp hq).2
    exact geoUno hn vp vq (Prod.ext h (ip.trans iq.symm))
  · intro j hj
    obtain ⟨p,hp,he⟩ := geoTodos hn (j,i) (mem_filter.mp hj).2
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp,congrArg Prod.snd he⟩,congrArg Prod.fst he⟩
  · rintro ⟨a,b,j,k⟩ ht
    obtain ⟨hv,hi⟩ := (mem_filter.mp ht).2
    have h : j ≠ k := hv
    have he := geoCoefCaras P (fun _ => 1) a b h
    simp only [geoCoef,mul_one] at he
    change geoTestigo hn a b j = i at hi
    unfold G
    rw [← hi]
    change _ = (Hfis P (lineaFis (geoTestigo hn a b j)) (lineaFis (geoTestigo hn a b k)) -
      proy (lineaFis (geoTestigo hn a b j)).1 (lineaFis (geoTestigo hn a b k)).1) *
      f (lineaFis (geoTestigo hn a b k))
    simp only [geoFoto,he]

theorem ambosDefectos (hN : nucleoFisicoJ P N) (hn : 0<n)
    (i : Etiqueta n hn) (f : Linea → ℝ) :
    discrepancia hn (fun z => N.H (lineaFis i) z * f z) =
      (∫ z, N.H (lineaFis i) z * f z ∂tab) - (1/(n:ℝ)) * desdeCeldas P hn i f := by
  rw [discrepancia,hN.choose_spec.1,unaFila P hn i f]

theorem primeraCarga (hN : nucleoFisicoJ P N) (hn : 0<n) (i : Etiqueta n hn) :
    fallo P N hn i = -potencial P N (lineaFis i) -
      (1/(n:ℝ)) * desdeCeldas P hn i (carga P N) := by
  rw [(falloEsError hN hn i).2,ambosDefectos hN,ecuacionPotencial hN,neg_neg]
  rfl

theorem primeraInversa (hN : nucleoFisicoJ P N) (hn : 0<n) (i j : Etiqueta n hn) :
    (-(ReinasOperador.compone (1/(n:ℝ)) (Hm N hn) (Jm N hn))) i j =
      -(N.H (lineaFis i) (lineaFis j) + N.J (lineaFis i) (lineaFis j)) -
      (1/(n:ℝ)) * desdeCeldas P hn i (fun z => N.J z (lineaFis j)) := by
  unfold Hm Jm
  rw [(defectoPar hN hn i j).2]
  have h := ambosDefectos hN hn i (fun z => N.J z (lineaFis j))
  exact h.trans (congrArg (fun v : ℝ => v -
    (1/(n:ℝ)) * desdeCeldas P hn i (fun z => N.J z (lineaFis j)))
      (integralPar hN (lineaFis i) (lineaFis j)).2)

end
end ReinasFirmada.Doble
