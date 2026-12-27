import ReinasEnergia.GeoCaras

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n : ℕ}

/-!
Las columnas físicas usan 6n−2 etiquetas. Un término de incidencia no nulo
selecciona una casilla y dos de sus cuatro líneas en un orden determinado.
El mapa de esta prueba pone la primera línea en el índice interior. Así se
conserva la orientación de la integral doble, incluso si los dos índices
son oblicuos. La proyección axial se mantiene fuera de esta igualdad.
-/

def geoTestigo (hn : 0 < n) (i j : Fin n) (a : Fin 4) : Etiqueta n hn :=
  Classical.choose (((lineasExactas n hn).2 _).mpr (geoCara i j a).1)

theorem geoFoto (hn : 0 < n) (i j : Fin n) (a : Fin 4) :
    lineaFis (geoTestigo hn i j a) = caras i j a :=
  Classical.choose_spec (((lineasExactas n hn).2 _).mpr (geoCara i j a).1)

abbrev ParGeo (n : ℕ) := Fin n × Fin n × Fin 4 × Fin 4

def validoGeo (t : ParGeo n) := t.2.2.1 ≠ t.2.2.2

def geoMapa (hn : 0 < n) (t : ParGeo n) : Etiqueta n hn × Etiqueta n hn :=
  (geoTestigo hn t.1 t.2.1 t.2.2.2, geoTestigo hn t.1 t.2.1 t.2.2.1)

def activoGeo {hn : 0 < n} (t : Etiqueta n hn × Etiqueta n hn) :=
  (lineaFis t.1).2 ∈ activo (lineaFis t.2) (lineaFis t.1).1

theorem geoImg (hn : 0 < n) (p : ParGeo n) (h : validoGeo p) :
    activoGeo (geoMapa hn p) := by
  rcases p with ⟨i,j,a,b⟩
  simp only [activoGeo,geoMapa,geoFoto]
  exact geoAct i j h

/-- La intersección determina los dos índices de la casilla. Cada etiqueta
determina además su propia familia entre las cuatro que pasan por ella. -/
theorem geoUno (hn : 0 < n) {p q : ParGeo n} (h : validoGeo p) (k : validoGeo q)
    (he : geoMapa hn p = geoMapa hn q) : p = q := by
  rcases p with ⟨i,j,a,b⟩
  rcases q with ⟨l,r,w,z⟩
  change a ≠ b at h
  change w ≠ z at k
  have ha := congrArg (fun t => lineaFis t.2) he
  have hb := congrArg (fun t => lineaFis t.1) he
  simp only [geoMapa,geoFoto] at ha hb
  have ha' := congrArg (fun x : Linea => geoId x.1) ha
  have hb' := congrArg (fun x : Linea => geoId x.1) hb
  dsimp only at ha' hb'
  rw [(geoCara i j a).2.1,(geoCara l r w).2.1] at ha'
  rw [(geoCara i j b).2.1,(geoCara l r z).2.1] at hb'
  obtain ⟨hi,hj⟩ := geoInter i j h
  rw [ha,hb,(geoInter l r k).1] at hi
  rw [ha,hb,(geoInter l r k).2] at hj
  rw [geoMedioIny hn hi,geoMedioIny hn hj,ha',hb']

/-- El lema de los semienteros recupera la casilla. Restituir la paridad
permite entonces recuperar las etiquetas originales en ambas direcciones. -/
theorem geoTodos (hn : 0 < n) (p : Etiqueta n hn × Etiqueta n hn) (h : activoGeo p) :
    ∃ q : ParGeo n, validoGeo q ∧ geoMapa hn q = p := by
  rcases p with ⟨u,v⟩
  let x := lineaFis v
  let y := lineaFis u
  change y.2 ∈ activo x y.1 at h
  have hx : LineaDiscreta n x := ((lineasExactas n hn).2 x).mp ⟨v,rfl⟩
  have hy : LineaDiscreta n y := ((lineasExactas n hn).2 y).mp ⟨u,rfl⟩
  obtain ⟨i,j,hi,hj⟩ := geoCentro hn hx hy h
  obtain ⟨a,b⟩ := rectas x y h.1
  change puntoX _ _ = medio i at hi
  change puntoY _ _ = medio j at hj
  rw [hi,hj] at a b
  refine ⟨(i,j,geoId x.1,geoId y.1),geoDist h.1, Prod.ext ((lineasExactas n hn).1 ?_) ((lineasExactas n hn).1 ?_)⟩
  · exact (geoFoto hn i j _).trans (geoRestituye i j hy b)
  · exact (geoFoto hn i j _).trans (geoRestituye i j hx a)

def geoCoef (P : Perfil) (f : Linea → ℝ) (x y : Linea) :=
  (Hfis P x y - proy x.1 y.1) * f x * f y

theorem geoCoefCaras (P : Perfil) (f : Linea → ℝ) (i j : Fin n) {a b : Fin 4} (h : a ≠ b) :
    geoCoef P f (caras i j a) (caras i j b) =
      peso P i j * (f (caras i j a) * f (caras i j b)) := by
  have eq : ReinasTaylor.densidad P (ReinasOperador.recta (caras i j a) (caras i j b).1) (caras i j b).2 = peso P i j := by
    obtain ⟨hx,hy⟩ := geoInter i j h
    unfold puntoX at hx
    unfold puntoY at hy
    simp only [ReinasTaylor.densidad,peso,hx,hy]
  simp only [geoCoef,Hfis,if_pos (geoAct i j h), add_sub_cancel_right,eq,mul_assoc]

/-- Biyectividad en el soporte de los cruces. Las parejas excluidas dejan
un sumando nulo al retirar la proyección. No se pide regularidad a P ni a f. -/
theorem geo : LeyGeo := by
  intro n hn P f
  let F (p : ParGeo n) := peso P p.1 p.2.1 *
      (f (caras p.1 p.2.1 p.2.2.1) * f (caras p.1 p.2.1 p.2.2.2))
  let G (p : Etiqueta n hn × Etiqueta n hn) := geoCoef P f (lineaFis p.2) (lineaFis p.1)
  have hb : (∑ p ∈ univ.filter validoGeo, F p) = ∑ p ∈ univ.filter activoGeo, G p := by
    apply Finset.sum_bij (fun p _ => geoMapa hn p)
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _,geoImg hn p (mem_filter.mp hp).2⟩
    · intro p hp q hq he
      exact geoUno hn (mem_filter.mp hp).2 (mem_filter.mp hq).2 he
    · intro p hp
      obtain ⟨q,hq,eq⟩ := geoTodos hn p (mem_filter.mp hp).2
      exact ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩,eq⟩
    · rintro ⟨i,j,a,b⟩ hp
      have h : a ≠ b := (mem_filter.mp hp).2
      simp only [G,F,geoMapa,geoFoto]
      exact (geoCoefCaras P f i j h).symm
  have hg : (∑ p ∈ univ.filter activoGeo, G p) = ∑ p, G p := by
    apply Finset.sum_subset (filter_subset _ _)
    intro p hp h
    have h' : ¬activoGeo p := fun hc => h (mem_filter.mpr ⟨hp,hc⟩)
    simp only [G,geoCoef,Hfis,if_neg (show (lineaFis p.1).2 ∉ activo (lineaFis p.2) (lineaFis p.1).1 from h'),
      zero_add,sub_self,zero_mul]
  have hf : (∑ p ∈ univ.filter validoGeo, F p) = ∑ i : Fin n, ∑ j : Fin n, peso P i j * cruzados f i j := by
    simp only [sum_filter,ParGeo,Fintype.sum_prod_type,F,validoGeo,cruzados,mul_sum,ite_mul,
      mul_ite,mul_zero,Ne,ite_not]
  rw [←hf,hb,hg,Fintype.sum_prod_type]
  rfl

end
end ReinasEnergia
