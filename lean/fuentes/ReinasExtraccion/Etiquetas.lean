import ReinasRecorte
import ReinasContinuacion.FisicoMalla
import ReinasEnergia.Casillas
namespace ReinasExtraccion
open Finset ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasPaso
open ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte ReinasTasas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {n : ℕ}

/-- El índice entero t de la raíz se traduce al punto de una de las seis hojas.
Los oblicuos físicos son i-j e i+j+1, de paridades opuestas. -/
def deIndice (n t : ℕ) : Linea :=
  if t < n then (0, ((t:ℝ)+1/2)/n)
  else if t < 2*n then (1, (((t-n:ℕ):ℝ)+1/2)/n)
  else if t < 4*n then
    let k := (t:ℤ) - 3*n
    (if k % 2 = 0 then 2 else 3,(k:ℝ)/n)
  else
    let k := (t:ℤ) - 4*n
    (if k % 2 = 0 then 4 else 5,(k:ℝ)/n)

def recupera (n : ℕ) (x : Linea) : ℝ :=
  if x.1.val = 0 then x.2*n - 1/2
  else if x.1.val = 1 then x.2*n - 1/2 + n
  else if x.1.val < 4 then x.2*n + 3*n
  else x.2*n + 4*n

theorem recuperaIndice (hn : 0 < n) (t : ℕ) : recupera n (deIndice n t) = t := by
  have hx : (n:ℝ) ≠ 0 := by positivity
  unfold deIndice
  split
  · norm_num [geo3val,geo4val,geo5val,recupera, hx]
  split
  · have ht : n ≤ t := by omega
    norm_num [geo3val,geo4val,geo5val,recupera,hx,Nat.cast_sub ht]
  split
  · dsimp only
    split <;> norm_num [geo3val,geo4val,geo5val,recupera,hx]
  · dsimp only
    split <;> norm_num [geo3val,geo4val,geo5val,recupera,hx]

theorem enHojas {t : ℕ} (ht : t ∈ raiz n) : LineaDiscreta n (deIndice n t) := by
  rw [raiz,fm_vivasRaiz] at ht
  simp only [mem_sdiff,mem_range,mem_insert,mem_singleton] at ht
  unfold deIndice
  split
  · exact ⟨⟨t,by omega⟩,rfl⟩
  split
  · exact ⟨⟨t-n,by omega⟩,rfl⟩
  split
  · dsimp only
    split <;> norm_num [geo3val,geo4val,geo5val,LineaDiscreta] <;>
      exact ⟨(t:ℤ)-3*n,by omega,by omega,by push_cast; rfl⟩
  · dsimp only
    split <;> norm_num [geo3val,geo4val,geo5val,LineaDiscreta] <;>
      exact ⟨(t:ℤ)-4*n,by omega,by omega,by push_cast; rfl⟩

theorem cuentaRaiz (hn : 0 < n) : (raiz n).card = 6*n-2 := by
  rw [raiz,fm_vivasRaiz,Finset.card_sdiff]
  · rw [Finset.card_range, Finset.card_insert_of_not_mem, Finset.card_singleton]
    simp only [mem_singleton]; omega
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega

def etiqueta (hn : 0 < n) (i : LineasD n) : Etiqueta n hn :=
  Classical.choose (((lineasExactas n hn).2 _).mpr (enHojas ((raiz n).equivFin.symm i).property))

theorem etiquetaPunto (hn : 0 < n) (i : LineasD n) :
    lineaFis (etiqueta hn i) = deIndice n (enumera (raiz n) i) :=
  Classical.choose_spec (((lineasExactas n hn).2 _).mpr (enHojas ((raiz n).equivFin.symm i).property))

theorem etiquetaIny (hn : 0 < n) : Function.Injective (etiqueta hn) := by
  intro i j eq
  have h : deIndice n (enumera (raiz n) i) = deIndice n (enumera (raiz n) j) := by
    rw [← etiquetaPunto hn,← etiquetaPunto hn,eq]
  have ht := congrArg (recupera n) h
  rw [recuperaIndice hn,recuperaIndice hn] at ht
  exact (raiz n).equivFin.symm.injective (Subtype.ext (Nat.cast_injective (R:=ℝ) ht))

/-- Incluye todas las líneas presentes. Quedan fuera D = −1 y A = 0. -/
def lineasHojas (hn : 0 < n) : LineasD n ≃ Etiqueta n hn :=
  Equiv.ofBijective (etiqueta hn) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨etiquetaIny hn, by change Fintype.card (Fin (raiz n).card) = _; rw [Fintype.card_fin,cuentaRaiz hn,(cardFisico n hn).2]⟩)

theorem codigoHojas (hn : 0 < n) (i : LineasD n) :
    lineaFis (lineasHojas hn i) = deIndice n (enumera (raiz n) i) :=
  etiquetaPunto hn i

theorem calibreHojas (hn : 0 < n) (i : LineasD n) :
    polar n (raiz n) i = omegaRC (hojaFis (lineasHojas hn i)) := by
  change _ = omegaRC (lineaFis (lineasHojas hn i)).1
  rw [codigoHojas]
  unfold polar deIndice
  split
  · norm_num [geo3val,geo4val,geo5val,omegaRC]
  split
  · norm_num [geo3val,geo4val,geo5val,omegaRC]
  split <;> dsimp only <;> split <;> norm_num [geo3val,geo4val,geo5val,omegaRC]


/-- Ésta es la numeración de los oblicuos del soporte físico, antes de
la compresión que quita los índices de relleno. -/
def codigoCara (i j : Fin n) : Fin 4 → ℕ
  | 0 => i.val
  | 1 => n + j.val
  | 2 => 2*n + (idD i j).val
  | 3 => 4*n + (idA i j).val

theorem recuperaCara (hn : 0 < n) (i j : Fin n) (a : Fin 4) :
    recupera n (caras i j a) = (codigoCara i j a : ℝ) := by
  have hx : (n:ℝ) ≠ 0 := by positivity
  fin_cases a
  · change recupera n (0,medio i) = (i.val:ℝ)
    norm_num [geo3val,geo4val,geo5val,recupera,medio,hx]
  · change recupera n (1,medio j) = ((n+j.val:ℕ):ℝ)
    norm_num [geo3val,geo4val,geo5val,recupera,medio,hx]
    ring
  · change recupera n (linD n (idD i j)) = ((2*n + (idD i j).val:ℕ):ℝ)
    unfold linD
    split <;> norm_num [geo3val,geo4val,geo5val,recupera,hx] <;> field_simp <;> ring
  · change recupera n (linA n (idA i j)) = ((4*n + (idA i j).val:ℕ):ℝ)
    unfold linA
    split <;> norm_num [geo3val,geo4val,geo5val,recupera,hx] <;> ring

theorem enumeraFoto (hn : 0 < n) (i j : Fin n) (a : Fin 4) :
    enumera (raiz n) ((lineasHojas hn).symm (geoTestigo hn i j a)) = codigoCara i j a := by
  have h := codigoHojas hn ((lineasHojas hn).symm (geoTestigo hn i j a))
  rw [Equiv.apply_symm_apply,geoFoto] at h
  have he := congrArg (recupera n) h
  rw [recuperaCara hn,recuperaIndice hn] at he
  exact Nat.cast_injective (R:=ℝ) he.symm

theorem indiceCara (hn : 0 < n) (i j : Fin n) (u : LineasD n) (a : Fin 4) :
    enumera (raiz n) u = codigoCara i j a ↔ lineasHojas hn u = geoTestigo hn i j a := by
  rw [← enumeraFoto hn, (enum_iny _).eq_iff, Equiv.eq_symm_apply]

theorem sobreCara (hn : 0 < n) (i j : Fin n) (u : LineasD n) :
    enumera (raiz n) u ∈ cuatro i j ↔ ∃ a : Fin 4, lineasHojas hn u = geoTestigo hn i j a := by
  simp only [← indiceCara,cuatro,mem_insert,mem_singleton]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨a,h⟩
    fin_cases a
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))


open ReinasPuente ReinasConjunto ReinasEquilibrio

/-- Los dos extremos determinan una casilla o no se cortan. Sólo se
aplica a etiquetas distintas, como exige cruceSuma. -/
theorem parDeExtremos (hn : 0 < n) {u v : LineasD n} (hne : u ≠ v)
    {i j : Fin n} (hu : enumera (raiz n) u ∈ cuatro i j)
    (hv : enumera (raiz n) v ∈ cuatro i j) :
    ∃ a b, validoGeo (i,j,a,b) ∧
      geoMapa hn (i,j,a,b) = (lineasHojas hn v,lineasHojas hn u) := by
  obtain ⟨a,ha⟩ := (sobreCara hn _ _ _).mp hu
  obtain ⟨b,hb⟩ := (sobreCara hn _ _ _).mp hv
  have h : a ≠ b := by
    intro e
    exact hne ((lineasHojas hn).injective (ha.trans (e ▸ hb.symm)))
  exact ⟨a,b,h,Prod.ext hb.symm ha.symm⟩

theorem contribucionDos (hn : 0 < n) {u v : LineasD n} (hne : u ≠ v)
    (r : Fin n → Fin n → ℝ) :
    mallaPesos hn r (lineasHojas hn u) (lineasHojas hn v) =
      (∑ e : Fin n × Fin n, if enumera (raiz n) u ∈ cuatro e.1 e.2 ∧
          enumera (raiz n) v ∈ cuatro e.1 e.2 then r e.1 e.2 else 0) +
      proy (hojaFis (lineasHojas hn u)) (hojaFis (lineasHojas hn v)) := by
  by_cases hp : activoGeo (lineasHojas hn v,lineasHojas hn u)
  · obtain ⟨⟨i,j,a,b⟩,hab,hmap⟩ := geoTodos hn _ hp
    rw [pesosActivos r _ _ (i,j,a,b) hab hmap,add_left_inj]
    have hu : enumera (raiz n) u ∈ cuatro i j :=
      (sobreCara hn _ _ _).mpr ⟨a,(congrArg Prod.snd hmap).symm⟩
    have hv : enumera (raiz n) v ∈ cuatro i j :=
      (sobreCara hn _ _ _).mpr ⟨b,(congrArg Prod.fst hmap).symm⟩
    rw [Finset.sum_eq_single (i,j)]
    · exact (if_pos ⟨hu,hv⟩).symm
    · rintro ⟨l,k⟩ _ h
      apply if_neg
      rintro ⟨hl,hk⟩
      obtain ⟨a',b',h',he⟩ := parDeExtremos hn hne hl hk
      have hx := geoUno hn h' hab (he.trans hmap.symm)
      exact h (congrArg (fun z : ParGeo n => (z.1,z.2.1)) hx)
    · exact fun h => (h (mem_univ _)).elim
  · rw [pesosInactivos _ _ _ hp,Finset.sum_eq_zero,zero_add]
    rintro ⟨i,j⟩ _
    apply if_neg
    rintro ⟨hi,hj⟩
    obtain ⟨a,b,h',he⟩ := parDeExtremos hn hne hi hj
    exact hp (he ▸ geoImg hn _ h')

/-- La diagonal matricial aporta la unidad por equilibrio, incluida la
vacancia oblicua. El calibre de la raíz se paga en las dos ramas. -/
theorem gramHojas (hn : 0 < n) (hQ : EsPunto n (raiz n) 0 (puntoEscala n (raiz n) 0)) :
    gramCero n =
      (pasoInv (1/(n:ℝ)) (mallaPesos hn (tablaRaiz n))).submatrix
        (lineasHojas hn) (lineasHojas hn) := by
  have hx : (n:ℝ) ≠ 0 := by positivity
  ext u v
  rw [gramCero,Matrix.of_apply,corregida,familiaRaiz,mul_zero,polarRaiz,calibreHojas hn,
    calibreHojas hn,Matrix.submatrix_apply,pasoInv,Matrix.add_apply,Matrix.one_apply,
    Matrix.smul_apply,smul_eq_mul]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  by_cases huv : u = v
  · subst v
    have hdiag : ReinasMascara.cruce (inc n (raiz n)) univ
        (puntoEscala n (raiz n) 0) u u = 1 := by
      simpa only [ReinasMascara.cruce,and_self] using hQ.eq u (mem_univ _)
    rw [hdiag,if_pos rfl,pesosDiagonal,proy]
    field_simp
    ring
  · rw [cruceSuma _ _ _ huv,if_neg huv,zero_add,contribucionDos hn huv,proy,mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro e _
      unfold tablaRaiz masaPoisson
      split <;> simp [hx]
    · field_simp
      left
      ring

theorem gramRaizFisica (hn : 128 ≤ n) :
    gramCero n =
      (pasoInv (1/(n:ℝ)) (mallaPesos (by omega : 0 < n) (tablaRaiz n))).submatrix
        (lineasHojas (by omega : 0 < n)) (lineasHojas (by omega : 0 < n)) := by
  apply gramHojas
  simpa only [familiaRaiz,mul_zero] using ReinasTramo.perfilOrigen hn

theorem gramTabla (hn : 128 ≤ n) {x : Tabla n} (hx : Exacta x) :
    gramCero n =
      (pasoInv (1/(n:ℝ)) (mallaPesos (by omega : 0 < n) (ReinasEquilibrio.p x))).submatrix
        (lineasHojas (by omega : 0 < n)) (lineasHojas (by omega : 0 < n)) := by
  have h : tablaRaiz n = ReinasEquilibrio.p x :=
    funext fun i => funext fun j => tablaDeExacta (by omega) x hx i j
  rw [← h,gramRaizFisica hn]

end
end ReinasExtraccion
