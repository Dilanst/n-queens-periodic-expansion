import ReinasConjunto.CierreC2Meta
import ReinasContinuacion.FisicoOrigen
import ReinasContinuacion.FisicoReconstruccion
import ReinasContinuacion.FisicoPuntos
import ReinasContinuacion.FisicoMalla

namespace ReinasPuente
open Finset ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia
open ReinasConjunto ReinasCoste
noncomputable section
open scoped Classical
set_option maxHeartbeats 4500000

/-- Ambos tableros tienen por construcción la escala de índices solicitada. -/
theorem interfazLazos : LeyInterfazLazos := by
  constructor
  · intro n L q
    exact ⟨rfl,fun _ _ => rfl⟩
  · intro n
    exact ⟨rfl,fun _ _ => rfl⟩

variable {n : ℕ}

theorem memRaiz {c : ℕ} : c ∈ raiz n ↔ c < 6*n ∧ c ≠ 2*n ∧ c ≠ 4*n := by
  simp [raiz,fm_vivasRaiz]

theorem lineaIny (n : ℕ) : Function.Injective (lineaDe n) := by
  intro a b h
  unfold lineaDe at h
  split_ifs at h <;> simp_all [Prod.mk.injEq]

theorem enFis {i : ℕ} (hi : i ∈ raiz n) :
    (lineaDe n i).2 ∈ lineasFis n (lineaDe n i).1 := by
  rw [memRaiz] at hi
  unfold lineaDe
  split_ifs <;> simp only [lineasFis,mem_Ico,mem_Ioo] <;> omega

/-- Las dos etiquetas de relleno se excluyen antes de comparar los extremos
de las diagonales. La escala de filas libres es exactamente n. -/
theorem controlLineasRaiz : ControlLineasRaiz := by
  intro n hn
  constructor
  · intro F
    ext j
    rw [lineasDe,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      rw [← he]
      exact enFis hi
    intro h
    cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at h
    · refine ⟨j.toNat,?_,?_⟩
      all_goals simp only [eq_self,and_true,mem_filter,memRaiz,lineaDe,if_pos (show j.toNat < n by omega)]; omega
    · let i := (j + n).toNat
      refine ⟨i,?_,?_⟩
      all_goals simp only [eq_self,and_true,mem_filter,memRaiz,lineaDe,if_neg (show ¬ i < n by omega),
        if_pos (show i < 2*n by omega)]; omega
    · let i := (j + 3*n).toNat
      refine ⟨i,?_,?_⟩
      all_goals simp only [eq_self,and_true,mem_filter,memRaiz,lineaDe,if_neg (show ¬ i < n by omega),
        if_neg (show ¬ i < 2*n by omega),if_pos (show i < 4*n by omega)]; omega
    · let i := (j + 4*n + 1).toNat
      refine ⟨i,?_,?_⟩
      all_goals simp only [eq_self,and_true,mem_filter,memRaiz,lineaDe,if_neg (show ¬ i < n by omega),
        if_neg (show ¬ i < 2*n by omega),if_neg (show ¬ i < 4*n by omega)]; omega
  have hf : (raiz n).filter (fun c => c < n) = range n := by
    ext i
    rw [mem_filter,memRaiz,mem_range]
    omega
  rw [filasLibres,hf,card_range]

def indiceRaiz (n : ℕ) (i : Fin (raiz n).card) : LinFis n :=
  ⟨lineaDe n (enumera (raiz n) i),mem_biUnion.mpr
    ⟨_,mem_univ _,mem_image.mpr ⟨_,enFis (enum_mem _ i),rfl⟩⟩⟩

def equivRaiz (hn : 0 < n) : Fin (raiz n).card ≃ LinFis n :=
  Equiv.ofBijective (indiceRaiz n) (by
    constructor
    · intro i j h
      exact enum_iny _ (lineaIny n (congrArg Subtype.val h))
    rintro ⟨l,hl⟩
    obtain ⟨F,_,hF⟩ := mem_biUnion.mp hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hF
    rw [← (controlLineasRaiz n hn).1] at hj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
    obtain ⟨hc,hF⟩ := mem_filter.mp hc
    obtain ⟨i,hi⟩ := enum_ex hc
    refine ⟨i,Subtype.ext ?_⟩
    change lineaDe n (enumera (raiz n) i) = _
    rw [hi]
    exact Prod.ext hF rfl)

theorem todaCelda (i j : Fin n) : cuatro i j ⊆ raiz n := by
  intro l hl
  rw [raiz,fm_vivasRaiz]
  exact mem_sdiff.mpr ⟨mem_range.mpr (by
    simp only [cuatro,mem_insert,mem_singleton] at hl
    omega),restaCero _ _ hl⟩

theorem claveLinea (a : ℕ) (e : Fin n × Fin n) :
    a ∈ cuatro e.1 e.2 ↔ lineaDe n a = lineaC n (lineaDe n a).1 e := by
  simp only [cuatro,mem_insert,mem_singleton,idD,idA,lineaDe]
  split_ifs <;> simp only [lineaC,ReinasCoste.idx,Prod.mk.injEq,true_and] <;> omega

/-- Fuera de la diagonal matricial, un átomo que toca las dos etiquetas
tiene que ser una casilla. Una vacante toca solamente una. -/
theorem cruceSuma (x : Ind n (raiz n) → ℝ) (a b : Fin (raiz n).card) (h : a ≠ b) :
    ReinasMascara.cruce (inc n (raiz n)) univ x a b =
      ∑ e : Fin n × Fin n, if enumera (raiz n) a ∈ cuatro e.1 e.2 ∧
        enumera (raiz n) b ∈ cuatro e.1 e.2 then pesoAtomos n (raiz n) x (cuatro e.1 e.2) else 0 := by
  let L := raiz n
  let A := atomos n L
  let p := fun S : Finset ℕ => enumera L a ∈ S ∧ enumera L b ∈ S
  let S := A.filter p
  let g := pesoAtomos n L x
  have hs : (univ.filter (fun e : Fin n × Fin n => p (cuatro e.1 e.2))).image
      (fun e => cuatro e.1 e.2) = S := by
    ext T
    rw [mem_image,show S = A.filter p from rfl,mem_filter]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨(ReinasTrayecto.celda _ _).mpr (todaCelda _ _),(mem_filter.mp he).2⟩
    rintro ⟨hT,hh⟩
    rcases (memAtomo.mp hT).2 with ⟨i,j,rfl⟩|⟨l,_,_,rfl⟩
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
    exact (h (enum_iny L ((mem_singleton.mp hh.1).trans (mem_singleton.mp hh.2).symm))).elim
  calc
    _ = ∑ T ∈ S, g T := by
      rw [show S = (atomos n L).filter p from rfl,fp_sumaFiltro]
      simp only [ReinasMascara.cruce,reduce_mem,p,L,g,fp_pesoEnumera]
    _ = _ := by
      rw [← hs,sum_image (fun _ _ _ _ e => fo_cuatroIny e),sum_filter]

/-- La diagonal se paga una vez por equilibrio. En líneas distintas de la
misma familia no hay casillas comunes. -/
theorem cruceFisRaiz (x : Ind n (raiz n) → ℝ)
    (eq : equilibrioEn (inc n (raiz n)) univ x univ) (a b : Fin (raiz n).card) :
    ReinasMascara.cruce (inc n (raiz n)) univ x a b =
      (if a = b then 1 else 0) +
      cruceFis n (fun i j => pesoAtomos n (raiz n) x (cuatro i j))
        (lineaDe n (enumera (raiz n) a)) (lineaDe n (enumera (raiz n) b)) := by
  by_cases hab : a = b
  · subst b
    simp only [ReinasMascara.cruce,and_self,if_true,cruceFis,add_zero];exact eq a (mem_univ a)
  rw [if_neg hab,zero_add,cruceSuma x a b hab,cruceFis]
  split
  next h =>
    apply sum_eq_zero
    intro e _
    rw [if_neg]
    rintro ⟨ha,hb⟩
    apply hab
    apply enum_iny (raiz n)
    apply lineaIny n
    exact ((claveLinea _ e).mp ha).trans
      ((congrArg (fun F => lineaC n F e) h).trans ((claveLinea _ e).mp hb).symm)
  refine sum_congr rfl ?_
  intro e _
  simp only [claveLinea _ e,ReinasCoste.delta]
  have pesoDos (p q : Prop) [Decidable p] [Decidable q] (r : ℝ) :
      (if p ∧ q then r else 0) = r * (if p then 1 else 0) * (if q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  exact pesoDos _ _ _


theorem polarRaiz (n : ℕ) : ∑ i, polar n (raiz n) i ^ 2 = 2 * (n:ℝ) := by
  have h : ParcialLegal (1 : OrdenFila n) 0 id := by
    simp [ParcialLegal,filasRuta]
    funext i
    simp [ReinasEstabilidad.restringe,filasRuta]
  exact fq_polarCuad (Nat.zero_le n) h

theorem polarSigno (a : Fin (raiz n).card) :
    polar n (raiz n) a = signoAx (indiceRaiz n a).val.1 := by
  change _ = signoAx (lineaDe n (enumera (raiz n) a)).1
  unfold polar lineaDe
  split_ifs <;> rfl

theorem proyeccion (a b : Fin (raiz n).card) :
    matrizPi n (raiz n) a b = matE n (indiceRaiz n a) (indiceRaiz n b) := by
  rw [matrizPi,Matrix.of_apply,polarRaiz,polarSigno,polarSigno]
  rfl

def casillaRaiz (n : ℕ) (i j : Fin n) := masaPoisson n (raiz n) (cuatro i j)

theorem identificaW (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    matrizW n (raiz n) (masaPoisson n (raiz n)) =
      (1 + matH n (casillaRaiz n)).submatrix (equivRaiz hn) (equivRaiz hn) := by
  ext a b
  have hmass : (fun e => masaPoisson n (raiz n) (enumera (atomos n (raiz n)) e)) =
      puntoEscala n (raiz n) 0 := funext (fp_pesoEnumera n (raiz n) _)
  rw [matrizW,Matrix.of_apply,corregida,hmass,cruceFisRaiz _ (puntoElegido hq).eq,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rw [add_assoc]
  change _ + (_ + matrizPi n (raiz n) a b) = _
  rw [proyeccion]
  rfl

/-- La inversa de Lean conmuta con la biyección de etiquetas incluso
sin imponer una hipótesis adicional sobre el determinante. -/
theorem identificaMatriz (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    matrizCampo n (raiz n) (masaPoisson n (raiz n)) =
      (matE n + 1 - (1 + matH n (casillaRaiz n))⁻¹).submatrix (equivRaiz hn) (equivRaiz hn) := by
  rw [matrizCampo,identificaW hn hq,Matrix.inv_submatrix_equiv]
  ext a b
  rw [Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,proyeccion,
    Matrix.submatrix_apply,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  change _ - _ + matE n (equivRaiz hn a) (equivRaiz hn b) = _
  ring

/-- Una sola entrada contribuye si ambas líneas son físicas. Si falla la
pertenencia de alguna, la suma y la extensión por cero se anulan. -/
theorem sumaCampo (hn : 0 < n) (M : Matrix (LinFis n) (LinFis n) ℝ)
    (l l' : Fam × ℤ) :
    (∑ i, ∑ j,
      if lineaDe n (enumera (raiz n) i) = l ∧ lineaDe n (enumera (raiz n) j) = l'
      then M (equivRaiz hn i) (equivRaiz hn j) else 0) = nucleoDe M l l' := by
  let e := equivRaiz hn
  let f := fun i j : LinFis n => if i.val = l ∧ j.val = l' then M i j else 0
  change (∑ i, ∑ j, f (e i) (e j)) = _
  simp_rw [Equiv.sum_comp e (f _)]
  rw [e.sum_comp (fun i => ∑ j, f i j),nucleoDe]
  split
  next h =>
    let a : LinFis n := ⟨l,h.1⟩
    let b : LinFis n := ⟨l',h.2⟩
    have ha (i : LinFis n) : i.val = l ↔ i = a := ⟨fun hi => Subtype.ext hi, by rintro rfl; rfl⟩
    have hb (i : LinFis n) : i.val = l' ↔ i = b := ⟨fun hi => Subtype.ext hi, by rintro rfl; rfl⟩
    simp only [f,ha,hb,ite_and]
    simp [a,b]
  next h =>
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    refine if_neg ?_
    rintro ⟨hi,hj⟩
    exact h ⟨hi ▸ i.property,hj ▸ j.property⟩

theorem identificaCampo (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    campoMascara n (raiz n) (masaPoisson n (raiz n)) = campoFis n (casillaRaiz n) := by
  funext l l'
  unfold campoMascara campoFis
  rw [identificaMatriz hn hq]
  simp only [Matrix.submatrix_apply]
  exact sumaCampo hn (matE n + 1 - (1 + matH n (casillaRaiz n))⁻¹) l l'

theorem raizEnLazos : LeyRaizEnLazos := by
  intro n hn hq
  have hx : (fun i j : Fin n => tablaRaiz n i j / n) = casillaRaiz n := by
    funext i j
    rw [tablaRaiz,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    rfl
  have hv : (fun i j : Fin n => if cuatro i j ⊆ raiz n
      then masaPoisson n (raiz n) (cuatro i j) else 0) = casillaRaiz n := by
    funext i j
    rw [if_pos (todaCelda i j)]
    rfl
  change residualLazos n (raiz n) (masaPoisson n (raiz n)) = _
  unfold residualLazos tableroFis tableroDe
  rw [funext (controlLineasRaiz n hn).1,(controlLineasRaiz n hn).2,
    identificaCampo hn hq,hv,hx]


end
end ReinasPuente
