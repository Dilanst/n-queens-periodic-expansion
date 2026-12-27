import ReinasC2Conjunto

/-! La incidencia de XKK. Se usa el índice de la otra cara como
coordenada a lo largo de cada línea, incluidas las dos oblicuas. -/
namespace ReinasC2Respuesta.Lineas
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto hiding corte
open ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas
open ReinasPuente hiding suave
open ReinasInserta hiding pares
open ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Radios.Bandas
open ReinasC2Comparacion (fijo)
open ReinasC2Comparacion.Variacion (fijas contactoExacto mediaContacto precioFijo)
open ReinasC2Campo.Malla (caraP suave cruza Integrando parSuave suaveUniforme mediaCota cercaId cercaDist)
open ReinasC2Conjunto.Malla (Tasa Refina saldoCruces crucesMedia conCruce libres leePar pesoPar pesoParConcorde unaLinea limiteLisa)
open ReinasFibras.Malla (conjunto)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200


open ReinasC2Conjunto.Malla (fotoJ)
open ReinasC2Campo.Malla (dominio)

variable {n m : ℕ} {P : Perfil} {N : NucleoL}

def rectaDe (p : PuntoV n) (i : Fin 4) :=
  univ.filter fun q : PuntoV n => caraP q i = caraP p i

theorem mismas (hn : 0<n) (p q : PuntoV n) (i : Fin 4) :
    caraFisicaV hn q i = caraFisicaV hn p i ↔ caraP q i = caraP p i := by
  rw [← (lineasHojas hn).injective.eq_iff,← (lineasExactas n hn).1.eq_iff,
    fotoCeldaV,fotoCeldaV] <;> rfl

theorem cupo (p : PuntoV n) (i : Fin 4) : (rectaDe p i).card ≤ n := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  refine le_trans (card_le_card ?_) (cupoPorLineaV (caraFisicaV hn p i))
  intro q hq
  have e := (mismas hn p q i).mpr (mem_filter.mp hq).2
  exact mem_filter.mpr ⟨mem_univ _,e ▸ tope hn q i⟩

def seccionLinea (N : NucleoL) (p : PuntoV n) (i j : Fin 4) :=
  (∑ q ∈ rectaDe p i, ∑ k, if k=i then 0 else
    N.J (caraP p j) (caraP q k) * amplitud n q) / (n:ℝ)

theorem porLinea (N : NucleoL) (hn : 0<n) (p : PuntoV n) (i j : Fin 4) :
    (n:ℝ)*ReinasC2Radios.Bandas.misma hn (muestraJ N.J n) (caraFisicaV hn p i)
      (caraFisicaV hn p j) = seccionLinea N p i j := by
  have hp : (0:ℝ)<n := by positivity
  simp only [ReinasC2Radios.Bandas.misma,ReinasC2Radios.Bandas.lee,seccionLinea,
    rectaDe,sum_filter,mul_sum,sum_div]
  refine sum_congr rfl fun q _ => ?_
  by_cases e : caraP q i = caraP p i
  · have he := (mismas hn p q i).mpr e
    rw [if_pos e,sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single i]
    · by_cases ek : k=i
      · subst k; simp
      have ne : caraFisicaV hn q k ≠ caraFisicaV hn q i :=
        fun h => ek (ReinasC2Comparacion.Variacion.indice hn h)
      simp only [if_neg ne,if_neg ek,if_pos he,amplitud,fotoJ N hn]
      field_simp
      ring
    · intro l _ hl
      have ne : caraFisicaV hn q l ≠ caraFisicaV hn p i :=
        fun h => hl (ReinasC2Comparacion.Variacion.indice hn h)
      simp [ne]
    simp
  have ne (l : Fin 4) : caraFisicaV hn q l ≠ caraFisicaV hn p i := by
    intro h
    have eq := ReinasC2Comparacion.Variacion.indice hn h
    subst l
    exact e ((mismas hn p q i).mp h)
  simp [e,ne]

theorem lectura (N : NucleoL) (p : PuntoV n) :
    unaLinea N n p =
      ∑ i, ∑ j, if i=j then 0 else seccionLinea N p i j * amplitud n p := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  simp only [unaLinea,ReinasC2Radios.Bandas.celda,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i=j
  · subst j; simp
  have ne : caraFisicaV hn p i ≠ caraFisicaV hn p j :=
    fun h => he (ReinasC2Comparacion.Variacion.indice hn h)
  rw [if_neg he,if_neg ne,← porLinea N hn,amplitud]
  ring

def clave (q : PuntoV n) : Fin 4 → Fin (2*n)
  | 0 => ⟨q.1.val,by omega⟩
  | 1 => ⟨q.2.val,by omega⟩
  | 2 => idD q.1 q.2
  | 3 => idA q.1 q.2

def origen (n : ℕ) : Fin 4 → ℝ
  | 0 => 1/2
  | 1 => 1/2
  | 2 => -(n:ℝ)
  | 3 => 0

theorem coordenada (q : PuntoV n) (k : Fin 4) :
    (n:ℝ)*(caraP q k).2 = (clave q k).val + origen n k := by
  have hn := Nat.zero_lt_of_lt q.1.isLt
  fin_cases k <;> simp only [clave,origen,caraP,ReinasEnergia.caras,linD,linA,medio] <;>
    field_simp <;> ring

theorem claveCara (p q : PuntoV n) (k : Fin 4) (h : clave p k = clave q k) :
    caraP p k = caraP q k := by
  fin_cases k
  · have hh := congrArg Fin.val h
    have he : p.1 = q.1 := Fin.ext hh
    simp [caraP,ReinasEnergia.caras,he]
  · have hh := congrArg Fin.val h
    have he : p.2 = q.2 := Fin.ext hh
    simp [caraP,ReinasEnergia.caras,he]
  · exact congrArg (linD n) h
  · exact congrArg (linA n) h

theorem inyectiva {i k : Fin 4} (hik : i ≠ k) (p : PuntoV n) :
    Set.InjOn (fun q => clave q k) (rectaDe p i : Set (PuntoV n)) := by
  intro x hx y hy h
  have he : caraP x i = caraP y i := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hd := claveCara x y k h
  obtain ⟨a,b⟩ := geoInter x.1 x.2 hik
  unfold caraP at he hd
  rw [he,hd,(geoInter y.1 y.2 hik).1] at a
  rw [he,hd,(geoInter y.1 y.2 hik).2] at b
  have hn := Nat.zero_lt_of_lt p.1.isLt
  exact Prod.ext (geoMedioIny hn a.symm) (geoMedioIny hn b.symm)

/-- El precio es lineal en el radio, sin factores de longitud de la diagonal. -/
theorem bandaRecta {i k : Fin 4} (hik : i ≠ k) (p : PuntoV n) (R : ℕ) (b : ℝ) :
    ((rectaDe p i).filter (fun q => |(caraP q k).2 - b| ≤ (R:ℝ)/n)).card ≤ 2*R+1 := by
  let s := (rectaDe p i).filter (fun q => |(caraP q k).2 - b| ≤ (R:ℝ)/n)
  let c := (n:ℝ)*b - origen n k
  have h : Set.InjOn (fun q => clave q k) (s : Set (PuntoV n)) :=
    (inyectiva hik p).mono (filter_subset _ _)
  have hs : s.image (fun q => clave q k) ⊆ ReinasC2Radios.Bandas.franja (2*n) c R := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    have hn := Nat.zero_lt_of_lt p.1.isLt
    have hp : (0:ℝ)<n := by positivity
    have ht := (mem_filter.mp hq).2
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← abs_mul,mul_sub,coordenada] at ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change |((clave q k).val:ℝ) - c| ≤ R
    rw [show ((clave q k).val:ℝ) - c =
      (clave q k).val + origen n k - (n:ℝ)*b by unfold c; ring]
    exact ht
  exact (card_image_of_injOn h).ge.trans
    ((card_le_card hs).trans (ReinasC2Radios.Bandas.cuenta _ _))


def cortes (a : Fin 6) (s t : ℝ) : Finset ℝ :=
  univ.biUnion fun j : Fin 6 => (esquinas a j s ∪ esquinas a j t) ∪ bordesH (a,t) j

theorem cuentaCortes (a : Fin 6) (s t : ℝ) : (cortes a s t).card ≤ 60 := by
  have h (j : Fin 6) : ((esquinas a j s ∪ esquinas a j t) ∪ bordesH (a,t) j).card ≤ 10 := by
    have hs : (esquinas a j s).card ≤ 4 := card_le_four
    have ht : (esquinas a j t).card ≤ 4 := card_le_four
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hs ht)) (ReinasOperador.bordes _ _).1)
  unfold cortes
  exact (card_biUnion_le_card_mul _ _ 10 (fun j _ => h j)).trans (by simp)

theorem sinSaltos {M : ℝ} (hM : ControlH P M) {a j : Fin 6} {s t x y d : ℝ}
    (hs : Dom a s) (ht : Dom a t) (hst : |t-s| ≤ d) (hxy : |y-x| ≤ d)
    (h : ∀ b ∈ cortes a s t, 2*d < |x-b|) :
    |Hfis P (a,t) (j,y) - Hfis P (a,s) (j,x)| ≤ 2*M*d := by
  have hm := hM.1
  have hd := (abs_nonneg _).trans hst
  have hx := ReinasOperador.saltoH hM a j s t x hs ht
  have he : (∑ b ∈ esquinas a j s ∪ esquinas a j t,
      if |x-b| ≤ 2*|t-s| then (1:ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro b hb
    have hh : b ∈ cortes a s t := mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _ hb⟩
    exact if_neg (not_le.mpr ((mul_le_mul_of_nonneg_left hst (by norm_num : (0:ℝ)≤2)).trans_lt (h b hh)))
  rw [he,mul_zero,add_zero] at hx
  have hv : ∀ b ∈ bordesH (a,t) j, b ∉ Set.Icc (min x y) (max x y) := by
    rintro b hb ⟨hl,hu⟩
    have hh : b ∈ cortes a s t := mem_biUnion.mpr ⟨j,mem_univ _,mem_union_right _ hb⟩
    apply (not_le.mpr (h b hh))
    rw [abs_le] at hxy ⊢
    rcases le_total x y with hle|hle
    · rw [min_eq_left hle] at hl
      rw [max_eq_right hle] at hu
      constructor <;> linarith
    rw [min_eq_right hle] at hl
    rw [max_eq_left hle] at hu
    constructor <;> linarith
  have hl := (hM.2.2 (a,t) j (min x y) (max x y) min_le_max
    ((ReinasOperador.bordes _ _).2 _ _ min_le_max hv)).2.2 x
    ⟨min_le_left _ _,le_max_left _ _⟩ y ⟨min_le_right _ _,le_max_right _ _⟩
  exact (abs_sub_le _ (Hfis P (a,t) (j,x)) _).trans ((add_le_add
    (hl.trans (mul_le_mul_of_nonneg_left hxy hm))
    (hx.trans (mul_le_mul_of_nonneg_left hst hm))).trans_eq (by ring))

theorem moduloJ (hN : nucleoFisicoJ P N) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ (a j : Fin 6) (s x : ℝ), Dom a s → Dom j x → |N.J (a,s) (j,x)| ≤ B) ∧
      ∀ (a j : Fin 6) (s t x y d : ℝ), Dom a s → Dom a t → Dom j x → Dom j y →
        |t-s| ≤ d → |y-x| ≤ d → (∀ b ∈ cortes a s t, 2*d < |x-b|) →
        |N.J (a,t) (j,y) - N.J (a,s) (j,x)| ≤ L*d := by
  obtain ⟨M,hM⟩ := controlH hN.choose
  obtain ⟨D,hD⟩ := moduloRegular hN
  obtain ⟨A,ha,hA⟩ := cotaCorreccionDominio hD
  have hm := hM.1
  have hd := hD.1
  have eq (x y : Linea) : N.J x y = ReinasOperador.correccion N x y - Hfis P x y := by
    rw [ReinasOperador.correccion,hN.choose_spec.1,add_sub_cancel_right]
  refine ⟨A+M,2*D+2*M,by positivity,by positivity,?_,?_⟩
  · intro a j s x hs hx
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add (hA (a,s) (j,x) hs hx) (hM.2.1 _ _))
  intro a j s t x y d hs ht hx hy hst hxy h
  rw [eq,eq,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add
    ((hD.2 a j s t x y hs ht hx hy).trans (mul_le_mul_of_nonneg_left (add_le_add hst hxy) hd))
    (sinSaltos hM hs ht hst hxy h)).trans_eq (by ring))

def excepcion (p : PuntoV n) (i k : Fin 4) (a : Fin 6) (s t : ℝ) (R : ℕ) :=
  (cortes a s t).biUnion fun b =>
    (rectaDe p i).filter fun q => |(caraP q k).2 - b| ≤ ((2*R:ℕ):ℝ)/n

theorem cupoExcepcion {i k : Fin 4} (hik : i ≠ k) (p : PuntoV n) (a : Fin 6)
    (s t : ℝ) (R : ℕ) : (excepcion p i k a s t R).card ≤ 60*(2*(2*R)+1) := by
  unfold excepcion
  exact (card_biUnion_le_card_mul _ _ _ (fun b _ => bandaRecta hik p (2*R) b)).trans
    (Nat.mul_le_mul_right _ (cuentaCortes _ _ _))

/-- Perturbación simultánea de ambos argumentos de J. El segundo
argumento puede moverse de modo distinto en cada casilla de la recta.
Los pesajes y la biyección de refinamiento no se presuponen. -/
theorem precioSeccion (hN : nucleoFisicoJ P N) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : PuntoV n) {i k : Fin 4}, i ≠ k →
      ∀ (a : Fin 6) (s t : ℝ), Dom a s → Dom a t → |t-s| ≤ (R:ℝ)/n →
      ∀ y : PuntoV n → ℝ, (∀ q ∈ rectaDe p i, Dom (caraP q k).1 (y q)) →
        (∀ q ∈ rectaDe p i, |y q - (caraP q k).2| ≤ (R:ℝ)/n) →
        (∑ q ∈ rectaDe p i, |N.J (a,t) ((caraP q k).1,y q) - N.J (a,s) (caraP q k)|)
          / (n:ℝ) ≤ C/n := by
  obtain ⟨B,L,hb,hl,hB,hL⟩ := moduloJ hN
  let U := 60*(2*(2*R)+1)
  refine ⟨L*R+(U:ℝ)*(B+B),by positivity,?_⟩
  intro n p i k hik a s t hs ht hst y hy he
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have hp : (0:ℝ)<n := by positivity
  let S := excepcion p i k a s t R
  have hS : S.card ≤ U := cupoExcepcion hik p a s t R
  have h (q : PuntoV n) (hq : q ∈ rectaDe p i) :
      |N.J (a,t) ((caraP q k).1,y q) - N.J (a,s) (caraP q k)| ≤
        L*((R:ℝ)/n) + (if q ∈ S then B+B else 0) := by
    by_cases hq' : q ∈ S
    · rw [if_pos hq']
      refine (abs_sub _ _).trans ?_
      exact (add_le_add (hB a _ t _ ht (hy q hq))
        (hB a _ s _ hs (dominio q k))).trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg hq',add_zero]
    refine hL a _ s t _ _ _ hs ht (dominio q k) (hy q hq) hst (he q hq) ?_
    intro b hcut
    apply lt_of_not_ge
    intro bad
    apply hq'
    refine mem_biUnion.mpr ⟨b,hcut,mem_filter.mpr ⟨hq,?_⟩⟩
    exact bad.trans_eq (by push_cast; ring)
  apply div_le_div_of_nonneg_right _ hp.le
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · have hcard : ((rectaDe p i).card:ℝ) ≤ n := by exact_mod_cast cupo p i
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ L*((R:ℝ)/n))).trans_eq
      (by field_simp)
  · have hs' : ((rectaDe p i).filter fun q => q ∈ S).card ≤ U :=
      (card_le_card (show (rectaDe p i).filter (fun q => q ∈ S) ⊆ S from
        fun q hq => (mem_filter.mp hq).2)).trans hS
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs') (by positivity)

end
end ReinasC2Respuesta.Lineas

