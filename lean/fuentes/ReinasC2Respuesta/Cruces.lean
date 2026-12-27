import ReinasC2Conjunto

/-! Cada variable recorre su propia malla. Se cambia sólo una casilla
por vez y las excepciones se cuentan en la malla pequeña. -/
namespace ReinasC2Respuesta.Cruces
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


variable {n m r : ℕ} {P : Perfil} {N : NucleoL}

/-- Radio en unidades de la coordenada de cara, antes de elegir la hoja. -/
def marca (t : ℝ) (b : ℝ) (n : ℕ) := if |t-b| ≤ 6/(n:ℝ) then (1:ℝ) else 0

theorem marcaPos (t b : ℝ) : 0 ≤ marca t b n := by unfold marca; split <;> norm_num

theorem marcaMedio (hn : 0<n) (a : Fin n → ℝ) :
    promedioPlano (fun p : PuntoV n => marca (medio p.2) (a p.1) n) ≤ 13/(n:ℝ) := by
  let c := fun i => (n:ℝ)*a i - 1/2
  have e (p : PuntoV n) : marca (medio p.2) (a p.1) n =
      ReinasC2Radios.Bandas.banda c 6 1 p := by
    have hp : (0:ℝ)<n := by positivity
    simp only [marca,ReinasC2Radios.Bandas.banda,ReinasC2Radios.Bandas.franja,
      mem_filter,mem_univ,true_and,Nat.cast_ofNat]
    refine if_congr ?_ rfl rfl
    rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul]
    have he : (medio p.2 - a p.1) * (n:ℝ) = (p.2.val:ℝ) - c p.1 := by
      unfold medio c
      field_simp
      ring
    rw [he]
  simp_rw [e]
  have h := ReinasC2Radios.Bandas.masaBanda hn c 6 (by norm_num : (0:ℝ) ≤ 1)
  norm_num at h
  exact h

theorem marcaHoja (hn : 0<n) (j : Fin 6) (b : ℝ) :
    promedioPlano (fun p : PuntoV n => marca (centroHoja p j).2 b n) ≤ 13/(n:ℝ) := by
  have h₀ : promedioPlano (fun p : PuntoV n => marca (medio p.1) b n) ≤ 13/(n:ℝ) := by
    have h := masaTranspuesta (fun p : PuntoV n => marca (medio p.2) b n)
    exact h.le.trans (marcaMedio hn (fun _ => b))
  have h₁ := marcaMedio hn (fun _ => b)
  have h₂ : promedioPlano (fun p : PuntoV n => marca (medio p.1 + -1 * medio p.2) b n) ≤
      13/(n:ℝ) := by
    refine le_trans (le_of_eq ?_) (marcaMedio hn (fun i => medio i - b))
    refine congrArg promedioPlano (funext fun p => ?_)
    rw [marca,marca,abs_sub_comm,show b-(medio p.1 + -1 * medio p.2) =
      medio p.2 - (medio p.1 - b) by ring]
  have h₃ : promedioPlano (fun p : PuntoV n => marca (medio p.1 + medio p.2) b n) ≤
      13/(n:ℝ) := by
    refine le_trans (le_of_eq ?_) (marcaMedio hn (fun i => b - medio i))
    refine congrArg promedioPlano (funext fun p => ?_)
    rw [marca,marca,show medio p.1 + medio p.2 - b = medio p.2 - (b-medio p.1) by ring]
  fin_cases j <;> norm_num [centroHoja,puntoHoja,ax,ay,geo3val,geo4val,geo5val] at * <;> assumption

def gasto (x : Linea) (n : ℕ) (p : PuntoV n) :=
  ∑ j : Fin 6, ∑ b ∈ bordesH x j, marca (centroHoja p j).2 b n

theorem gastoPos (x : Linea) (p : PuntoV n) : 0 ≤ gasto x n p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => marcaPos _ _

theorem gastoMedio (x : Linea) (hn : 0<n) :
    promedioPlano (gasto x n) ≤ 156/(n:ℝ) := by
  have e {ι : Type} (s : Finset ι) (f : ι → PuntoV n → ℝ) :
      promedioPlano (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, promedioPlano (f i) := by
    simp only [promedioPlano,← sum_div]
    rw [sum_comm]
  unfold gasto
  rw [e univ (fun j p => ∑ b ∈ bordesH x j, marca (centroHoja p j).2 b n)]
  have h (j : Fin 6) : promedioPlano (fun p : PuntoV n =>
      ∑ b ∈ bordesH x j, marca (centroHoja p j).2 b n) ≤ 2*(13/(n:ℝ)) := by
    rw [e (bordesH x j) (fun b p => marca (centroHoja p j).2 b n)]
    refine (sum_le_sum fun b _ => marcaHoja hn j b).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (ReinasOperador.bordes x j).1)
      (by positivity)
  refine (sum_le_sum fun j _ => h j).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

theorem cobra {x : Linea} (p : PuntoV n) (j : Fin 6) (b : ℝ) (hb : b ∈ bordesH x j)
    (h : |(centroHoja p j).2 - b| ≤ 6/(n:ℝ)) : 1 ≤ gasto x n p := by
  have hu : (1:ℝ) ≤ ∑ c ∈ bordesH x j, marca (centroHoja p j).2 c n := by
    have e : (1:ℝ) = marca (centroHoja p j).2 b n := (if_pos h).symm
    rw [e]
    exact single_le_sum (f:=fun c => marca (centroHoja p j).2 c n) (fun _ _ => marcaPos _ _) hb
  exact hu.trans (single_le_sum (f:=fun k => ∑ c ∈ bordesH x k, marca (centroHoja p k).2 c n)
    (fun _ _ => sum_nonneg fun _ _ => marcaPos _ _) (mem_univ j))

theorem oscilaH (hP : Fisico P) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x y, |cruza P x y| ≤ M+1) ∧
      ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m), cerca p q →
        ∀ (x : Linea) (i : Fin 4),
        |cruza P x (caraP p i) - cruza P x (caraP q i)| ≤
          6*M/(n:ℝ) + 2*M*gasto x n p := by
  obtain ⟨M,hM,hb,hs⟩ := seccionH hP
  refine ⟨M,hM,fun x y => ?_,?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hb x y)
      ((pendientes x y.1).2.2.trans (by norm_num)))
  intro n m p q hp x i
  let j := (caraP p i).1
  have ej : j = (caraP q i).1 :=
    hojasCarasCentro (parCentroSuma (p:=p) (q:=q) hp.1) i
  have ep : centroHoja p j = caraP p i := centroCara p i
  have eq : centroHoja q j = caraP q i := by rw [ej]; exact centroCara q i
  let a := (centroHoja p j).2
  let b := (centroHoja q j).2
  have hd : |b-a| ≤ 6/(n:ℝ) :=
    (distanciaPuntoHoja j _ _ _ _).trans (cercaDist hp)
  rw [← ep,← eq,cruza,cruza]
  change |(Hfis P x (j,a) - proy x.1 j) - (Hfis P x (j,b) - proy x.1 j)| ≤ _
  rw [sub_sub_sub_cancel_right,abs_sub_comm]
  by_cases h : ∃ t ∈ bordesH x j, |a-t| ≤ 6/(n:ℝ)
  · obtain ⟨t,ht,hu⟩ := h
    have hz := cobra p j t ht hu
    have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*M)
    exact ((abs_sub _ _).trans (add_le_add (hb x (j,b)) (hb x (j,a)))).trans
      (by linarith only [hz',show 0 ≤ 6*M/(n:ℝ) by positivity])
  have hx : ∀ t ∈ bordesH x j, t ∉ Set.Icc (min a b) (max a b) := by
    intro t ht ha
    apply h
    refine ⟨t,ht,?_⟩
    rw [abs_le] at hd ⊢
    rcases ha with ⟨hl,hu⟩
    rcases le_total a b with hab|hab
    · rw [min_eq_left hab] at hl
      rw [max_eq_right hab] at hu
      constructor <;> linarith
    rw [min_eq_right hab] at hl
    rw [max_eq_left hab] at hu
    constructor <;> linarith
  have he := hs x j (min a b) (max a b) min_le_max hx a
    ⟨min_le_left _ _,le_max_left _ _⟩ b ⟨min_le_right _ _,le_max_right _ _⟩
  refine he.trans ((mul_le_mul_of_nonneg_left hd hM).trans ?_)
  rw [show M*(6/(n:ℝ)) = 6*M/n by ring]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (gastoPos _ _))


/-! Comparación por fibras. Se exige que la otra malla tenga al menos
el tamaño de la malla inicial. El punto de la otra malla se deja fijo. -/

def Fibra (A : ℝ) (f : PuntoV n → ℝ) (g : PuntoV m → ℝ) : Prop :=
  (∀ x, |f x| ≤ A) ∧ (∀ y, |g y| ≤ A) ∧
    ∃ E : PuntoV n → ℝ, (∀ x, 0 ≤ E x) ∧ promedioPlano E ≤ A/n ∧
      ∀ x y, cerca x y → |f x - g y| ≤ A/n + E x

variable {A B : ℝ} {f u : PuntoV n → ℝ} {g v : PuntoV m → ℝ}

theorem sinGasto (ha : 0 ≤ A) (h : ∀ x, |f x| ≤ A) (k : ∀ y, |g y| ≤ A)
    (t : ∀ x y, cerca x y → |f x - g y| ≤ A/n) : Fibra A f g := by
  refine ⟨h,k,fun _ => 0,fun _ => le_rfl,?_,fun x y e => ?_⟩
  · simp only [promedioPlano,sum_const_zero,zero_div]
    positivity
  simpa only [add_zero] using t x y e

theorem Fibra.mas (h : Fibra A f g) (k : Fibra B u v) :
    Fibra (A+B) (fun x => f x + u x) (fun y => g y + v y) := by
  obtain ⟨hf,hg,E,hE,e,c⟩ := h
  obtain ⟨hu,hv,L,hL,l,d⟩ := k
  refine ⟨fun x => (abs_add_le _ _).trans (add_le_add (hf x) (hu x)),
    fun y => (abs_add_le _ _).trans (add_le_add (hg y) (hv y)),
    fun x => E x + L x,fun x => add_nonneg (hE x) (hL x),?_,?_⟩
  · simpa only [promedioPlano,sum_add_distrib,add_div] using add_le_add e l
  intro x y t
  rw [add_sub_add_comm,add_div,show A/(n:ℝ)+B/n+(E x+L x) = (A/n+E x)+(B/n+L x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (c x y t) (d x y t))

theorem Fibra.neg (h : Fibra A f g) :
    Fibra A (fun x => -f x) (fun y => -g y) := by
  obtain ⟨hf,hg,E,hE,e,c⟩ := h
  refine ⟨fun x => by simpa using hf x,fun y => by simpa using hg y,E,hE,e,?_⟩
  intro x y t
  rw [neg_sub_neg,abs_sub_comm]
  exact c x y t

theorem Fibra.por (ha : 0 ≤ A) (hb : 0 ≤ B) (h : Fibra A f g) (k : Fibra B u v) :
    Fibra (A*B+A*B) (fun x => f x * u x) (fun y => g y * v y) := by
  obtain ⟨hf,hg,E,hE,e,c⟩ := h
  obtain ⟨hu,hv,L,hL,l,d⟩ := k
  have hj : A*B ≤ A*B+A*B := le_add_of_nonneg_right (by positivity)
  refine ⟨fun x => (productoAbsoluto (hf x) (hu x)).trans hj,
    fun y => (productoAbsoluto (hg y) (hv y)).trans hj,
    fun x => E x * B + A * L x,fun x => add_nonneg (mul_nonneg (hE x) hb)
      (mul_nonneg ha (hL x)),?_,?_⟩
  · have ee : promedioPlano (fun x => E x * B + A * L x) =
        promedioPlano E * B + A * promedioPlano L := by
      simp only [promedioPlano,sum_add_distrib,← sum_mul,← mul_sum]
      ring
    rw [ee]
    exact (add_le_add (mul_le_mul_of_nonneg_right e hb)
      (mul_le_mul_of_nonneg_left l ha)).trans_eq (by ring)
  intro x y t
  rw [show f x*u x-g y*v y=(f x-g y)*u x+g y*(u x-v y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (productoAbsoluto (c x y t) (hu x))
    (productoAbsoluto (hg y) (d x y t))).trans_eq (by ring))

def Uno (F : Integrando) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0<r →
    ∀ m : ℕ, n ≤ m → ∀ q : PuntoV m,
      Fibra C (fun p => F n m p q) (fun p => F (r*n) m p q)

def invierte (F : Integrando) : Integrando := fun n m p q => F m n q p

def Dos (F : Integrando) : Prop := Uno F ∧ Uno (invierte F)

variable {F G : Integrando}

theorem Uno.mas (h : Uno F) (k : Uno G) :
    Uno (fun n m p q => F n m p q + G n m p q) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := k
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with n a b r hr m hm q
  exact (a r hr m hm q).mas (b r hr m hm q)

theorem Uno.neg (h : Uno F) : Uno (fun n m p q => -F n m p q) := by
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A,ha,?_⟩
  filter_upwards [hA] with n a r hr m hm q
  exact (a r hr m hm q).neg

theorem Uno.por (h : Uno F) (k : Uno G) :
    Uno (fun n m p q => F n m p q * G n m p q) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := k
  refine ⟨A*B+A*B,by positivity,?_⟩
  filter_upwards [hA,hB] with n a b r hr m hm q
  exact Fibra.por ha hb (a r hr m hm q) (b r hr m hm q)

theorem Dos.mas (h : Dos F) (k : Dos G) :
    Dos (fun n m p q => F n m p q + G n m p q) :=
  ⟨h.1.mas k.1,h.2.mas k.2⟩

theorem Dos.menos (h : Dos F) (k : Dos G) :
    Dos (fun n m p q => F n m p q - G n m p q) := by
  simp only [sub_eq_add_neg]
  exact h.mas ⟨k.1.neg,k.2.neg⟩

theorem Dos.por (h : Dos F) (k : Dos G) :
    Dos (fun n m p q => F n m p q * G n m p q) :=
  ⟨h.1.por k.1,h.2.por k.2⟩

theorem Dos.inv (h : Dos F) : Dos (invierte F) := ⟨h.2,h.1⟩

theorem cero : Dos (fun _ _ _ _ => 0) := by
  have hz : Uno (fun _ _ _ _ => 0) := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards with n r hr m hm q
    apply sinGasto le_rfl <;> simp
  exact ⟨hz,hz⟩

theorem suma {ι : Type} (s : Finset ι) (f : ι → Integrando) (h : ∀ i, Dos (f i)) :
    Dos (fun n m p q => ∑ i ∈ s, f i n m p q) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact cero
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).mas ih

def media (F : Integrando) (n m : ℕ) := promedioPlano fun q : PuntoV m =>
  promedioPlano fun p : PuntoV n => F n m p q

theorem mediaInv (F : Integrando) (n m : ℕ) :
    media (invierte F) m n = media F n m := by
  simp only [media,invierte,promedioPlano,← sum_div]
  rw [sum_comm]
  ring

theorem Uno.mueve (h : Uno F) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0<r → ∀ m : ℕ, n ≤ m →
      |media F (r*n) m - media F n m| ≤ C/n := by
  obtain ⟨A,ha,hA⟩ := h
  refine ⟨A+2*A+A,?_⟩
  filter_upwards [hA,eventually_gt_atTop 0] with n h hn r hr m hm
  apply cotaPromedioPlano (hn.trans_le hm)
  intro q
  obtain ⟨a,b,E,e,t,k⟩ := h r hr m hm q
  exact (ReinasC2Radios.Bandas.cota hn hr ha _ _ E a b e k).trans
    ((add_le_add le_rfl t).trans_eq (by ring))

theorem Dos.tasa (h : Dos F) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0<r →
      |media F (r*n) (r*n) - media F n n| ≤ C/n := by
  obtain ⟨A,hA⟩ := h.1.mueve
  obtain ⟨B,hB⟩ := h.2.mueve
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with n a b r hr
  have h₁ := a r hr _ (Nat.le_mul_of_pos_left n hr)
  have h₂ := b r hr n le_rfl
  rw [mediaInv,mediaInv] at h₂
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem Dos.limite (h : Dos F) :
    ∃ a D : ℝ, Tendsto (fun n => media F n n) atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |media F n n - a| ≤ D/n := by
  obtain ⟨D,hD⟩ := h.tasa
  have ht : Tendsto (fun n : ℕ => D/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Refina (fun n => media F n n) := by
    intro ε he
    filter_upwards [hD,ht.eventually (gt_mem_nhds he)] with n hn h₁ r hr
    exact (hn r hr).trans_lt h₁
  obtain ⟨a,ha⟩ := ReinasC2Conjunto.Malla.refinaIff.mp hu
  refine ⟨a,D,ha,?_⟩
  filter_upwards [hD,eventually_gt_atTop 0] with n hn hp
  rw [abs_sub_comm]
  apply le_of_tendsto ((ha.comp (ReinasDoble.Fijos.porFijo hp)).sub_const (media F n n)).abs
  filter_upwards [eventually_gt_atTop 0] with m hm
  change |media F (n*m) (n*m) - media F n n| ≤ _
  rw [Nat.mul_comm]
  exact hn m hm


/-! Las estimaciones del núcleo se aplican con las dos orientaciones.
Al intercambiar argumentos se usa la simetría puntual sobre las caras. -/
def crucePar (P : Perfil) (i j : Fin 4) : Integrando := fun _ _ p q =>
  cruza P (caraP p i) (caraP q j)

theorem cruzaSim (P : Perfil) (x y : Linea) :
    cruza P x y = cruza P y x := by
  rw [cruza,cruza,ReinasOperador.simetria P x y,proy,proy,mul_comm]

theorem fibraH (hP : Fisico P) (i j : Fin 4) : Uno (crucePar P i j) := by
  obtain ⟨M,hm,hb,h⟩ := oscilaH hP
  let A := M+1+6*M+2*M*156
  have ha : M+1 ≤ A := by unfold A; linarith
  have hc : 6*M ≤ A := by unfold A; linarith
  have hd : 2*M*156 ≤ A := by unfold A; linarith
  refine ⟨A,by unfold A; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn r hr m hnm q
  let z := caraP q j
  refine ⟨fun x => (hb _ _).trans ha,fun y => (hb _ _).trans ha,
    fun x => 2*M*gasto z n x,fun x => mul_nonneg (by positivity) (gastoPos z x),?_,?_⟩
  · have eq : promedioPlano (fun x => 2*M*gasto z n x) = 2*M*promedioPlano (gasto z n) := by
      rw [promedioPlano,promedioPlano,← mul_sum,mul_div_assoc]
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (gastoMedio z hn) (by positivity : 0 ≤ 2*M)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd (by positivity)
  intro x y e
  change |cruza P (caraP x i) z - cruza P (caraP y i) z| ≤ A/n + 2*M*gasto z n x
  rw [cruzaSim P (caraP x i) z,cruzaSim P (caraP y i) z]
  exact (h x y e z i).trans (add_le_add (div_le_div_of_nonneg_right hc (by positivity)) le_rfl)

theorem ambosH (hP : Fisico P) (i j : Fin 4) : Dos (crucePar P i j) := by
  have he : invierte (crucePar P i j) = crucePar P j i := by
    funext n m p q
    exact cruzaSim P (caraP q i) (caraP p j)
  exact ⟨fibraH hP i j,he.symm ▸ fibraH hP j i⟩

def suavePar (N : NucleoL) (i j : Fin 4) : Integrando := fun _ _ p q =>
  suave N (caraP p i) (caraP q j)

theorem suaveSim (hN : nucleoFisicoJ P N) (x y : Linea) :
    suave N x y = suave N y x := by
  have he := ((ReinasGanancia.caras N (ReinasFirmada.seccionesPotencial hN)).2.2.2 x y).1
  rw [ReinasC2Campo.Malla.suave,ReinasC2Campo.Malla.suave,
    ReinasOperador.correccion,ReinasOperador.correccion,he,N.simH x y,proy,proy,mul_comm]

theorem fibraLisa (hN : nucleoFisicoJ P N) (i j : Fin 4) : Uno (suavePar N i j) := by
  obtain ⟨A,ha,hA⟩ := suaveUniforme hN j i
  have hc : A ≤ A+A := le_add_of_nonneg_right ha
  obtain ⟨K,hK⟩ := eventually_atTop.1 hA
  refine ⟨A+A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop K,eventually_gt_atTop 0] with n h hn r hr m hm q
  have hu := Nat.le_mul_of_pos_left n hr
  have he (x : PuntoV n) (y : PuntoV (r*n)) (t : cerca x y) :=
    hK n h _ hu x y t m m q q (cercaId q)
  have eq {k : ℕ} (x : PuntoV k) : suavePar N i j k m x q = parSuave N j i k m x q :=
    suaveSim hN _ _
  apply sinGasto (by positivity)
  · intro x
    rw [eq]
    exact (hK n h _ le_rfl x x (cercaId x) m m q q (cercaId q)).1.trans hc
  · intro y
    rw [eq]
    exact (hK _ (h.trans hu) _ le_rfl y y (cercaId y) m m q q (cercaId q)).1.trans hc
  intro x y t
  rw [eq,eq]
  have hle : 1/(m:ℝ) ≤ 1/(n:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)
  exact (he x y t).2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) ha).trans_eq
    (by ring))

theorem ambasLisas (hN : nucleoFisicoJ P N) (i j : Fin 4) : Dos (suavePar N i j) := by
  have he : invierte (suavePar N i j) = suavePar N j i := by
    funext n m p q
    exact suaveSim hN (caraP q i) (caraP p j)
  exact ⟨fibraLisa hN i j,he.symm ▸ fibraLisa hN j i⟩

theorem levanta {u : Valor} (hu : Concorde u) : Dos (fun n _ p _ => u n p) := by
  obtain ⟨A,ha,hA⟩ := hu
  obtain ⟨K,hK⟩ := eventually_atTop.1 hA
  have bh {m : ℕ} (hm : K ≤ m) (p : PuntoV m) : |u m p| ≤ A :=
    (hK m hm ⟨m,le_rfl,p,p,cercaId p⟩).1
  constructor
  · refine ⟨A,ha,?_⟩
    filter_upwards [eventually_ge_atTop K,eventually_gt_atTop 0] with n h hn r hr m hm q
    have he := Nat.le_mul_of_pos_left n hr
    refine sinGasto ha (bh h) (bh (h.trans he)) ?_
    intro x y e
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact (hK n h ⟨_,he,x,y,e⟩).2.2
  refine ⟨A,ha,?_⟩
  filter_upwards [eventually_ge_atTop K] with n h r hr m hm q
  refine sinGasto ha (fun _ => bh (h.trans hm) q) (fun _ => bh (h.trans hm) q) ?_
  intro x y e
  simp only [invierte,sub_self,abs_zero]
  positivity


def parCompleto (P : Perfil) (N : NucleoL) (i j k l : Fin 4) : Integrando := fun _ m p q =>
  conCruce P N (caraP p j) (caraP q k) (caraP p i) (caraP q l) * pesoPar k l m q

theorem dosPar (hN : nucleoFisicoJ P N) (i j k l : Fin 4) : Dos (parCompleto P N i j k l) := by
  have a := ambosH hN.choose j k
  have b := ambosH hN.choose i l
  have c := ambasLisas hN j k
  have d := ambasLisas hN i l
  exact (((a.por b).menos (c.por b)).menos (a.por d)).por
    (levanta (pesoParConcorde k l)).inv

def parFuera (P : Perfil) (N : NucleoL) (i j : Fin 4) : Integrando := fun n m p q =>
  if i=j then 0 else ∑ k, ∑ l, parCompleto P N i j k l n m p q

theorem dosFuera (hN : nucleoFisicoJ P N) (i j : Fin 4) : Dos (parFuera P N i j) := by
  unfold parFuera
  by_cases e : i=j
  · simp only [if_pos e]
    exact cero
  simp only [if_neg e]
  exact suma univ (fun k n m p q => ∑ l, parCompleto P N i j k l n m p q) fun k =>
    suma univ (parCompleto P N i j k) (dosPar hN i j k)

def completa (P : Perfil) (N : NucleoL) : Integrando := fun n m p q =>
  (∑ i, ∑ j, parFuera P N i j n m p q) * amplitud n p

theorem dosCompleta (hN : nucleoFisicoJ P N) : Dos (completa P N) := by
  have h := suma univ (fun i n m p q => ∑ j, parFuera P N i j n m p q)
    (fun i => suma univ (parFuera P N i) (dosFuera hN i))
  exact h.por (levanta masaConcorde)

theorem mediaSuma (f : Fin 4 → PuntoV n → ℝ) :
    promedioPlano (fun p => ∑ i, f i p) = ∑ i, promedioPlano (f i) := by
  simp only [promedioPlano,← sum_div]
  rw [sum_comm]

theorem completaExacta (P : Perfil) (N : NucleoL) (n : ℕ) :
    media (completa P N) n n = promedioPlano (libres (conCruce P N) n) := by
  rw [← mediaInv,media]
  refine congrArg promedioPlano (funext fun p => ?_)
  have he (i j : Fin 4) : promedioPlano (fun q : PuntoV n => parFuera P N i j n n p q) =
      if i=j then 0 else leePar (conCruce P N) i j n p := by
    unfold parFuera
    by_cases e : i=j
    · simp [e,promedioPlano]
    simp only [if_neg e]
    rw [mediaSuma (fun k q => ∑ l, parCompleto P N i j k l n n p q)]
    exact sum_congr rfl fun k _ => mediaSuma (fun l q => parCompleto P N i j k l n n p q)
  have hh (F : PuntoV n → ℝ) (a : ℝ) :
      promedioPlano (fun q => F q * a) = promedioPlano F * a := by
    rw [promedioPlano,promedioPlano,← sum_mul,div_mul_eq_mul_div]
  simp only [invierte,completa,ReinasC2Conjunto.Malla.libres]
  rw [hh (fun q => ∑ i, ∑ j, parFuera P N i j n n p q),
    mediaSuma (fun i q => ∑ j, parFuera P N i j n n p q)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mediaSuma (fun j q => parFuera P N i j n n p q)]
  exact sum_congr rfl fun j _ => he i j

theorem limiteCruces :
    ∃ a D : ℝ, Tendsto crucesMedia atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |crucesMedia n-a| ≤ D/n := by
  have hN : nucleoFisicoJ ReinasTriple.Malla.fisicas.choose fijo :=
    ReinasTriple.Malla.fisicas.choose_spec.choose_spec.1
  have h := (dosCompleta hN).limite
  simp only [completaExacta] at h
  exact h


/-- El pago de las dos trazas libres se ha completado. Quedan el
contacto y una lectura en la que las casillas comparten una línea. -/
def saldo (n : ℕ) :=
  ReinasC2Comparacion.Variacion.defecto n - promedioPlano (unaLinea fijo n) / 2

theorem exacta (n : ℕ) : saldoCruces n = saldo n - crucesMedia n/4 := by
  rw [saldoCruces,saldo]
  ring

theorem identifica (r : ℝ) :
    Tendsto saldoCruces atTop (𝓝 (r-limiteCruces.choose/4)) ↔
      Tendsto saldo atTop (𝓝 r) := by
  have ht := limiteCruces.choose_spec.choose_spec.1.div_const 4
  constructor
  · intro h
    have hh := h.add ht
    rw [sub_add_cancel] at hh
    apply hh.congr'
    filter_upwards with n
    rw [exacta,sub_add_cancel]
  intro h
  exact (h.sub ht).congr' (Eventually.of_forall fun n => (exacta n).symm)

theorem refina : Refina saldoCruces ↔ Refina saldo := by
  rw [ReinasC2Conjunto.Malla.refinaIff,ReinasC2Conjunto.Malla.refinaIff]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s+limiteCruces.choose/4,(identifica _).mp ?_⟩
    rw [add_sub_cancel_right]
    exact hs
  rintro ⟨r,hr⟩
  exact ⟨_,(identifica r).mpr hr⟩

theorem objetivo (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ Refina saldo :=
  (ReinasC2Conjunto.Malla.objetivoCruces hf hl).trans refina

def segundo (r : ℝ) := r-limiteCruces.choose/4-limiteLisa.choose/4+
  ReinasC2Conjunto.Malla.correccion+corrDos

theorem valor (hf : FilaCuarta 3) (hl : LlegaTres 2) (r : ℝ) :
    ConcluyeDos predictorFis (ReinasRefina.Cierre.principal+corrUno) (segundo r) ↔
      Tendsto saldo atTop (𝓝 r) :=
  (ReinasC2Conjunto.Malla.valorCruces hf hl (r-limiteCruces.choose/4)).trans (identifica r)

theorem tasaSaldo :
    Tasa (fun n => ReinasFibras.Malla.conjunto n - saldo n)
      (ReinasC2Conjunto.Malla.correccion-limiteLisa.choose/4-limiteCruces.choose/4) := by
  have h : Tasa crucesMedia limiteCruces.choose :=
    ⟨limiteCruces.choose_spec.choose,limiteCruces.choose_spec.choose_spec.2⟩
  obtain ⟨C,hC⟩ := ReinasC2Conjunto.Malla.tasaCruces.resta h.cuarto
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  have he : ReinasFibras.Malla.conjunto n - saldo n =
      (ReinasFibras.Malla.conjunto n - saldoCruces n) - crucesMedia n/4 := by
    rw [exacta]
    ring
  rw [he]
  exact hn

end
end ReinasC2Respuesta.Cruces

