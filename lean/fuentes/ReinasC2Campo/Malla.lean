import ReinasC2Gamma

/-! La parte discontinua del enlace se suma por la casilla del cruce.
Se conservan los dos márgenes, con las cuatro orientaciones originales. -/
namespace ReinasC2Campo.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Paso.Exterior (bruta dosFuentes jota cuadrados)
open ReinasC2Avance.Traza (aproximaEmisor emisor receptor axial axialConcorde sustituye aproxima sumaPar mediaFin)
open ReinasC2Gamma.Diagonal (barrido concordeD sumaBarrido codigoD enlaceSolo)
open ReinasFirmada.Doble (carga fija ambas sumaComun)
open ReinasFirmada (cargaOtra)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2700

variable {n m : ℕ} {u v : Valor} {P : Perfil} {N : NucleoL}

def Aproxima (u : Valor) := ∃ v, ReinasFirmada.Doble.comun v ∧ Par PuntoV u v

theorem constante (a : ℝ) : Aproxima (fun _ _ => a) :=
  ⟨_,ReinasFirmada.Doble.comun.fijaC a,cte PuntoV a⟩

theorem Aproxima.prod (h : Aproxima u) (g : Aproxima v) :
    Aproxima (fun n x => u n x * v n x) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := g
  exact ⟨_,a.prod c,b.por d⟩

theorem Aproxima.mas (h : Aproxima u) (g : Aproxima v) :
    Aproxima (fun n x => u n x + v n x) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := g
  exact ⟨_,a.suma c,b.mas d⟩

theorem Aproxima.menos (h : Aproxima u) (g : Aproxima v) :
    Aproxima (fun n x => u n x - v n x) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := g
  exact ⟨_,a.resta c,b.menos d⟩

theorem suma (f : Fin 4 → Valor) (h : ∀ i, Aproxima (f i)) :
    Aproxima (fun n p => ∑ i, f i n p) := by
  choose g hg he using h
  exact ⟨_,sumaComun univ g hg,sumaPar univ f g he⟩

theorem aproximaReceptor : Aproxima receptor := by
  obtain ⟨P,N,hN,hP,hc⟩ := fisicas
  have w : Aproxima pCel := by
    have hp : ReinasFirmada.Doble.comun (pesoV P) := pesoLipschitz hN.choose
    obtain ⟨A,ha,ht⟩ := hP
    refine ⟨_,hp,aproxima hp ha ?_⟩
    filter_upwards [ht,eventually_ge_atTop 1] with n hn h₁ p
    have he : (1:ℝ) ≤ n := by exact_mod_cast h₁
    rw [pCel,tablaCeldaV]
    exact (hn _ _).trans (div_le_div_of_nonneg_left ha (by positivity)
      (le_self_pow₀ he (by decide : (2:ℕ) ≠ 0)))
  have t (i : Fin 4) : Aproxima (presionCara i) := by
    obtain ⟨B,hb,_,_,h⟩ := ReinasFirmada.controlesCarga hN
    let k := ReinasFirmada.Doble.fija i
    have hl : ReinasFirmada.Doble.comun (fun _ p => ReinasFirmada.Doble.carga P N (centroHoja p k)) := by
      refine ⟨B,hb,?_⟩
      intro n m x y
      exact (h k _ _ (domPuntoHoja k (geoMedio x.1) (geoMedio x.2))
        (domPuntoHoja k (geoMedio y.1) (geoMedio y.2))).trans
        (mul_le_mul_of_nonneg_left (distanciaPuntoHoja k _ _ _ _) hb)
    have hh := (ReinasFirmada.Doble.comun.fijaC 3).prod hl
    obtain ⟨K,hk,hK⟩ := aproximaPresion hN hP hc
    refine ⟨_,hh,aproxima hh hk ?_⟩
    filter_upwards [hK,eventually_gt_atTop 0] with n hn h₀ p
    have he := hn h₀ (caraFisicaV h₀ p i)
    rw [fotoCeldaV,ambas p i] at he
    split at he
    · exact he
    rw [show ReinasFirmada.Doble.carga P N (ReinasFirmada.otraCopia (centroHoja p (ReinasFirmada.Doble.fija i))) = ReinasFirmada.Doble.carga P N (centroHoja p (ReinasFirmada.Doble.fija i)) from cargaOtra hN _] at he
    exact he
  have g := (constante 3).prod w
  have r := g.menos (suma _ t)
  have b := ((r.prod r).mas (((constante 2).prod g).prod r)).mas ((g.prod g).prod (constante 3⁻¹))
  have z := w.prod (b.menos (suma _ (fun i => (t i).prod (t i))))
  convert z using 1
  funext n p
  have hn := Nat.zero_lt_of_lt p.1.isLt
  simp only [receptor,ReinasC2Paso.Exterior.bruta,ReinasC2Paso.Exterior.fuente,cuadrados,fuenteBrutaV,
    ReinasTriple.Malla.comun,ReinasC2Paso.Exterior.jota,sumaCarasV hn,presionCara,pow_two,div_eq_mul_inv]

def foto (hn : 0<n) (p : PuntoV n) (i : Fin 4) := geoTestigo hn p.1 p.2 i

def lee (hn : 0<n) (u : Valor) (x : Etiqueta n hn) :=
  (∑ p : PuntoV n, ∑ i : Fin 4, if foto hn p i = x then u n p else 0) / (n:ℝ)

def haz (u : Valor) (i : Fin 4) : Valor := fun _ p =>
  let hn := Nat.zero_lt_of_lt p.1.isLt
  lee hn u (foto hn p i)

theorem leeCaraUnica (hn : 0<n) (p q : PuntoV n) (i : Fin 4) :
    (∑ j, if foto hn q j = foto hn p i then u n q else 0) =
      if caraFisicaV hn p i ∈ soportePuntoV q then u n q else 0 := by
  have eq (j) (h : foto hn q j = foto hn p i) : j = i := by
    have he := congrArg lineaFis h
    simp only [foto,geoFoto] at he
    exact (geoCara q.1 q.2 j).2.1.symm.trans
      ((congrArg (fun l => geoId l.1) he).trans (geoCara p.1 p.2 i).2.1)
  have mem : caraFisicaV hn p i ∈ soportePuntoV q ↔ foto hn q i = foto hn p i := by
    rw [soportePuntoV,reduce_mem,soporteCeldaV,caraFisicaV,sobreCara hn]
    simp only [Equiv.apply_symm_apply]
    constructor
    · rintro ⟨j,hj⟩
      exact (congrArg (foto hn q) (eq j hj.symm).symm).trans hj.symm
    · exact fun h => ⟨i,h.symm⟩
  rw [sum_eq_single i,if_congr mem rfl rfl]
  · exact fun j _ h => if_neg fun e => h (eq j e)
  · simp

theorem hazCuatro (u : Valor) :
    haz u 0 = axial true u ∧ haz u 1 = axial false u ∧
    haz u 2 = barrido false u ∧ haz u 3 = barrido true u := by
  have h (n : ℕ) (p q : PuntoV n) (i : Fin 4) :
      (∑ j, if foto (Nat.zero_lt_of_lt p.1.isLt) q j = foto (Nat.zero_lt_of_lt p.1.isLt) p i
        then u n q else 0) =
        if codigoCara p.1 p.2 i ∈ cuatro q.1 q.2 then u n q else 0 := by
    rw [leeCaraUnica]
    refine if_congr ?_ rfl rfl
    rw [soportePuntoV,reduce_mem,soporteCeldaV,caraFisicaV,enumeraFoto]
  have e (n : ℕ) (p q : PuntoV n) :
      (codigoCara p.1 p.2 0 ∈ cuatro q.1 q.2 ↔ q.1 = p.1) ∧
      (codigoCara p.1 p.2 1 ∈ cuatro q.1 q.2 ↔ q.2 = p.2) ∧
      (codigoCara p.1 p.2 2 ∈ cuatro q.1 q.2 ↔ idD p.1 p.2 = idD q.1 q.2) ∧
      (codigoCara p.1 p.2 3 ∈ cuatro q.1 q.2 ↔ idA p.1 p.2 = idA q.1 q.2) := by
    simp only [codigoCara,cuatro,idD,idA,mem_insert,mem_singleton,Fin.ext_iff]
    omega
  refine ⟨?_,?_,?_,?_⟩ <;> funext n p <;> simp only [haz,lee,h]
  · simp only [fun q => (e n p q).1,Fintype.sum_prod_type]
    rw [sum_comm]
    simp [ReinasC2Avance.Traza.axial,ReinasC2Avance.Traza.sustituye]
  · simp [fun q => (e n p q).2.1,Fintype.sum_prod_type,ReinasC2Avance.Traza.axial,ReinasC2Avance.Traza.sustituye]
  · simp [fun q => (e n p q).2.2.1,sumaBarrido,codigoD,mul_ite]
  · simp [fun q => (e n p q).2.2.2,sumaBarrido,codigoD,mul_ite]

theorem hazConcorde (h : Aproxima u) (i : Fin 4) : Concorde (haz u i) := by
  obtain ⟨v,hv,C,hc,he⟩ := h
  have aux (r : Bool) : Concorde (axial r u) := by
    apply ReinasTriple.Malla.conserva (axialConcorde r hv) hc
    filter_upwards [he,eventually_gt_atTop 0] with n hn hp p
    rw [ReinasC2Avance.Traza.axial,ReinasC2Avance.Traza.axial,← sub_div,← sum_sub_distrib]
    apply mediaFin hp
    intro j
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact (hn _).2.2
  have diag (r : Bool) : Concorde (barrido r u) := by
    apply ReinasTriple.Malla.conserva (concordeD r hv) hc
    filter_upwards [he,eventually_gt_atTop 0] with n hn hp p
    rw [barrido,barrido,← sub_div,← sum_sub_distrib]
    apply mediaFin (ReinasC2Gamma.Diagonal.longitudPos _)
    intro j
    rw [ReinasC2Gamma.Diagonal.valorD,ReinasC2Gamma.Diagonal.valorD,← mul_sub]
    apply (ReinasC2Gamma.Diagonal.escalaD _ _).trans
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact (hn _).2.2
  obtain ⟨a,b,c,d⟩ := hazCuatro u
  fin_cases i
  · change Concorde (haz u 0); rw [a]; exact aux true
  · change Concorde (haz u 1); rw [b]; exact aux false
  · change Concorde (haz u 2); rw [c]; exact diag false
  · change Concorde (haz u 3); rw [d]; exact diag true

def caraP (p : PuntoV n) (i : Fin 4) := ReinasEnergia.caras p.1 p.2 i

def cruza (P : Perfil) (x y : Linea) := Hfis P x y - proy x.1 y.1

theorem sumaConPeso (hn : 0<n) (P : Perfil) (F₀ : Etiqueta n hn → Etiqueta n hn → ℝ) :
    (∑ a, ∑ b, cruza P (lineaFis a) (lineaFis b) * F₀ a b) =
    ∑ p : PuntoV n, pesoV P n p * ∑ i, ∑ j, if i = j then 0
      else F₀ (foto hn p i) (foto hn p j) := by
  let F (p : ParGeo n) := ReinasEnergia.peso P p.1 p.2.1 *
    F₀ (geoMapa hn p).2 (geoMapa hn p).1
  let G (p : Etiqueta n hn × Etiqueta n hn) :=
    cruza P (lineaFis p.2) (lineaFis p.1) * F₀ p.2 p.1
  have hb : (∑ p ∈ univ.filter validoGeo, F p) = ∑ p ∈ univ.filter activoGeo, G p := by
    apply Finset.sum_bij (fun p _ => geoMapa hn p)
    · exact fun p hp => mem_filter.mpr ⟨mem_univ _,geoImg hn p (mem_filter.mp hp).2⟩
    · exact fun _ hp _ hq => geoUno hn (mem_filter.mp hp).2 (mem_filter.mp hq).2
    · intro p hp
      obtain ⟨q,hq,eq⟩ := geoTodos hn p (mem_filter.mp hp).2
      exact ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩,eq⟩
    · rintro ⟨i,j,a,b⟩ hp
      have h : a ≠ b := (mem_filter.mp hp).2
      have he := geoCoefCaras P (fun _ => 1) i j h
      simp only [geoCoef,mul_one] at he
      simp only [G,F,cruza,geoMapa,geoFoto,he,mul_assoc]
  have hg : (∑ p ∈ univ.filter activoGeo, G p) = ∑ p, G p := by
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have h' : ¬activoGeo p := fun hc => h (mem_filter.mpr ⟨hp,hc⟩)
    simp only [G,cruza,Hfis,if_neg (show (lineaFis p.1).2 ∉ activo (lineaFis p.2) (lineaFis p.1).1 from h'),
      zero_add,sub_self,zero_mul]
  rw [sum_comm]
  change (∑ j, ∑ i, G (j,i)) = _
  rw [← Fintype.sum_prod_type G,← hg,← hb]
  simp only [PuntoV,pesoV,sum_filter,ParGeo,Fintype.sum_prod_type,F,validoGeo,
    geoMapa,foto,mul_sum,mul_ite,mul_zero,Ne,ite_not]

theorem sumaCruce (hn : 0<n) (P : Perfil) (f g : Etiqueta n hn → ℝ) :
    (∑ a, ∑ b, cruza P (lineaFis a) (lineaFis b) * f a * g b) =
    ∑ p : PuntoV n, pesoV P n p * ∑ i, ∑ j, if i = j then 0
      else f (foto hn p i) * g (foto hn p j) := by
  simpa only [mul_assoc] using (sumaConPeso hn P (fun a b => f a * g b))

theorem integraLee (hn : 0<n) (u : Valor) (k : Etiqueta n hn → ℝ) :
    (∑ i, k i * lee hn u i) =
    (∑ p : PuntoV n, (∑ i, k (foto hn p i)) * u n p) / (n:ℝ) := by
  simp only [lee,← mul_div_assoc,← sum_div,mul_sum,mul_ite,mul_zero,sum_mul]
  rw [sum_comm]
  refine congrArg (· / (n:ℝ)) (sum_congr rfl fun p _ => ?_)
  rw [sum_comm]
  simp

def doble (K : Linea → Linea → ℝ) (n : ℕ) := promedioPlano fun p : PuntoV n =>
  promedioPlano (fun q : PuntoV n =>
    (∑ i, ∑ j, K (caraP p i) (caraP q j)) * receptor n q) * emisor n p

def desnudo (P : Perfil) : Valor := fun n p =>
  pesoV P n p * ∑ i, ∑ j, if i = j then 0 else haz emisor i n p * haz receptor j n p

theorem porCasillas (P : Perfil) (hn : 0<n) :
    doble (cruza P) n = promedioPlano (desnudo P n) := by
  have ht := sumaCruce hn P (lee hn emisor) (lee hn receptor)
  have hr (a : Etiqueta n hn) :
      (∑ b, cruza P (lineaFis a) (lineaFis b) * lee hn emisor a * lee hn receptor b) =
        ((∑ q, (∑ j, cruza P (lineaFis a) (caraP q j)) * receptor n q) / (n:ℝ)) *
          lee hn emisor a := by
    have h := integraLee hn receptor (fun b => cruza P (lineaFis a) (lineaFis b))
    simp only [foto,geoFoto] at h
    simp only [caraP]
    rw [← h,sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [sum_congr rfl (fun a _ => hr a),integraLee] at ht
  change _ = (∑ p, desnudo P n p)/(n:ℝ)^2
  rw [show (∑ p, desnudo P n p) = _ from ht.symm]
  simp only [doble,promedioPlano,foto,caraP,geoFoto,← sum_div,div_mul_eq_mul_div]
  rw [← div_mul_eq_div_div _ (n:ℝ) (n:ℝ),← pow_two]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  congr 1
  rw [sum_comm]
  simp only [sum_mul]

theorem desnudoConcorde (hN : nucleoFisicoJ P N) : Concorde (desnudo P) := by
  have hf (i j : Fin 4) : Concorde (fun n p =>
      if i = j then 0 else haz emisor i n p * haz receptor j n p) := by
    by_cases hij : i = j
    · simp only [if_pos hij]; exact cte Prueba 0
    simp only [if_neg hij]
    have a := hazConcorde (u:=emisor) aproximaEmisor i
    have b := hazConcorde aproximaReceptor j
    unfold Concorde at *
    exact a.por b
  have h := sumaFija univ (fun i n p => ∑ j, if i = j then 0 else haz emisor i n p * haz receptor j n p)
    (fun i => sumaFija univ (fun j n p => if i = j then 0 else haz emisor i n p * haz receptor j n p) (hf i))
  have w := comparacionPeso hN
  unfold Concorde at *
  exact w.por h

/-- La casilla de salida se puede cambiar sin cambiar la malla de la
sumatoria interior. Es esencial al usar la malla común de tamaño mn. -/
abbrev Integrando := ∀ n m, PuntoV n → PuntoV m → ℝ

def UniformeDos (F : Integrando) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m, n ≤ m → ∀ (p : PuntoV n) (q : PuntoV m), cerca p q →
    ∀ k l, ∀ (x : PuntoV k) (y : PuntoV l), cerca x y →
      |F n k p x| ≤ C ∧ |F m l q y| ≤ C ∧
      |F n k p x - F m l q y| ≤ C * (1/(n:ℝ) + 1/(k:ℝ))

theorem cercaId (p : PuntoV n) : cerca p p := ⟨rfl,by simp; positivity,by simp; positivity⟩

theorem cercaDist {p : PuntoV n} {q : PuntoV m} (h : cerca p q) :
    distanciaCentro p q ≤ 6/(n:ℝ) := (add_le_add h.2.1 h.2.2).trans_eq (by ring)

def integraDos (F : Integrando) : Valor := fun n p =>
  promedioPlano (fun q => F n n q p)

theorem mediaCota (hn : 0<n) (f : PuntoV n → ℝ) {B : ℝ} (h : ∀ p, |f p| ≤ B) :
    |promedioPlano f| ≤ B := by
  have ht := cotaPromedioPlano hn (g:=f) (f:=fun _ => 0) (B:=B) (by simpa using h)
  simpa [promedioPlano] using ht

theorem integraDosConcorde {F : Integrando} (h : UniformeDos F) : Concorde (integraDos F) := by
  obtain ⟨C,hc,hC⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  let A := fun n k (x : PuntoV k) => promedioPlano (fun q => F n k q x)
  have ac {n k : ℕ} (hn : N ≤ n) (p : PuntoV n) (x : PuntoV k) : |F n k p x| ≤ C :=
    (hN n hn n le_rfl p p (cercaId p) k k x x (cercaId x)).1
  have refina {n k l : ℕ} (hn : N ≤ n) (hp : 0<n) (hl : 0<l) (hk : n ≤ k)
      (x : PuntoV k) : |A (l*n) k x - A n k x| ≤ (2*C+2*C)/(n:ℝ) := by
    have hle := Nat.le_mul_of_pos_left n hl
    apply cotaJunta hp hl (by positivity : 0 ≤ 2*C) _ _
      (fun p => ac hn p x) (fun q => ac (hn.trans hle) q x)
    intro p q he
    have hh := (hN n hn _ hle p q he k k x x (cercaId x)).2.2
    have h' : 1/(k:ℝ) ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk)
    apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h') hc)) (Nat.cast_nonneg n)).trans_eq
    field_simp
    ring
  refine ⟨10*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp t
  have hm := hn.trans t.le
  have hl := hp.trans_le t.le
  have hc' : C ≤ 10*C := by linarith
  refine ⟨(mediaCota hp _ (fun q => ac hn q t.x)).trans hc',
    (mediaCota hl _ (fun q => ac hm q t.y)).trans hc',?_⟩
  have hu := refina hn hp hl le_rfl t.x
  have hv := refina hm hl hp le_rfl t.y
  rw [Nat.mul_comm n t.m] at hv
  have hv' := hv.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0:ℝ)<n) (by exact_mod_cast t.le))
  have hle := Nat.le_mul_of_pos_left n hl
  have h' : 1/((t.m*n:ℕ):ℝ) ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
  have hw : |A (t.m*n) n t.x - A (t.m*n) t.m t.y| ≤ C*(1/(n:ℝ)+1/(n:ℝ)) := by
    apply cotaPromedioPlano (Nat.mul_pos hl hp)
    intro q
    exact (hN _ (hn.trans hle) _ le_rfl q q (cercaId q) n t.m t.x t.y t.vinculo).2.2.trans
      (mul_le_mul_of_nonneg_left (add_le_add h' le_rfl) hc)
  rw [mul_comm,← le_div_iff₀ (by positivity : (0:ℝ)<n)]
  rw [abs_sub_comm] at hu
  exact ((abs_sub_le _ _ _).trans (add_le_add hu ((abs_sub_le _ _ _).trans
    (add_le_add hw hv')))).trans_eq (by ring)

theorem concordeReceptor : Concorde receptor := by
  have h := concordancia.1
  have k := dosFuentes.1
  unfold Concorde at *
  exact h.por k

theorem concordeEmisor : Concorde emisor := by
  have h := concordancia.1
  obtain ⟨a,b⟩ := ReinasC2Paso.Exterior.carasConcordes
  unfold Concorde at *
  exact h.por (a.menos b)

theorem dominio (p : PuntoV n) (i : Fin 4) :
    Dom (caraP p i).1 (caraP p i).2 := by
  have h := domPuntoHoja (caraP p i).1 (geoMedio p.1) (geoMedio p.2)
  change Dom (caraP p i).1 (centroHoja p (caraP p i).1).2 at h
  unfold caraP at *
  rw [centroCara] at h
  exact h

def lisa (N : NucleoL) (i j : Fin 4) : Integrando := fun n _ p x =>
  ReinasOperador.correccion N (caraP x i) (caraP p j) * receptor n p

theorem comparaDos {k l : ℕ} {D : ℝ} (hD : ModuloRegular N D)
    (p : PuntoV n) (q : PuntoV m) (he : cerca p q)
    (x : PuntoV k) (y : PuntoV l) (hx : cerca x y) (i j : Fin 4) :
    |ReinasOperador.correccion N (caraP x i) (caraP p j) -
      ReinasOperador.correccion N (caraP y i) (caraP q j)| ≤ 6*D*(1/(n:ℝ) + 1/(k:ℝ)) := by
  have hd := hD.1
  rw [abs_sub_comm]
  have hu := hD.2 (caraP x i).1 (caraP p j).1 (caraP x i).2 (caraP y i).2
    (caraP p j).2 (caraP q j).2 (dominio x i)
    (by rw [show (caraP x i).1 = (caraP y i).1 from hojasCarasCentro (parCentroSuma (p:=x) (q:=y) hx.1) i]
        exact dominio y i) (dominio p j)
    (by rw [show (caraP p j).1 = (caraP q j).1 from hojasCarasCentro (parCentroSuma (p:=p) (q:=q) he.1) j]
        exact dominio q j)
  have ax : (caraP x i).1 = (caraP y i).1 := hojasCarasCentro (parCentroSuma (p:=x) (q:=y) hx.1) i
  have ay : (caraP p j).1 = (caraP q j).1 := hojasCarasCentro (parCentroSuma (p:=p) (q:=q) he.1) j
  rw [show ((caraP x i).1,(caraP y i).2) = caraP y i from Prod.ext ax rfl,
    show ((caraP p j).1,(caraP q j).2) = caraP q j from Prod.ext ay rfl] at hu
  have dist {s t : ℕ} (z : PuntoV s) (w : PuntoV t) (h : cerca z w) (d : Fin 4) :
      |(caraP w d).2 - (caraP z d).2| ≤ 6/(s:ℝ) := by
    let r := (caraP z d).1
    have eq : centroHoja w r = caraP w d := by
      rw [show r = (caraP w d).1 from hojasCarasCentro (parCentroSuma (p:=z) (q:=w) h.1) d]
      exact centroCara w d
    rw [← eq,← show centroHoja z r = caraP z d from centroCara z d]
    exact (distanciaPuntoHoja r _ _ _ _).trans (cercaDist h)
  exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add (dist x y hx i)
    (dist p q he j)) hd).trans_eq (by ring))

theorem lisaUniforme (hN : nucleoFisicoJ P N) (i j : Fin 4) : UniformeDos (lisa N i j) := by
  obtain ⟨B,hb,hB⟩ := concordeReceptor
  obtain ⟨D,hD⟩ := moduloRegular hN
  obtain ⟨R,hr,hR⟩ := cotaCorreccionDominio hD
  have hd := hD.1
  refine ⟨6*D*B+R*B,by positivity,?_⟩
  filter_upwards [hB,eventually_gt_atTop 0] with n hn hp m hm p q he k l x y hx
  obtain ⟨ha,hb',hd'⟩ := hn ⟨m,hm,p,q,he⟩
  let a := ReinasOperador.correccion N (caraP x i) (caraP p j)
  let b := ReinasOperador.correccion N (caraP y i) (caraP q j)
  have u : |a| ≤ R := hR _ _ (dominio x i) (dominio p j)
  have v : |b| ≤ R := hR _ _ (dominio y i) (dominio q j)
  have hc : R*B ≤ 6*D*B+R*B := le_add_of_nonneg_left (by positivity)
  refine ⟨(productoAbsoluto u ha).trans hc,(productoAbsoluto v hb').trans hc,?_⟩
  have hdif : |a-b| ≤ 6*D*(1/(n:ℝ) + 1/(k:ℝ)) :=
    comparaDos hD p q he x y hx i j
  have ht : |receptor n p - receptor m q| ≤ B*(1/(n:ℝ) + 1/(k:ℝ)) := by
    have h : |receptor n p - receptor m q| ≤ B/(n:ℝ) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
      exact hd'
    rw [mul_add,mul_one_div]
    exact h.trans (le_add_of_nonneg_right (by positivity))
  change |a*receptor n p - b*receptor m q| ≤ _
  rw [show a*receptor n p - b*receptor m q =
    (a-b)*receptor n p + b*(receptor n p-receptor m q) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (productoAbsoluto hdif ha)
    (productoAbsoluto v ht)).trans_eq (by ring))

def regular (N : NucleoL) : Valor := fun n p =>
  (∑ i, ∑ j, integraDos (lisa N i j) n p) * emisor n p

theorem regularConcorde (hN : nucleoFisicoJ P N) : Concorde (regular N) := by
  have h := sumaFija univ (fun i n x => ∑ j, integraDos (lisa N i j) n x)
    (fun i => sumaFija univ (fun j => integraDos (lisa N i j))
      (fun j => integraDosConcorde (lisaUniforme hN i j)))
  have he := concordeEmisor
  unfold Concorde at h he ⊢
  exact h.por he

theorem quitaProy (p q : PuntoV n) :
    (∑ i, ∑ j, proy (caraP p i).1 (caraP q j).1) = 0 := by
  have h : (∑ i, omegaRC (caraP p i).1) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [caraP,ReinasEnergia.caras,linD,linA]
    split_ifs <;> norm_num [omegaRC,geo3val,geo4val,geo5val]
  simp only [proy,← sum_div,← mul_sum,← sum_mul,h,zero_mul,zero_div]

theorem juntaNucleos (hN : nucleoFisicoJ P N) (hn : 0<n) :
    doble N.J n = promedioPlano (regular N n) - promedioPlano (desnudo P n) := by
  rw [← porCasillas P hn,eq_sub_iff_add_eq]
  have hr : promedioPlano (regular N n) = doble (ReinasOperador.correccion N) n := by
    unfold doble
    refine congrArg promedioPlano (funext fun p => ?_)
    unfold ReinasC2Campo.Malla.regular integraDos promedioPlano lisa
    congr 1
    simp only [← sum_div,sum_mul]
    congr 1
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hr]
  have hH := hN.choose_spec.1
  have hh (p q : PuntoV n) :
      (∑ i, ∑ j, cruza P (caraP p i) (caraP q j)) =
      ∑ i, ∑ j, N.H (caraP p i) (caraP q j) := by
    simp only [cruza,hH,sum_sub_distrib,quitaProy,sub_zero]
  simp only [doble,hh,ReinasOperador.correccion,sum_add_distrib,add_mul,promedioPlano,add_div]


def potencia (X : Cortes) (n : ℕ) (p q : PuntoV n) :=
  amp X n (atomoCeldaV p,atomoCeldaV q)

def flujo (X : Cortes) : Valor := fun n p =>
  promedioPlano (fun q => potencia X n p q * receptor n q) * emisor n p

theorem flujoFisico (hn : 0<n) : enlaceSolo n = promedioPlano (flujo restoGram n) := by
  unfold enlaceSolo
  refine congrArg promedioPlano (funext fun p => ?_)
  simp only [flujo,promedioPlano,potencia,amp,receptor,pCel,ReinasDoble.Cubo.masa,ReinasC2Paso.Exterior.bruta,
    mul_sum,sum_div,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  field_simp
  ring

theorem flujoMuestra (N : NucleoL) (hn : 0<n) :
    promedioPlano (flujo (muestraJ N.J) n) = doble N.J n := by
  have he (p q : PuntoV n) :
      potencia (muestraJ N.J) n p q = ∑ i, ∑ j, N.J (caraP p i) (caraP q j) := by
    have hp : (0:ℝ)<n := by positivity
    simp only [potencia,amp,enlaceCarasV hn,mul_sum,muestraJ,dif_pos hn,Matrix.submatrix_apply,
      Matrix.smul_apply,smul_eq_mul,muestraInv,Matrix.of_apply,fotoCeldaV,caraP]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp
  unfold flujo doble
  simp only [he]

theorem corrigeFlujo (hc : comparable N) :
    Concorde (fun n p => flujo restoGram n p - flujo (muestraJ N.J) n p) := by
  obtain ⟨T,D,ht,hd,h⟩ := hc
  obtain ⟨A,ha,hA⟩ := amplifica (X:=restoGram) (Y:=muestraJ N.J) ht hd h
  obtain ⟨B,hb,hB⟩ := acotada concordeReceptor
  obtain ⟨C,hc,hC⟩ := acotada concordeEmisor
  apply ReinasTriple.Malla.conserva (f:=fun _ _ => 0) (cte Prueba 0)
    (by positivity : 0 ≤ A*B*C)
  filter_upwards [hA,hB,hC,eventually_gt_atTop 0] with n hn hv hu hp p
  have he : |promedioPlano (fun q => potencia restoGram n p q * receptor n q) -
      promedioPlano (fun q => potencia (muestraJ N.J) n p q * receptor n q)| ≤ A/n*B := by
    apply cotaPromedioPlano hp
    intro q
    rw [← sub_mul]
    refine productoAbsoluto ?_ (hv q)
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact (hn (atomoCeldaV p,atomoCeldaV q)).2.2
  rw [sub_zero,flujo,flujo,← sub_mul]
  exact (productoAbsoluto he (hu p)).trans_eq (by ring)

def integrando (P : Perfil) (N : NucleoL) : Valor := fun n p =>
  flujo restoGram n p - flujo (muestraJ N.J) n p + (regular N n p - desnudo P n p)

theorem representa (hN : nucleoFisicoJ P N) (hn : 0<n) :
    enlaceSolo n = promedioPlano (integrando P N n) := by
  rw [flujoFisico hn]
  have ht := (flujoMuestra N hn).trans (juntaNucleos hN hn)
  have h : promedioPlano (integrando P N n) =
      promedioPlano (flujo restoGram n) - promedioPlano (flujo (muestraJ N.J) n) +
      (promedioPlano (regular N n) - promedioPlano (desnudo P n)) := by
    simp only [integrando,promedioPlano,sum_add_distrib,sum_sub_distrib,add_div,sub_div]
  rw [h,← ht,sub_add_cancel]

theorem limiteEnlace : ∃ a D : ℝ, Tendsto enlaceSolo atTop (𝓝 a) ∧
    ∀ᶠ n : ℕ in atTop, |enlaceSolo n - a| ≤ D/n := by
  obtain ⟨P,N,hN,_,hc⟩ := fisicas
  have hi : Concorde (integrando P N) := by
    have a := corrigeFlujo (N:=N) hc
    have b := regularConcorde hN
    have c := desnudoConcorde hN
    unfold Concorde at a b c ⊢
    exact a.mas (b.menos c)
  obtain ⟨a,D,ha,hD⟩ := limiteConTasa hi
  refine ⟨a,D,ha.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (representa hN hn).symm
  filter_upwards [eventually_gt_atTop 0,hD] with n hn h
  rw [representa hN hn]
  exact h

def pendiente (n : ℕ) :=
  ReinasFibras.Malla.contacto n - ReinasC2Paso.Exterior.dosTrazas n / 4

theorem quitaEnlace (n : ℕ) :
    ReinasC2Gamma.Diagonal.pendiente n = pendiente n - enlaceSolo n / 4 := by
  rw [ReinasC2Gamma.Diagonal.pendiente,pendiente]
  ring

theorem reduce :
    (∃ b : ℝ, Tendsto ReinasC2Gamma.Diagonal.pendiente atTop (𝓝 b)) ↔
      ∃ b : ℝ, Tendsto pendiente atTop (𝓝 b) := by
  obtain ⟨a,_,ha,_⟩ := limiteEnlace
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+a/4,(hb.add (ha.div_const 4)).congr' ?_⟩
    filter_upwards with n
    rw [quitaEnlace,sub_add_cancel]
  rintro ⟨b,hb⟩
  refine ⟨b-a/4,(hb.sub (ha.div_const 4)).congr' ?_⟩
  exact Eventually.of_forall fun n => (quitaEnlace n).symm


/-! Dos inserciones diagonales en la traza de cuatro factores. -/
section CortesDobles
open ReinasC2Paso.Exterior (corte caraConcorde)

def z (n : ℕ) (i j : LineasD n) := (n:ℝ) * restoGram n i j

def ff (hn : 0<n) (i : LineasD n) := lineaFis (lineasHojas hn i)
def cr (P : Perfil) (hn : 0<n) (i j : LineasD n) := cruza P (ff hn i) (ff hn j)

def parD (K : LineasD n → LineasD n → ℝ) :=
  (∑ i, ∑ j, K i j * baseV n j * baseV n i) / (n:ℝ)^2

def trazaD (n : ℕ) := (restoGram n * corte n * restoGram n * corte n).trace

theorem trazaCuadrada (hn : 0<n) : trazaD n = parD (fun i j => z n i j ^ 2) := by
  change (∑ i, (restoGram n * corte n * restoGram n * corte n) i i) = _
  simp only [parD,z,ReinasC2Paso.Exterior.corte,Matrix.mul_diagonal,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [ReinasTriple.Malla.simetria n j i]
  field_simp
  ring

def alCruzar (P : Perfil) (i j : Fin 4) : Valor := fun n p =>
  (2*ReinasC2Paso.Exterior.cara i j n p + pesoV P n p) * baseCara j n p * baseCara i n p

def parteD (P : Perfil) : Valor := fun n p =>
  pesoV P n p * ∑ i, ∑ j, if i = j then 0 else alCruzar P i j n p

theorem parteDConcorde (hN : nucleoFisicoJ P N) (hP : Plano P) :
    Concorde (parteD P) := by
  have w := comparacionPeso hN
  have f (i j : Fin 4) : Concorde (fun n p => if i = j then 0 else alCruzar P i j n p) := by
    by_cases hij : i = j
    · simp only [if_pos hij]; exact cte Prueba 0
    simp only [if_neg hij]
    have hx := caraConcorde i j
    have hb := baseConcorde hN hP
    unfold Concorde at *
    exact ((((cte Prueba 2).por hx).mas w).por (hb j)).por (hb i)
  have a := sumaFija univ (fun i n p => ∑ j, if i = j then 0 else alCruzar P i j n p)
    (fun i => sumaFija univ (fun j n p => if i = j then 0 else alCruzar P i j n p) (f i))
  unfold Concorde at *
  exact w.por a

theorem trazaCruce (P : Perfil) (hn : 0<n) :
    parD (fun i j => cr P hn i j * (2*z n i j + cr P hn i j)) =
      promedioPlano (parteD P n) := by
  let B := (lineasHojas hn).symm
  let F := fun a b => (2*z n (B a) (B b) + cr P hn (B a) (B b)) *
    baseV n (B b) * baseV n (B a)
  have he := sumaConPeso hn P F
  rw [parD,promedioPlano]
  congr 1
  refine Eq.trans ?_ (he.trans ?_)
  · rw [← Equiv.sum_comp B]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp B]
    simp only [F,cr,ff,B,Equiv.apply_symm_apply,mul_assoc]
  unfold parteD
  refine sum_congr rfl fun p _ => congrArg (pesoV P n p * ·)
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases h : i = j
  · rw [if_pos h,if_pos h]
  have ht : cr P hn (B (foto hn p i)) (B (foto hn p j)) = pesoV P n p := by
    have hv := geoCoefCaras P (fun _ => 1) p.1 p.2 h
    simp only [geoCoef,mul_one] at hv
    simp only [cr,ff,B,foto,Equiv.apply_symm_apply,geoFoto,cruza,hv,pesoV]
  rw [if_neg h,if_neg h]
  unfold F
  exact (congrArg (fun x => (2*z n (B (foto hn p i)) (B (foto hn p j)) + x) *
    baseV n (B (foto hn p j)) * baseV n (B (foto hn p i))) ht)

def regularD (P : Perfil) (hn : 0<n) (i j : LineasD n) := z n i j + cr P hn i j

theorem descomponeD (P : Perfil) (hn : 0<n) :
    trazaD n = parD (fun i j => regularD P hn i j ^ 2) - promedioPlano (parteD P n) := by
  rw [trazaCuadrada hn,← trazaCruce P hn,parD,parD,parD,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold regularD
  ring

def suave (N : NucleoL) (x y : Linea) :=
  ReinasOperador.correccion N x y - proy x.1 y.1

def parSuave (N : NucleoL) (i j : Fin 4) : Integrando := fun _ _ p x =>
  suave N (caraP x i) (caraP p j)

theorem suaveUniforme (hN : nucleoFisicoJ P N) (i j : Fin 4) :
    UniformeDos (parSuave N i j) := by
  obtain ⟨D,hD⟩ := moduloRegular hN
  obtain ⟨R,hr,hR⟩ := cotaCorreccionDominio hD
  obtain ⟨V,hV⟩ := (Set.finite_range (fun ij : Fin 6 × Fin 6 => |proy ij.1 ij.2|)).bddAbove
  have hpro (a b : Fin 6) : |proy a b| ≤ |V| :=
    (show |proy a b| ≤ V from hV (show |proy a b| ∈ Set.range (fun ij : Fin 6 × Fin 6 => |proy ij.1 ij.2|) from ⟨(a,b),rfl⟩)).trans (le_abs_self _)
  have hd := hD.1
  refine ⟨6*D+(R+|V|),by positivity,?_⟩
  filter_upwards with n m hm p q he k l x y hx
  have hbound {s t : ℕ} (z : PuntoV s) (w : PuntoV t) :
      |suave N (caraP z i) (caraP w j)| ≤ 6*D+(R+|V|) :=
    (abs_sub _ _).trans ((add_le_add (hR _ _ (dominio z i) (dominio w j)) (hpro _ _)).trans
      (le_add_of_nonneg_left (by positivity)))
  refine ⟨hbound x p,hbound y q,?_⟩
  let a := ReinasOperador.correccion N (caraP x i) (caraP p j)
  let b := ReinasOperador.correccion N (caraP y i) (caraP q j)
  have hdif : |a-b| ≤ 6*D*(1/(n:ℝ) + 1/(k:ℝ)) :=
    comparaDos hD p q he x y hx i j

  have ax : (caraP x i).1 = (caraP y i).1 := hojasCarasCentro (parCentroSuma (p:=x) (q:=y) hx.1) i
  have ay : (caraP p j).1 = (caraP q j).1 := hojasCarasCentro (parCentroSuma (p:=p) (q:=q) he.1) j
  rw [parSuave,parSuave,suave,suave,ax,ay,sub_sub_sub_cancel_right]
  exact hdif.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem UniformeDos.mult {F G : Integrando} (f : UniformeDos F) (g : UniformeDos G) :
    UniformeDos (fun n k p x => F n k p x * G n k p x) := by
  obtain ⟨A,ha,hA⟩ := f
  obtain ⟨B,hb,hB⟩ := g
  refine ⟨A*B+A*B,by positivity,?_⟩
  filter_upwards [hA,hB] with n a b m hm p q h k l x y e
  obtain ⟨u,v,w⟩ := a m hm p q h k l x y e
  obtain ⟨r,s,t⟩ := b m hm p q h k l x y e
  have hc : A*B ≤ A*B+A*B := le_add_of_nonneg_right (by positivity)
  refine ⟨(productoAbsoluto u r).trans hc,(productoAbsoluto v s).trans hc,?_⟩
  rw [show F n k p x * G n k p x - F m l q y * G m l q y =
    (F n k p x - F m l q y) * G n k p x + F m l q y * (G n k p x - G m l q y) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (productoAbsoluto w r)
    (productoAbsoluto v t)).trans_eq (by ring))

theorem levantaDos (h : Concorde u) : UniformeDos (fun n _ p _ => u n p) := by
  obtain ⟨B,hb,he⟩ := h
  refine ⟨B,hb,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp m hm p q h k l x y e
  obtain ⟨a,b,c⟩ := hn ⟨m,hm,p,q,h⟩
  refine ⟨a,b,?_⟩
  rw [mul_add,mul_one_div]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  exact c

def pesoCorte : Valor := fun n p => 3*pCel n p^2

theorem pesoCC : Concorde pesoCorte := by
  have h := concordancia.1
  unfold Concorde at *
  exact (cte Prueba 3).por (h.pot 2)

def entreDos (K : ∀ n, PuntoV n → Fin 4 → PuntoV n → Fin 4 → ℝ) : Valor := fun n p =>
  (∑ i, ∑ j, promedioPlano (fun q => (K n p i q j * K n p i q j) * pesoCorte n q)) *
    pesoCorte n p

def fotoD (N : NucleoL) := entreDos fun _ p i q j => suave N (caraP p i) (caraP q j)

theorem fotoDConcorde (hN : nucleoFisicoJ P N) : Concorde (fotoD N) := by
  let A (i j : Fin 4) : Valor := integraDos fun n k p x =>
    (parSuave N i j n k p x * parSuave N i j n k p x) * pesoCorte n p
  have he (i j : Fin 4) : Concorde (A i j) := by
    have h := suaveUniforme hN i j
    exact integraDosConcorde ((h.mult h).mult (levantaDos pesoCC))
  have a := sumaFija univ (fun i n p => ∑ j, A i j n p) (fun i => sumaFija univ (A i) (he i))
  have b := pesoCC
  unfold Concorde at *
  exact a.por b

theorem margenDiago (hn : 0<n) (f : LineasD n → ℝ) :
    (∑ i, f i * baseV n i) =
      (∑ p, (∑ i, f (caraFisicaV hn p i)) * pesoCorte n p)/(n:ℝ) := by
  let Y : MatV n := Matrix.of fun _ j => f j
  have h := ReinasMetas.Malla.cargaLinea (tablaRaiz n) Y
    (caraFisicaV hn (⟨0,hn⟩,⟨0,hn⟩) 0)
  simp only [Y,Matrix.of_apply,soportePuntoV,sumaCarasV hn] at h
  simp only [ReinasTriple.Malla.porLinea hn,show ∀ i : LineasD n, f i * (3 * ReinasMetas.Malla.margen (tablaRaiz n) i) =
      3 * (f i * ReinasMetas.Malla.margen (tablaRaiz n) i) from fun _ => by ring,← mul_sum,h]
  simp only [pesoCorte,pCel,tablaCeldaV,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => by ring

def celdaD (P : Perfil) (n : ℕ) (p : PuntoV n) (i : Fin 4) (q : PuntoV n) (j : Fin 4) :=
  let hn := Nat.zero_lt_of_lt p.1.isLt
  regularD P hn (caraFisicaV hn p i) (caraFisicaV hn q j)

theorem parPorCeldas (P : Perfil) (hn : 0<n) :
    parD (fun i j => regularD P hn i j ^ 2) =
      promedioPlano (entreDos (celdaD P) n) := by
  let K := regularD P hn
  have he (i : LineasD n) : (∑ j, K i j ^ 2 * baseV n j * baseV n i) =
      ((∑ q, (∑ j, K i (caraFisicaV hn q j) ^ 2) * pesoCorte n q)/(n:ℝ)) * baseV n i := by
    rw [← sum_mul,margenDiago hn]
  rw [parD,sum_congr rfl (fun i _ => he i),margenDiago hn]
  unfold entreDos
  simp only [promedioPlano,← sum_div,div_mul_eq_mul_div,pow_two,celdaD,K]
  rw [← div_mul_eq_div_div _ (n:ℝ) (n:ℝ)]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [sum_mul]

theorem celdaDPar (hN : nucleoFisicoJ P N) (hc : comparable N) (i j : Fin 4) :
    ReinasDoble.Cubo.Par (fun n => PuntoV n × PuntoV n)
      (fun n w => celdaD P n w.1 i w.2 j) (fun _ w => suave N (caraP w.1 i) (caraP w.2 j)) := by
  obtain ⟨T,D,ht,hd,h⟩ := hc
  obtain ⟨A,ha,hA⟩ := suaveUniforme hN i j
  refine ⟨A+D,by positivity,?_⟩
  filter_upwards [h,hA,eventually_ge_atTop 1] with n hn hs hp w
  have h₀ : 0<n := hp
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h₂ := zero_lt_one.trans_le h₁
  let p := w.1
  let q := w.2
  let a := caraFisicaV h₀ p i
  let b := caraFisicaV h₀ q j
  have ub : |suave N (caraP p i) (caraP q j)| ≤ A :=
    (hs n le_rfl q q (cercaId q) n n p p (cercaId p)).1
  have e : (n:ℝ) * muestraJ N.J n a b = N.J (caraP p i) (caraP q j) := by
    simp only [a,b,muestraJ,dif_pos h₀,Matrix.submatrix_apply,Matrix.smul_apply,
      smul_eq_mul,muestraInv,Matrix.of_apply,fotoCeldaV,caraP]
    field_simp
  have he : celdaD P n p i q j - suave N (caraP p i) (caraP q j) =
      (n:ℝ)*(restoGram n - muestraJ N.J n) a b := by
    rw [Matrix.sub_apply,mul_sub,e]
    have hH := hN.choose_spec.1
    simp only [celdaD,regularD,z,cr,ff,cruza,fotoCeldaV,suave,ReinasOperador.correccion,hH,
      caraP,a,b]
    ring
  have hdif : (n:ℝ)*|celdaD P n p i q j - suave N (caraP p i) (caraP q j)| ≤ D := by
    rw [he,abs_mul,abs_of_pos h₂]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn.2 a b) h₂.le)
      h₂.le).trans_eq (by field_simp; ring)
  refine ⟨?_,ub.trans (le_add_of_nonneg_right hd),hdif.trans (le_add_of_nonneg_left ha)⟩
  have hu := (le_mul_of_one_le_left (abs_nonneg _) h₁).trans hdif
  change |celdaD P n p i q j| ≤ A+D
  linarith only [hu,ub,abs_sub_abs_le_abs_sub (celdaD P n p i q j) (suave N (caraP p i) (caraP q j))]

theorem celdasConcordes (hN : nucleoFisicoJ P N) (hc : comparable N) :
    Concorde (entreDos (celdaD P)) := by
  let J := fun n (p : PuntoV n) (i : Fin 4) (q : PuntoV n) (j : Fin 4) => suave N (caraP p i) (caraP q j)
  let A := fun (K : ∀ n, PuntoV n → Fin 4 → PuntoV n → Fin 4 → ℝ) i j n (p : PuntoV n) =>
    promedioPlano (fun q : PuntoV n => K n p i q j * K n p i q j * pesoCorte n q)
  have hw : ReinasDoble.Cubo.Par PuntoV pesoCorte pesoCorte := by
    obtain ⟨B,hb,h⟩ := acotada pesoCC
    exact ReinasDoble.Cubo.mismo hb h
  have ha (i j : Fin 4) : ReinasDoble.Cubo.Par PuntoV (A (celdaD P) i j) (A J i j) := by
    let W := fun n => PuntoV n × PuntoV n
    have h := celdaDPar hN hc i j
    have ht := (h.por h).por (hw.toma (J:=W) fun _ w => w.2)
    have hr := ht.media (K:=PuntoV) PuntoV (fun n _ _ => 1/(n:ℝ)^2)
      (fun _ p q => (p,q)) (show (0:ℝ) ≤ 1 from zero_le_one) (by
        filter_upwards [eventually_gt_atTop 0] with n hn p
        refine ⟨fun _ => by positivity,?_⟩
        simp only [sum_const,nsmul_eq_mul,card_univ,PuntoV,Fintype.card_prod,Fintype.card_fin,
          Nat.cast_mul]
        apply le_of_eq
        field_simp; ring)
    apply hr.igual
    filter_upwards with n p
    simp only [A,J,promedioPlano,← mul_sum]
    constructor <;> ring
  have hh := sumaPar univ (fun i n x => ∑ j, A (celdaD P) i j n x)
    (fun i n x => ∑ j, A J i j n x)
    (fun i => sumaPar univ (A (celdaD P) i) (A J i) (ha i))
  obtain ⟨C,hc,hC⟩ := hh.por hw
  apply ReinasTriple.Malla.conserva (fotoDConcorde hN) hc
  filter_upwards [hC,eventually_gt_atTop 0] with n hn hp p
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  exact (hn p).2.2

theorem limiteTrazaD : ∃ a D : ℝ, Tendsto trazaD atTop (𝓝 a) ∧
    ∀ᶠ n : ℕ in atTop, |trazaD n - a| ≤ D/n := by
  obtain ⟨P,N,hN,hP,hc⟩ := fisicas
  have h := celdasConcordes hN hc
  have k := parteDConcorde hN hP
  unfold Concorde at h k
  let F : Valor := fun n p => entreDos (celdaD P) n p - parteD P n p
  have he (n : ℕ) (hn : 0<n) : trazaD n = promedioPlano (F n) := by
    rw [descomponeD P hn,parPorCeldas P hn]
    simp only [F,promedioPlano,sum_sub_distrib,sub_div]
  obtain ⟨a,D,ha,hD⟩ := limiteConTasa (u:=F) (h.menos k)
  refine ⟨a,D,ha.congr' ?_,?_⟩
  · exact (eventually_gt_atTop 0).mono fun n hn => (he n hn).symm
  filter_upwards [eventually_gt_atTop 0,hD] with n hn h
  rw [he n hn]
  exact h

def dosTrazasSinD (n : ℕ) :=
  let X := restoGram n
  let K := ReinasC2Paso.Exterior.pares n
  2*(X*K*K).trace + (X*K*X*K).trace + 2*(X*K*X*corte n).trace

theorem trazaSepara (n : ℕ) :
    ReinasC2Paso.Exterior.dosTrazas n = dosTrazasSinD n + trazaD n := by
  have he : ReinasC2Paso.Exterior.matriz n = ReinasC2Paso.Exterior.pares n + corte n :=
    (sub_add_cancel _ _).symm
  let X := restoGram n
  let K := ReinasC2Paso.Exterior.pares n
  have h : (X*corte n*X*K).trace = (X*K*X*corte n).trace := by
    rw [Matrix.mul_assoc (X*corte n) X K,Matrix.trace_mul_comm,
      ← Matrix.mul_assoc (X*K) X (corte n)]
  rw [ReinasC2Paso.Exterior.dosTrazas,he]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,dosTrazasSinD,trazaD]
  dsimp only [X,K] at h
  rw [h]
  ring

def residual (n : ℕ) := ReinasFibras.Malla.contacto n - dosTrazasSinD n/4

theorem quitaD (n : ℕ) : pendiente n = residual n - trazaD n/4 := by
  rw [pendiente,residual,trazaSepara]
  ring

theorem reduceD :
    (∃ b : ℝ, Tendsto pendiente atTop (𝓝 b)) ↔
      ∃ b : ℝ, Tendsto residual atTop (𝓝 b) := by
  obtain ⟨a,_,ha,_⟩ := limiteTrazaD
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+a/4,(hb.add (ha.div_const 4)).congr' ?_⟩
    filter_upwards with n
    rw [quitaD,sub_add_cancel]
  rintro ⟨b,hb⟩
  refine ⟨b-a/4,(hb.sub (ha.div_const 4)).congr' ?_⟩
  exact Eventually.of_forall fun n => (quitaD n).symm

end CortesDobles

end
end ReinasC2Campo.Malla
