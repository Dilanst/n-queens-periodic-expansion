import ReinasC2Comparacion

/-! Dos casillas libres para XKXK y XKXD. El peso de la diagonal
interior absorbe la segunda traza con su multiplicidad exacta. -/
namespace ReinasC2Conjunto.Malla
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto hiding corte
open ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente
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
open ReinasC2Campo.Malla (residual)
open ReinasFibras.Malla (conjunto)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3200


open ReinasC2Campo.Malla (caraP suave cruza parSuave suaveUniforme
  integraDos integraDosConcorde levantaDos pesoCorte pesoCC)
open ReinasC2Comparacion.Variacion (indice trazas)

variable {n : ℕ} {P : Perfil} {N : NucleoL}

abbrev Cuatro := Linea → Linea → Linea → Linea → ℝ

def producto (K : Linea → Linea → ℝ) : Cuatro := fun x y z w => K x y * K z w

def conCruce (P : Perfil) (N : NucleoL) : Cuatro := fun x y z w =>
  cruza P x y * cruza P z w - suave N x y * cruza P z w - cruza P x y * suave N z w

theorem separaProducto (hN : nucleoFisicoJ P N) (x y z w : Linea) :
    producto N.J x y z w = producto (suave N) x y z w + conCruce P N x y z w := by
  simp only [producto,conCruce,cruza,ReinasC2Campo.Malla.suave,ReinasOperador.correccion,hN.choose_spec.1]
  ring

def pesoPar (k l : Fin 4) : Valor := fun n q =>
  if k=l then 2*pesoCorte n q else amplitud n q

theorem pesoParConcorde (k l : Fin 4) : Concorde (pesoPar k l) := by
  unfold pesoPar
  by_cases e : k=l
  · simp only [if_pos e]
    have h := pesoCC
    unfold Concorde at *
    exact (cte Prueba 2).por h
  simp only [if_neg e]
  exact masaConcorde

def leePar (F : Cuatro) (i j : Fin 4) : Valor := fun n p =>
  ∑ k, ∑ l, promedioPlano (fun q : PuntoV n =>
    F (caraP p j) (caraP q k) (caraP p i) (caraP q l) * pesoPar k l n q)

def libres (F : Cuatro) : Valor := fun n p =>
  (∑ i, ∑ j, if i=j then 0 else leePar F i j n p) * amplitud n p

theorem separaLibres (hN : nucleoFisicoJ P N) (p : PuntoV n) :
    libres (producto N.J) n p =
      libres (producto (suave N)) n p + libres (conCruce P N) n p := by
  simp only [libres,← add_mul,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp only [leePar,separaProducto hN,promedioPlano,add_mul,sum_add_distrib,add_div,add_zero]

theorem parConcorde (hN : nucleoFisicoJ P N) (i j : Fin 4) :
    Concorde (leePar (producto (suave N)) i j) := by
  let A (k l : Fin 4) : Valor := integraDos fun n m p x =>
    (parSuave N j k n m p x * parSuave N i l n m p x) * pesoPar k l n p
  have h (k l : Fin 4) : Concorde (A k l) :=
    integraDosConcorde (((suaveUniforme hN j k).mult (suaveUniforme hN i l)).mult
      (levantaDos (pesoParConcorde k l)))
  exact sumaFija univ (fun k n p => ∑ l, A k l n p) fun k => sumaFija univ (A k) (h k)

theorem libresConcordes (hN : nucleoFisicoJ P N) :
    Concorde (libres (producto (suave N))) := by
  let A (i j : Fin 4) : Valor := fun n p =>
    if i=j then 0 else leePar (producto (suave N)) i j n p
  have h (i j : Fin 4) : Concorde (A i j) := by
    by_cases e : i=j
    · simp only [A,if_pos e]
      exact cte Prueba 0
    simp only [A,if_neg e]
    exact parConcorde hN i j
  have a := sumaFija univ (fun i n p => ∑ j, A i j n p) fun i => sumaFija univ (A i) (h i)
  have b := masaConcorde
  unfold Concorde at *
  exact a.por b

theorem leeDos (q : PuntoV n) (A : Fin 4 → Fin 4 → ℝ) :
    (∑ k, ∑ l, A k l * pesoPar k l n q) =
      (∑ k, ∑ l, if k=l then 0 else A k l * amplitud n q) +
      2*(∑ k, A k k)*pesoCorte n q := by
  rw [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have e (l : Fin 4) : A k l * pesoPar k l n q =
      (if k=l then 0 else A k l * amplitud n q) +
      (if k=l then 2*A k k*pesoCorte n q else 0) := by
    by_cases he : k=l
    · subst l; simp only [pesoPar,if_true]; ring
    simp [pesoPar,he]
  simp only [e,sum_add_distrib,Finset.sum_ite_eq,mem_univ,if_true]

theorem escalaPar (hn : 0<n) (q : PuntoV n) (A : Fin 4 → Fin 4 → ℝ) :
    (∑ k, ∑ l, ((n:ℝ)^2*A k l) * pesoPar k l n q) / (n:ℝ)^2 =
      (n:ℝ)*((∑ k, ∑ l, if k=l then 0 else A k l * masaK q) +
        2*((∑ k, A k k)*pesoCorte n q)/(n:ℝ)) := by
  have hp : (0:ℝ)<n := by positivity
  simp only [mul_assoc,← mul_sum]
  rw [mul_div_cancel_left₀ _ (by positivity),leeDos q A]
  have h (k l : Fin 4) :
      (if k=l then 0 else A k l * amplitud n q) =
        (n:ℝ)*(if k=l then 0 else A k l * masaK q) := by
    by_cases e : k=l
    · simp [e]
    simp only [if_neg e,amplitud]
    ring
  simp only [h,← mul_sum]
  field_simp
  ring

theorem fotoJ (N : NucleoL) (hn : 0<n) (p q : PuntoV n) (i j : Fin 4) :
    N.J (caraP p i) (caraP q j) =
      (n:ℝ) * muestraJ N.J n (caraFisicaV hn p i) (caraFisicaV hn q j) := by
  simp only [muestraJ,dif_pos hn,Matrix.submatrix_apply,Matrix.smul_apply,
    smul_eq_mul,muestraInv,Matrix.of_apply,fotoCeldaV,caraP]
  field_simp

theorem parExacto (hN : nucleoFisicoJ P N) (hn : 0<n) (p : PuntoV n) (i j : Fin 4) :
    let X := muestraJ N.J n
    let a := caraFisicaV hn p i
    let b := caraFisicaV hn p j
    leePar (producto N.J) i j n p =
      (n:ℝ)*(segundaK hn X a b + 2*segundaD hn X a b) := by
  let X := muestraJ N.J n
  let a := caraFisicaV hn p i
  let b := caraFisicaV hn p j
  let A := fun (q : PuntoV n) k l => X b (caraFisicaV hn q k) * X (caraFisicaV hn q l) a
  have e (q : PuntoV n) (k l : Fin 4) :
      producto N.J (caraP p j) (caraP q k) (caraP p i) (caraP q l) =
        (n:ℝ)^2 * A q k l := by
    rw [producto,((ReinasGanancia.caras N (ReinasFirmada.seccionesPotencial hN)).2.2.2
      (caraP p i) (caraP q l)).1,fotoJ N hn,fotoJ N hn]
    unfold A X a b
    ring
  have eq (q : PuntoV n) (k l : Fin 4) :
      caraFisicaV hn q k = caraFisicaV hn q l ↔ k=l :=
    ⟨fun h => indice hn h,fun h => congrArg (caraFisicaV hn q) h⟩
  simp only [leePar,promedioPlano,e,← sum_div]
  conv_lhs =>
    arg 1
    enter [2,k]
    rw [sum_comm]
  conv_lhs => arg 1; rw [sum_comm]
  rw [sum_div]
  have h (q : PuntoV n) := escalaPar hn q (A q)
  simp_rw [h]
  simp only [segundaK,ReinasC2Radios.Bandas.lee,segundaD,eq,
    ← mul_sum,sum_add_distrib,← sum_div,A,a,b,X,← mul_div_assoc]

def unaLinea (N : NucleoL) : Valor := fun n p =>
  let hn := Nat.zero_lt_of_lt p.1.isLt
  celda hn (misma hn (muestraJ N.J n)) p

theorem desarma (hN : nucleoFisicoJ P N) (p : PuntoV n) :
    fijas N n p = (2*unaLinea N n p + libres (producto N.J) n p)/4 := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have eq (i j : Fin 4) : caraFisicaV hn p i = caraFisicaV hn p j ↔ i=j :=
    ⟨fun h => indice hn h,fun h => congrArg (caraFisicaV hn p) h⟩
  simp only [fijas,trazas,unaLinea,libres,parExacto hN hn]
  rw [add_assoc]
  congr 2
  simp only [ReinasC2Radios.Bandas.celda,mul_sum,eq,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i=j
  · simp [e]
  simp only [if_neg e,amplitud]
  ring

def lisaMedia (n : ℕ) := promedioPlano (libres (producto (suave fijo)) n)

theorem limiteLisa :
    ∃ a D : ℝ, Tendsto lisaMedia atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |lisaMedia n-a| ≤ D/n :=
  limiteConTasa (libresConcordes ReinasTriple.Malla.fisicas.choose_spec.choose_spec.1)

/-- Suma que conserva el contacto, la incidencia común y todos los productos
con al menos un cruce. -/
def crucesMedia (n : ℕ) := promedioPlano
  (libres (conCruce ReinasTriple.Malla.fisicas.choose fijo) n)

def saldoCruces (n : ℕ) := ReinasC2Comparacion.Variacion.defecto n -
  (2 * promedioPlano (unaLinea fijo n) + crucesMedia n)/4

theorem saldoExacto (n : ℕ) :
    ReinasC2Comparacion.Variacion.defecto n - promedioPlano (fijas fijo n) =
      saldoCruces n - lisaMedia n / 4 := by
  have hN : nucleoFisicoJ ReinasTriple.Malla.fisicas.choose fijo :=
    ReinasTriple.Malla.fisicas.choose_spec.choose_spec.1
  simp only [saldoCruces,lisaMedia,crucesMedia,promedioPlano,desarma hN,
    separaLibres hN,← sum_div,sum_add_distrib,← mul_sum]
  ring

theorem conCruces (r : ℝ) :
    Tendsto (fun n => ReinasC2Comparacion.Variacion.defecto n -
      promedioPlano (fijas fijo n)) atTop (𝓝 (r-limiteLisa.choose/4)) ↔
      Tendsto saldoCruces atTop (𝓝 r) := by
  have h := limiteLisa.choose_spec.choose_spec.1.div_const 4
  constructor
  · intro h₁
    have h₂ := h₁.add h
    rw [sub_add_cancel] at h₂
    apply h₂.congr'
    filter_upwards with n
    rw [saldoExacto,sub_add_cancel]
  intro h₁
  exact (h₁.sub h).congr' (Eventually.of_forall fun n => (saldoExacto n).symm)

open MeasureTheory

/-- Los dos argumentos exteriores son arbitrarios. En particular se puede
integrar en el primero sin restringirlo a los nodos de la cuadratura. -/
theorem precioInterior (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0<n) (z y : Linea),
      |discrepancia hn (parContinuo N z y)| ≤ C/n := by
  obtain ⟨δ,_,_,d⟩ := datosFisicos hN.choose
  obtain ⟨W,he,hc,hq,hk,hl⟩ := nucleoHilbert (Hfis P) (ReinasL2.columnas P)
    (ReinasL2.operador hN.choose) (ReinasOperador.simetria P) d.adj d.pos d.energia
  have hw : nucleoFisicoJ P W := ⟨hN.choose,he,hc,hq,hk⟩
  have sec := ReinasFirmada.seccionesPotencial hw
  have em : Empareja W ReinasL2.Representa tab := by
    constructor
    · rw [he]; exact d.integrable
    · rw [he,hq,hc]; exact d.par
  obtain ⟨M,hM⟩ := controlH hN.choose
  have hm := hM.1
  have hh : ∀ x y, |W.H x y| ≤ M := by rw [he]; exact hM.2.1
  letI : IsFiniteMeasure tab := ⟨by rw [masaTab.1]; norm_num⟩
  have hcol := cotaIntegral W tab sec hq em hh masaTab.2.total
    (show 0 ≤ 3*M by positivity) (by nlinarith [sq_nonneg M])
  have est := correccionHilbert W sec hq d.pos hm (show 0 ≤ 3*M by positivity) hl hh hcol
  have hv := variacionFisicaCon saltoH W tab em he hM masaTab.2
  obtain ⟨_,ht,_,cut⟩ := productoHJ W he hM d.pos (by positivity) est hv
  let T := costeHilbert δ M (3*M)
  have ht' : 0 ≤ T := ht
  have hL : 0 ≤ precioHJ M T := by unfold precioHJ; positivity
  refine ⟨12*precioHJ M T + 100*(M*T),by positivity,?_⟩
  intro n hn z y
  have eq : parContinuo N z y = parContinuo W z y := by
    funext x
    rw [parContinuo,parContinuo,hN.choose_spec.1,he,unicaJ hN hw]
  obtain ⟨hi,heq⟩ := integralTab _ (integralPar hw z y).1
  have hv' : IntegracionHojas n (parHJ W z y) (∫ t, parContinuo W z y t ∂tab) := by
    apply integracionReal n hn
    · intro j
      simpa only [finHoja,parHJ,parContinuo] using hi j
    · simpa only [finHoja,parHJ,parContinuo] using heq
  obtain ⟨hc',hp,ha⟩ := cut z y
  have cc := celdasDominio n hn hc' hp ha hL hv'
  rw [eq,discrepancia,abs_sub_comm]
  exact (cuadraturaInv (by positivity) (tamFisico n hn) hL (mul_nonneg hm ht') cc).trans_eq
    (by ring)

end
end ReinasC2Conjunto.Malla

