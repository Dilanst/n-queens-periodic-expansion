import ReinasC2Paso

namespace ReinasC2Avance.Traza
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
open ReinasC2Paso.Exterior
open ReinasFirmada.Doble (sumaComun comunJ)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2500
variable {n m : ℕ} {u v : Valor}

def emisor : Valor := fun n p => pCel n p * (cruce n p - propios n p)
def receptor : Valor := fun n p => pCel n p * bruta n p

theorem aproxima {C : ℝ} (h : ReinasFirmada.Doble.comun v) (hc : 0 ≤ C)
    (he : ∀ᶠ n : ℕ in atTop, ∀ p, |u n p - v n p| ≤ C/n) : Par PuntoV u v := by
  obtain ⟨B,hb,ht⟩ := h.acota
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with n hn h₁ p
  have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have ha := hn p
  refine ⟨?_,(ht p).trans (le_add_of_nonneg_right hc),?_⟩
  · have ht' := abs_sub_abs_le_abs_sub (u n p) (v n p)
    linarith [ht p,div_le_self hc hp]
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity : (0:ℝ)<n)).mp ha).trans (le_add_of_nonneg_left hb)

theorem sumaPar {ι : Type} (s : Finset ι) (f g : ι → Valor)
    (h : ∀ i, Par PuntoV (f i) (g i)) :
    Par PuntoV (fun n x => ∑ i ∈ s, f i n x) (fun n x => ∑ i ∈ s, g i n x) := by
  induction s using Finset.induction_on with
  | empty => simpa using cte PuntoV 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).mas ih

/-- El extremo emisor no necesita conservar la clase de paridad. -/
theorem aproximaEmisor : ∃ v : Valor, ReinasFirmada.Doble.comun v ∧ Par PuntoV emisor v := by
  obtain ⟨P,N,hN,⟨A,ha,ht⟩,T,D,_,hd,h⟩ := fisicas
  have w : ReinasFirmada.Doble.comun (pesoV P) := pesoLipschitz hN.choose
  have hp : Par PuntoV pCel (pesoV P) := by
    apply aproxima w ha
    filter_upwards [ht,eventually_ge_atTop 1] with n hn h₁ p
    have hp : (1:ℝ) ≤ n := by exact_mod_cast h₁
    rw [pCel,tablaCeldaV]
    exact (hn _ _).trans (div_le_div_of_nonneg_left ha (by positivity)
      (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)))
  have hc (i j : Fin 4) : Par PuntoV (cara i j) (caraJ N i j) := by
    apply aproxima (comunJ hN i j) hd
    filter_upwards [h,eventually_gt_atTop 0] with n hn hn' p
    have ht' : (0:ℝ)<n := by positivity
    rw [ReinasC2Paso.Exterior.cara,← leeCara hn',← mul_sub,abs_mul,abs_of_pos ht']
    have he := hn.2 (caraFisicaV hn' p i) (caraFisicaV hn' p j)
    rw [Matrix.sub_apply] at he
    exact (mul_le_mul_of_nonneg_left he ht'.le).trans_eq (by field_simp; ring)
  have e := sumaComun univ (fun i n x => ∑ j, caraJ N i j n x)
    (fun i => sumaComun univ (caraJ N i) (comunJ hN i))
  have b := sumaComun univ (fun i => caraJ N i i) (fun i => comunJ hN i i)
  refine ⟨_,w.prod (e.resta b),?_⟩
  have he := sumaPar univ (fun i n x => ∑ j, cara i j n x)
    (fun i n x => ∑ j, caraJ N i j n x) (fun i => sumaPar univ (cara i) (caraJ N i) (hc i))
  have hb := sumaPar univ (fun i => cara i i) (fun i => caraJ N i i) (fun i => hc i i)
  apply (hp.por (he.menos hb)).igual
  filter_upwards [eventually_gt_atTop 0] with n hn p
  simp only [emisor,ReinasC2Paso.Exterior.cruce,propios,enlaceCarasV hn,diagonalLeidaV,
    sumaCarasV hn,mul_sum,ReinasC2Paso.Exterior.cara,and_self]

def sustituye (r : Bool) (x : PuntoV n) (j : Fin n) : PuntoV n :=
  if r then (x.1,j) else (j,x.2)

def axial (r : Bool) (f : Valor) : Valor := fun n x =>
  (∑ j, f n (sustituye r x j))/(n:ℝ)

theorem reparte {l : ℕ} (hn : 0<n) (hm : 0<m) (hl : l=m*n) (f : Fin n → ℝ) :
    ∃ i : Fin l → Fin n, (∀ k, |medio k - medio (i k)| ≤ 1/(n:ℝ)) ∧
      (∑ j, f j)/(n:ℝ) = (∑ k, f (i k))/(l:ℝ) := by
  subst l
  let i := fun k => ((divide n m).symm k).1
  refine ⟨i,fun k => ?_,?_⟩
  · simpa only [i,Prod.mk.eta,Equiv.apply_symm_apply] using
      centro ((divide n m).symm k).1 ((divide n m).symm k).2
  rw [← Equiv.sum_comp (divide n m) (fun k => f (i k)),Fintype.sum_prod_type]
  simp only [i,Equiv.symm_apply_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,Nat.cast_mul]
  field_simp
  ring

theorem mediaFin {C : ℝ} (hn : 0<n) {f : Fin n → ℝ} (h : ∀ j, |f j| ≤ C) :
    |(∑ j, f j)/(n:ℝ)| ≤ C := by
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n),div_le_iff₀ (by positivity : (0:ℝ)<n)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun j _ => h j).trans
  simp [mul_comm]

theorem axialConcorde (r : Bool) (h : ReinasFirmada.Doble.comun v) :
    Concorde (axial r v) := by
  obtain ⟨B,hb,hB⟩ := h.acota
  obtain ⟨D,hd,hD⟩ := h
  refine ⟨B+5*D,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn t
  have hm := hn.trans_le t.le
  have hp : (0:ℝ)<n := by positivity
  have he : (n:ℝ) ≤ t.m := by exact_mod_cast t.le
  have hg := le_add_of_nonneg_right (a:=B) (show 0 ≤ 5*D by positivity)
  unfold axial
  refine ⟨(mediaFin hn fun _ => hB _).trans hg,(mediaFin hm fun _ => hB _).trans hg,?_⟩
  obtain ⟨i,hi,ei⟩ := reparte hn hm rfl (fun j => v n (sustituye r t.x j))
  obtain ⟨j,hj,ej⟩ := reparte hm hn (Nat.mul_comm t.m n) (fun j => v t.m (sustituye r t.y j))
  rw [ei,ej,← sub_div,← sum_sub_distrib,mul_comm,← le_div_iff₀ hp]
  apply mediaFin (Nat.mul_pos hm hn)
  intro k
  rw [abs_sub_comm]
  apply (hD _ _).trans
  have hdist : |medio (j k) - medio (i k)| ≤ 2/(n:ℝ) := by
    have ha := abs_le.mp (hi k)
    have hb' := abs_le.mp ((hj k).trans (div_le_div_of_nonneg_left zero_le_one hp he))
    rw [abs_le,show (2:ℝ)/n=1/n+1/n by ring]
    constructor <;> linarith only [ha.1,ha.2,hb'.1,hb'.2]
  have hx := t.vinculo.2.1
  have hy := t.vinculo.2.2
  have hs : distanciaCentro (sustituye r t.x (i k)) (sustituye r t.y (j k)) ≤ 5/(n:ℝ) := by
    rw [show (5:ℝ)/n=2/n+3/n by ring]
    cases r <;> simp [sustituye,distanciaCentro] <;> linarith only [hdist,hx,hy]
  exact (mul_le_mul_of_nonneg_left hs hd).trans (by
    rw [add_div,show D * (5/(n:ℝ)) = 5*D/n by ring]
    exact le_add_of_nonneg_left (div_nonneg hb hp.le))

theorem axialEmisor (r : Bool) : Concorde (axial r emisor) := by
  obtain ⟨v,hv,C,hc,he⟩ := aproximaEmisor
  apply ReinasTriple.Malla.conserva (axialConcorde r hv) hc
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp p
  rw [axial,axial,← sub_div,← sum_sub_distrib]
  apply mediaFin hp
  intro j
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  exact (hn _).2.2

def ejes (n : ℕ) := promedioPlano fun p : PuntoV n =>
  (axial true emisor n p + axial false emisor n p) * receptor n p

theorem limiteEjes : ∃ a D : ℝ, Tendsto ejes atTop (𝓝 a) ∧
    ∀ᶠ n : ℕ in atTop, |ejes n - a| ≤ D/n := by
  have hf := axialEmisor true
  have hg := axialEmisor false
  have hp := concordancia.1
  have hb := dosFuentes.1
  unfold Concorde at hf hg hp hb
  exact limiteConTasa (u:=fun n p => (axial true emisor n p + axial false emisor n p) *
    receptor n p) ((hf.mas hg).por (hp.por hb))

def comunesEjes (p q : PuntoV n) : ℝ :=
  (if q.1 = p.1 then 1 else 0) + (if q.2 = p.2 then 1 else 0)

theorem recoge (f : PuntoV n → ℝ) (q : PuntoV n) :
    (∑ p, f p * comunesEjes p q) =
      (∑ j, f (q.1,j)) + ∑ j, f (j,q.2) := by
  simp only [comunesEjes,mul_add,sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type,sum_comm]
    simp [mul_ite]
  · rw [Fintype.sum_prod_type]
    simp [mul_ite]

def oblicuas (p q : PuntoV n) : ℝ :=
  (if idD q.1 q.2 = idD p.1 p.2 then 1 else 0) +
  (if idA q.1 q.2 = idA p.1 p.2 then 1 else 0) +
  enlaceV (restoGram n) (atomoCeldaV p) (atomoCeldaV q)

def fueraEjes (n : ℕ) := promedioPlano fun p : PuntoV n =>
  emisor n p * ∑ q : PuntoV n, oblicuas p q *
    (masa n (atomoCeldaV q) * ReinasC2Paso.Exterior.fuente n (atomoCeldaV q))

theorem separa (hn : 0<n) : viaLineas n = ejes n + fueraEjes n := by
  have ht (p q : PuntoV n) :
      transmisionV (restoGram n) (atomoCeldaV p) (atomoCeldaV q) =
        comunesEjes p q + oblicuas p q := by
    change comunesV p q + enlaceV _ _ _ = _
    rw [cuentaContactos hn,comunesEjes,oblicuas]
    ring
  let w := fun q : PuntoV n => masa n (atomoCeldaV q) *
    ReinasC2Paso.Exterior.fuente n (atomoCeldaV q)
  have he : (∑ p, emisor n p * ∑ q, comunesEjes p q * w q) =
      ∑ q : PuntoV n, (axial true emisor n q + axial false emisor n q) * receptor n q := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_mul,recoge]
    simp [axial,sustituye,w,receptor,ReinasC2Paso.Exterior.bruta,pCel,masa]
    field_simp
    <;> ring
  change promedioPlano (fun p : PuntoV n => emisor n p *
    ∑ q, transmisionV (restoGram n) (atomoCeldaV p) (atomoCeldaV q) * w q) = _
  simp only [ht,add_mul,sum_add_distrib,mul_add,promedioPlano,add_div]
  rw [he]
  rfl

/-- En la parte transportada sólo quedan las dos diagonales y el enlace. -/
def pendiente (n : ℕ) :=
  ReinasFibras.Malla.contacto n - (fueraEjes n + ReinasC2Paso.Exterior.dosTrazas n)/4

theorem quitaEjes (hn : 0<n) :
    ReinasC2Paso.Exterior.resto n = pendiente n - ejes n/4 := by
  rw [ReinasC2Paso.Exterior.resto,pendiente,separa hn]
  ring

theorem reduce :
    (∃ b : ℝ, Tendsto ReinasTriple.Malla.exterior atTop (𝓝 b)) ↔
      ∃ b : ℝ, Tendsto pendiente atTop (𝓝 b) := by
  rw [ReinasC2Paso.Exterior.reduce]
  obtain ⟨a,_,ha,_⟩ := limiteEjes
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+a/4,(hb.add (ha.div_const 4)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [quitaEjes hn,sub_add_cancel]
  rintro ⟨b,hb⟩
  refine ⟨b-a/4,(hb.sub (ha.div_const 4)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (quitaEjes hn).symm

end
end ReinasC2Avance.Traza
