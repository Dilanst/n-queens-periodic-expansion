import ReinasC2Avance

/-! Las dos diagonales de la traza física. Promediamos el emisor
a lo largo de la diagonal, sin alterar la paridad del receptor. -/
namespace ReinasC2Gamma.Diagonal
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
open ReinasC2Paso.Exterior (bruta dosFuentes)
open ReinasC2Avance.Traza (aproximaEmisor emisor receptor mediaFin reparte fueraEjes oblicuas)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700

variable {n m : ℕ} {v : Valor}

def refleja (b : Bool) (p : PuntoV n) : PuntoV n :=
  if b then (p.1,⟨n-1-p.2.val,by omega⟩) else p

theorem dobleReflejo (b : Bool) (p : PuntoV n) : refleja b (refleja b p) = p := by
  cases b
  · rfl
  · apply Prod.ext
    · rfl
    apply Fin.ext
    change n-1-(n-1-p.2.val) = p.2.val
    omega

theorem isometria (b : Bool) (p : PuntoV n) (q : PuntoV m) :
    distanciaCentro (refleja b p) (refleja b q) = distanciaCentro p q := by
  cases b
  · rfl
  have h {l : ℕ} (x : PuntoV l) : medio (refleja true x).2 = 1 - medio x.2 := by
    have hl : 0<l := Nat.zero_lt_of_lt x.2.isLt
    simp only [refleja,if_true,medio,Nat.cast_sub (by omega : x.2.val ≤ l-1),
      Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
    field_simp
    ring
  rw [distanciaCentro,h,h,sub_sub_sub_cancel_left,abs_sub_comm (medio p.2)]
  rfl

def largoD (p : PuntoV n) : ℕ :=
  n - (p.1.val-p.2.val) - (p.2.val-p.1.val)

theorem longitudPos (p : PuntoV n) : 0 < largoD p := by unfold largoD; omega

def recorre (p : PuntoV n) (i : Fin (largoD p)) : PuntoV n :=
  (⟨p.1.val-p.2.val+i.val, by have := i.isLt; unfold largoD at this; omega⟩,
   ⟨p.2.val-p.1.val+i.val, by have := i.isLt; unfold largoD at this; omega⟩)

def codigoD (b : Bool) (p : PuntoV n) :=
  if b then idA p.1 p.2 else idD p.1 p.2

theorem cambiaCodigo (b : Bool) (p : PuntoV n) :
    codigoD b p = idD (refleja b p).1 (refleja b p).2 := by
  cases b
  · rfl
  apply Fin.ext
  change p.1.val+p.2.val+1 = n+p.1.val-(n-1-p.2.val)
  omega

theorem sobreRecta (p : PuntoV n) (i : Fin (largoD p)) :
    idD p.1 p.2 = idD (recorre p i).1 (recorre p i).2 := by
  apply Fin.ext
  simp only [idD,recorre]
  omega

theorem cubreRecta (p q : PuntoV n) (h : idD p.1 p.2 = idD q.1 q.2) :
    ∃ i, recorre p i = q := by
  have he := congrArg Fin.val h
  simp only [idD] at he
  refine ⟨⟨min q.1.val q.2.val,by unfold largoD; omega⟩,?_⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [recorre] <;> omega

theorem sumaRecta (b : Bool) (p : PuntoV n) (f : PuntoV n → ℝ) :
    (∑ q, f q * (if codigoD b p = codigoD b q then 1 else 0)) =
      ∑ i, f (refleja b (recorre (refleja b p) i)) := by
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  symm
  refine sum_bij (fun i _ => refleja b (recorre (refleja b p) i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [mem_filter,cambiaCodigo,cambiaCodigo,dobleReflejo]
    exact ⟨mem_univ _,sobreRecta _ _⟩
  · intro i _ j _ hij
    have he := congrArg (refleja b) hij
    rw [dobleReflejo,dobleReflejo] at he
    have ht := congrArg (fun x : PuntoV n => x.1.val) he
    simp only [recorre] at ht
    exact Fin.ext (by omega)
  · intro q hq
    have he := (mem_filter.mp hq).2
    rw [cambiaCodigo,cambiaCodigo] at he
    obtain ⟨i,hi⟩ := cubreRecta _ _ he
    exact ⟨i,mem_univ _,(congrArg (refleja b) hi).trans (dobleReflejo b q)⟩

/-- Fracción del lado cubierta por la diagonal. -/
def fraccion (p : PuntoV n) := (largoD p:ℝ)/n

def inicioD (i j : Fin n) := ((i.val-j.val : ℕ):ℝ)/n

theorem intervalo (p : PuntoV n) : 0 ≤ fraccion p ∧ fraccion p ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
  unfold fraccion
  exact ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast (show largoD p ≤ n by
    unfold largoD; omega))⟩

theorem inicioPositivo (i j : Fin n) : inicioD i j = max (medio i - medio j) 0 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [medio,medio,← sub_div,add_sub_add_right_eq_sub,inicioD]
  by_cases h : j.val ≤ i.val
  · have hu : (j.val:ℝ) ≤ i.val := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr hu) hn.le)]
  · have hu : (i.val:ℝ) ≤ j.val := by exact_mod_cast le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hn.le)]

theorem fraccionResta (p : PuntoV n) :
    fraccion p = 1 - inicioD p.1 p.2 - inicioD p.2 p.1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
  have ht : (largoD p:ℝ) + ((p.1.val-p.2.val : ℕ):ℝ) + ((p.2.val-p.1.val : ℕ):ℝ) = n := by
    exact_mod_cast (show largoD p + (p.1.val-p.2.val) + (p.2.val-p.1.val) = n by
      unfold largoD; omega)
  unfold fraccion inicioD
  field_simp
  linarith

theorem coordenadasD (p : PuntoV n) (i : Fin (largoD p)) :
    medio (recorre p i).1 = inicioD p.1 p.2 + fraccion p * medio i ∧
    medio (recorre p i).2 = inicioD p.2 p.1 + fraccion p * medio i := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
  have hl := longitudPos p
  simp only [recorre,medio,inicioD,fraccion,Nat.cast_add]
  constructor <;> field_simp <;> ring

theorem mueveInicio (i j : Fin n) (k l : Fin m) :
    |inicioD k l - inicioD i j| ≤ |medio k - medio i| + |medio l - medio j| := by
  rw [inicioPositivo,inicioPositivo,abs_le]
  have ha := le_abs_self (medio k - medio i)
  have hb := neg_le_abs (medio k - medio i)
  have hc := le_abs_self (medio l - medio j)
  have hd := neg_le_abs (medio l - medio j)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem mueveFraccion (p : PuntoV n) (q : PuntoV m) :
    |fraccion q - fraccion p| ≤ 2 * distanciaCentro p q := by
  have h₁ := abs_le.mp (mueveInicio p.1 p.2 q.1 q.2)
  have h₂ := abs_le.mp (mueveInicio p.2 p.1 q.2 q.1)
  rw [fraccionResta,fraccionResta,distanciaCentro,abs_le]
  constructor <;> linarith

/-- El coste 1/largo de los centros se multiplica por largo/n antes
de comparar las dos mallas. -/
theorem pasoCorto (p : PuntoV n) (i : Fin (largoD p)) {t : ℝ}
    (h : |t - medio i| ≤ 1/(largoD p:ℝ)) :
    |fraccion p * t - fraccion p * medio i| ≤ 1/(n:ℝ) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (intervalo p).1]
  apply (mul_le_mul_of_nonneg_left h (intervalo p).1).trans_eq
  have hl : (largoD p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (longitudPos p).ne'
  rw [fraccion,div_mul_div_comm,mul_comm (n:ℝ),mul_div_mul_left _ _ hl]

theorem compara (p : PuntoV n) (q : PuntoV m) (hm : n ≤ m)
    (i : Fin (largoD p)) (j : Fin (largoD q)) {t : ℝ} (ht : |t| ≤ 1)
    (hi : |t - medio i| ≤ 1/(largoD p:ℝ)) (hj : |t - medio j| ≤ 1/(largoD q:ℝ)) :
    distanciaCentro (recorre p i) (recorre q j) ≤ 6 * distanciaCentro p q + 4/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt p.1.isLt
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hq := abs_le.mp ((pasoCorto q j hj).trans (one_div_le_one_div_of_le hn hm'))
  have hp := abs_le.mp (pasoCorto p i hi)
  have hmid : |fraccion q * t - fraccion p * t| ≤ 2 * distanciaCentro p q := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans (mueveFraccion p q)
  have hmueve : |fraccion q * medio j - fraccion p * medio i| ≤
      2 * distanciaCentro p q + 2/(n:ℝ) := by
    rw [abs_le,show (2:ℝ)/n=1/n+1/n by ring]
    have hh := abs_le.mp hmid
    constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2,hh.1,hh.2]
  have h₁ : |inicioD q.1 q.2 - inicioD p.1 p.2| ≤ distanciaCentro p q :=
    mueveInicio _ _ _ _
  have h₂ : |inicioD q.2 q.1 - inicioD p.2 p.1| ≤ distanciaCentro p q := by
    rw [distanciaCentro,add_comm]
    exact mueveInicio _ _ _ _
  rw [distanciaCentro,(coordenadasD p i).1,(coordenadasD q j).1,
    (coordenadasD p i).2,(coordenadasD q j).2,add_sub_add_comm,add_sub_add_comm]
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ hmueve))
    ((abs_add_le _ _).trans (add_le_add h₂ hmueve))).trans_eq
  ring

def valorD (b : Bool) (u : Valor) (p : PuntoV n) (i : Fin (largoD p)) : ℝ :=
  fraccion p * u n (refleja b (recorre p i))

def barrido (b : Bool) (u : Valor) : Valor := fun _ p =>
  (∑ i, valorD b u (refleja b p) i) / (largoD (refleja b p):ℝ)

theorem escalaD (p : PuntoV n) (x : ℝ) : |fraccion p * x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg (intervalo p).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (intervalo p).2

theorem cotaD {B : ℝ} (b : Bool) (p : PuntoV n) (h : ∀ q, |v n q| ≤ B) :
    |barrido b v n p| ≤ B := by
  apply mediaFin (longitudPos _)
  intro i
  exact (escalaD _ _).trans (h _)

theorem comparaValores {D B : ℝ} (hd : 0 ≤ D)
    (hD : ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m),
      |v m q - v n p| ≤ D * distanciaCentro p q)
    (hB : ∀ {n : ℕ} (p : PuntoV n), |v n p| ≤ B)
    (b : Bool) (p : PuntoV n) (q : PuntoV m) (hm : n ≤ m)
    (hc : distanciaCentro p q ≤ 6/(n:ℝ))
    (i : Fin (largoD p)) (j : Fin (largoD q)) {t : ℝ} (ht : |t| ≤ 1)
    (hi : |t - medio i| ≤ 1/(largoD p:ℝ)) (hj : |t - medio j| ≤ 1/(largoD q:ℝ)) :
    |valorD b v p i - valorD b v q j| ≤ (40*D + 12*B)/n := by
  let x := refleja b (recorre p i)
  let y := refleja b (recorre q j)
  have he : distanciaCentro x y ≤ 40/(n:ℝ) := by
    dsimp only [x,y]
    rw [isometria]
    apply (compara p q hm i j ht hi hj).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 6))
      (le_refl (4/(n:ℝ)))).trans_eq (by ring)
  have hf : |fraccion q - fraccion p| ≤ 12/(n:ℝ) := by
    apply (mueveFraccion p q).trans
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [abs_sub_comm]
  change |fraccion q * v m y - fraccion p * v n x| ≤ _
  rw [show fraccion q * v m y - fraccion p * v n x =
    fraccion q * (v m y - v n x) + (fraccion q - fraccion p) * v n x by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (fraccion q - fraccion p)]
  apply (add_le_add ((escalaD q _).trans ((hD x y).trans (mul_le_mul_of_nonneg_left he hd)))
    (mul_le_mul hf (hB x) (abs_nonneg _) (by positivity))).trans_eq
  ring

theorem concordeD (b : Bool) (h : ReinasFirmada.Doble.comun v) :
    Concorde (barrido b v) := by
  obtain ⟨B,hb,hB⟩ := h.acota
  obtain ⟨D,hd,hD⟩ := h
  refine ⟨40*D+12*B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn t
  have hp : (0:ℝ) < n := by positivity
  have hle : B ≤ 40*D+12*B := by linarith
  refine ⟨(cotaD b t.x (v:=v) hB).trans hle,(cotaD b t.y (v:=v) hB).trans hle,?_⟩
  let p := refleja b t.x
  let q := refleja b t.y
  have hc : distanciaCentro p q ≤ 6/(n:ℝ) := by
    dsimp only [p,q]
    rw [isometria,distanciaCentro]
    exact (add_le_add t.vinculo.2.1 t.vinculo.2.2).trans_eq (by ring)
  obtain ⟨i,hi,ei⟩ := reparte (longitudPos p) (longitudPos q) rfl (valorD b v p)
  obtain ⟨j,hj,ej⟩ := reparte (longitudPos q) (longitudPos p)
    (Nat.mul_comm (largoD q) (largoD p)) (valorD b v q)
  unfold barrido
  rw [ei,ej,← sub_div,← sum_sub_distrib,mul_comm,← le_div_iff₀ hp]
  apply mediaFin (Nat.mul_pos (longitudPos q) (longitudPos p))
  intro k
  have ht : |medio k| ≤ 1 := by rw [abs_of_nonneg (geoMedio k).1]; exact (geoMedio k).2
  exact comparaValores (v:=v) hd hD hB b p q t.le hc (i k) (j k) ht (hi k) (hj k)

theorem concordeEmisor (b : Bool) : Concorde (barrido b emisor) := by
  obtain ⟨v,hv,C,hc,h⟩ := aproximaEmisor
  apply ReinasTriple.Malla.conserva (concordeD b hv) hc
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp p
  rw [barrido,barrido,← sub_div,← sum_sub_distrib]
  apply mediaFin (longitudPos _)
  intro i
  rw [valorD,valorD,← mul_sub]
  apply (escalaD _ _).trans
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  exact (hn _).2.2

def diagonales (n : ℕ) := promedioPlano fun p : PuntoV n =>
  (barrido false emisor n p + barrido true emisor n p) * receptor n p

theorem limiteDiagonales : ∃ a D : ℝ, Tendsto diagonales atTop (𝓝 a) ∧
    ∀ᶠ n : ℕ in atTop, |diagonales n - a| ≤ D/n := by
  have hf := concordeEmisor false
  have hg := concordeEmisor true
  have hp := concordancia.1
  have hb := dosFuentes.1
  unfold Concorde at hf hg hp hb
  exact limiteConTasa (u:=fun n p => (barrido false emisor n p + barrido true emisor n p) *
    receptor n p) ((hf.mas hg).por (hp.por hb))

theorem sumaBarrido (b : Bool) (p : PuntoV n) :
    barrido b v n p =
      (∑ q, v n q * (if codigoD b p = codigoD b q then 1 else 0))/(n:ℝ) := by
  rw [sumaRecta]
  simp only [barrido,valorD,← mul_sum,fraccion]
  have hl : (largoD (refleja b p):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (longitudPos _).ne'
  rw [mul_div_assoc,div_mul_div_comm,mul_comm (n:ℝ),mul_div_mul_left _ _ hl]

def directas (p q : PuntoV n) : ℝ :=
  (if codigoD false q = codigoD false p then 1 else 0) +
  (if codigoD true q = codigoD true p then 1 else 0)

theorem sumaDirectas (p : PuntoV n) :
    barrido false emisor n p + barrido true emisor n p =
      (∑ q, emisor n q * directas q p)/(n:ℝ) := by
  rw [sumaBarrido,sumaBarrido]
  simp only [directas,mul_add,sum_add_distrib,add_div]

def enlaceSolo (n : ℕ) := promedioPlano fun p : PuntoV n =>
  emisor n p * ∑ q : PuntoV n,
    enlaceV (restoGram n) (atomoCeldaV p) (atomoCeldaV q) *
      (masa n (atomoCeldaV q) * ReinasC2Paso.Exterior.fuente n (atomoCeldaV q))

/-- La coincidencia de dos casillas aporta las dos orientaciones. -/
theorem separaDiagonales (hn : 0<n) : fueraEjes n = diagonales n + enlaceSolo n := by
  have ht (p q : PuntoV n) :
      oblicuas p q = directas p q +
        enlaceV (restoGram n) (atomoCeldaV p) (atomoCeldaV q) := rfl
  let w := fun q : PuntoV n => masa n (atomoCeldaV q) *
    ReinasC2Paso.Exterior.fuente n (atomoCeldaV q)
  have he : (∑ p, emisor n p * ∑ q, directas p q * w q) =
      ∑ q : PuntoV n, (barrido false emisor n q + barrido true emisor n q) * receptor n q := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_mul,sumaDirectas]
    simp only [w,receptor,ReinasC2Paso.Exterior.bruta,pCel,masa]
    field_simp
    ring
  change promedioPlano (fun p : PuntoV n => emisor n p *
    ∑ q, oblicuas p q * w q) = _
  simp only [ht,add_mul,sum_add_distrib,mul_add,promedioPlano,add_div]
  rw [he]
  rfl

/-- Se conserva la suma con sus signos originales. -/
def pendiente (n : ℕ) :=
  ReinasFibras.Malla.contacto n - (enlaceSolo n + ReinasC2Paso.Exterior.dosTrazas n)/4

theorem quitaDiagonales (hn : 0<n) :
    ReinasC2Avance.Traza.pendiente n = pendiente n - diagonales n/4 := by
  rw [ReinasC2Avance.Traza.pendiente,pendiente,separaDiagonales hn]
  ring

theorem reduce :
    (∃ b : ℝ, Tendsto ReinasC2Avance.Traza.pendiente atTop (𝓝 b)) ↔
      ∃ b : ℝ, Tendsto pendiente atTop (𝓝 b) := by
  obtain ⟨a,_,ha,_⟩ := limiteDiagonales
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b+a/4,(hb.add (ha.div_const 4)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [quitaDiagonales hn,sub_add_cancel]
  rintro ⟨b,hb⟩
  refine ⟨b-a/4,(hb.sub (ha.div_const 4)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (quitaDiagonales hn).symm

end
end ReinasC2Gamma.Diagonal
