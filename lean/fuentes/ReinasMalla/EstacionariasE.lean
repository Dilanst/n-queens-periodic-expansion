import ReinasMalla.EstacionariasD

/-! # Inducción en el orden: las masas y la inversa tienen todos sus chorros mansos -/
namespace ReinasMalla
open Finset Filter Topology ReinasCoste ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas ReinasTramo
open ReinasConjunto
open ReinasComponentes (atomoCeldaV soporteCeldaV sumaCeldasV tablaCeldaV)
open ReinasC2Cierre.Celdas (clave)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {r n : ℕ}

/-! ## Los campos, con etiquetas de casilla -/

/-- La masa de una casilla, prolongada por cero. -/
def es_Q (n : ℕ) (x : Bool → ℤ) (t : ℝ) : ℝ := tablaZ (fun n => es_celdas (familiaRaiz n t)) n x
/-- u = n t q. -/
def es_U (n : ℕ) (x : Bool → ℤ) (t : ℝ) : ℝ := (n:ℝ)*t*es_Q n x t
/-- La respuesta. -/
def es_G (n : ℕ) (x : Bool → ℤ) (t : ℝ) : ℝ := tablaZ (fun n => es_celdas (respuestaEscala n t)) n x
/-- El exceso de la respuesta. -/
def es_I (n : ℕ) (x : Bool → ℤ) (t : ℝ) : ℝ :=
  tablaZ (fun n => es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a) n x
/-- La fuente. -/
def es_S (n : ℕ) (x : Bool → ℤ) (t : ℝ) : ℝ := tablaZ (fun n => es_celdas (es_fuente n t)) n x
/-- La inversa de la matriz corregida. -/
def es_Y (n : ℕ) (t : ℝ) : Matrix (LinFis n) (LinFis n) ℝ := es_fis (matrizR n t)⁻¹

/-- Una etiqueta de casilla está en el tablero o anula toda tabla. -/
theorem es_casilla (n : ℕ) (x : Bool → ℤ) : (∃ e : Fin n × Fin n, (∀ b, x b = if b then (e.2:ℤ) else e.1) ∧
    ∀ T : ∀ n, Fin n → Fin n → ℝ, tablaZ T n x = T n e.1 e.2) ∨
      ∀ T : ∀ n, Fin n → Fin n → ℝ, tablaZ T n x = 0 := by
  by_cases h : (0 ≤ x false ∧ x false < n) ∧ 0 ≤ x true ∧ x true < n
  · refine Or.inl ⟨(⟨(x false).toNat,by omega⟩,⟨(x true).toNat,by omega⟩),fun b => ?_,fun T => ?_⟩
    · cases b
      · simpa using h.1.1
      · simpa using h.2.1
    · unfold tablaZ; rw [dif_pos h]
  · exact Or.inr fun T => by unfold tablaZ; rw [dif_neg h]

theorem es_formaS (n : ℕ) (x : Bool → ℤ) (t : ℝ) :
    es_S n x t = 3*((n:ℝ)*(es_Q n x t*es_Q n x t*(1/(1-4*es_U n x t)))) := by
  unfold es_S es_U es_Q
  rcases es_casilla n x with ⟨e,_,h⟩ | h
  · simp only [h,es_celdas,es_fuente]
    rw [if_pos (es_cardCelda e)]
    rw [show 4*((n:ℝ)*t*familiaRaiz n t (atomoCeldaV (e.1,e.2))) =
      4*((n:ℝ)*t)*familiaRaiz n t (atomoCeldaV (e.1,e.2)) by ring]
    ring
  · simp only [h]; ring

theorem es_formaG (n : ℕ) (x : Bool → ℤ) (t : ℝ) :
    es_G n x t = es_Q n x t*(1-es_U n x t)*(1/(1-4*es_U n x t)) := by
  unfold es_G es_U es_Q
  rcases es_casilla n x with ⟨e,_,h⟩ | h
  · simp only [h,es_celdas,respuestaEscala]
    rw [if_pos (es_cardCelda e)]
    rw [show 4*((n:ℝ)*t*familiaRaiz n t (atomoCeldaV (e.1,e.2))) =
      4*((n:ℝ)*t)*familiaRaiz n t (atomoCeldaV (e.1,e.2)) by ring]
    ring
  · simp only [h]; ring

theorem es_formaI (n : ℕ) (x : Bool → ℤ) (t : ℝ) : es_I n x t = es_G n x t - es_Q n x t := by
  unfold es_I es_G es_Q
  rcases es_casilla n x with ⟨e,_,h⟩ | h
  · simp only [h]; rfl
  · simp only [h,sub_zero]

theorem es_ChU (h : es_Ch r es_Q) : es_Ch r es_U :=
  ((es_Ch.cte (mansa_n 1)).por (es_Ch.t.por h)).igual fun n _ x t => by unfold es_U; ring

theorem es_ChCuatro (h : es_Ch r es_Q) : es_Ch r fun n x t => 1/(1-4*es_U n x t) :=
  ((es_ChU h).escala 4).inversa (Eventually.of_forall fun n x => by simp [es_U])

theorem es_ChS (h : es_Ch r es_Q) : es_Ch r es_S :=
  (((es_Ch.cte (mansa_n 1)).por ((h.por h).por (es_ChCuatro h))).escala 3).igual fun n _ x t => by
    rw [es_formaS,pow_one]

theorem es_ChG (h : es_Ch r es_Q) : es_Ch r es_G :=
  ((h.por ((es_Ch.cte (mansa_cte 1)).menos (es_ChU h))).por (es_ChCuatro h)).igual fun n _ x t =>
    es_formaG n x t

theorem es_ChI (h : es_Ch r es_Q) : es_Ch r es_I :=
  ((es_ChG h).menos h).igual fun n _ x t => es_formaI n x t

/-! ## Las dos ecuaciones -/

/-- El segundo miembro de la ecuación de las masas. -/
def es_F (n : ℕ) (x : Bool → ℤ) (t : ℝ) : ℝ :=
  es_S n x t - es_G n x t * ∑ F, ∑ F', ∑ v ∈ lineasFis n F',
    nucleoDe (es_Y n t) (F,idx F (x false) (x true)) (F',v) * es_linea n (es_celdas (es_fuente n t)) F' v

theorem es_ecuacionQ (hn : 128 ≤ n) (hd : 0 < detFis n) (x : Bool → ℤ) :
    deriv (es_Q n x) =ᶠ[𝓝 0] es_F n x := by
  filter_upwards [es_sistema hn hd] with t ht
  unfold es_F es_S es_G
  rcases es_casilla n x with ⟨e,hx,h⟩ | h
  · have e1 : es_Q n x = fun t => familiaRaiz n t (atomoCeldaV e) := funext fun t => h _
    have e2 := hx false
    have e3 := hx true
    simp only [Bool.false_eq_true,if_false,if_true] at e2 e3
    rw [e1,ht,h,h,e2,e3]
    congr 2
    let w : Fam × ℤ → ℝ := fun l => es_linea n (es_celdas (es_fuente n t)) l.1 l.2
    let W : Fam × ℤ → ℝ := fun l => ∑ F', ∑ v ∈ lineasFis n F', nucleoDe (es_Y n t) l (F',v) * w (F',v)
    have hm : ReinasMascara.margen (inc n (raiz n)) univ (es_fuente n t) = fun j => w (clave j) :=
      funext fun j => es_margen (fun a ha => by unfold es_fuente; rw [if_neg ha]) j
    have hW : (matrizR n t)⁻¹.mulVec (fun j => w (clave j)) = fun i => W (clave i) :=
      funext fun i => es_matrizVector (by omega) w i
    rw [hm,hW]
    exact es_lectura W e
  · have e1 : es_Q n x = fun _ => 0 := funext fun t => h _
    rw [e1,h,h]
    simp

theorem es_ecuacionY (hn : 128 ≤ n) (hd : 0 < detFis n) (l l' : Fam × ℤ) :
    deriv (fun t => nucleoDe (es_Y n t) l l') =ᶠ[𝓝 0] fun t =>
      nucleoDe (-(es_Y n t * es_fis (es_prima (matrizR n) t) * es_Y n t)) l l' := by
  have h0 : (matrizR n 0).det ≠ 0 := (es_detCerca hn hd).self_of_nhds
  filter_upwards [es_inversaDeriv (M := matrizR n) (analiticaMatriz hn) h0] with t ht
  have e : es_prima (fun s => (matrizR n s)⁻¹) t =
      -((matrizR n t)⁻¹ * es_prima (matrizR n) t * (matrizR n t)⁻¹) := by
    ext i j; exact ht i j
  unfold es_Y
  rw [← es_fisPrima (fun s => (matrizR n s)⁻¹) t l l',e,es_fisMenos,es_fisPor,es_fisPor]

/-! ## Valores en t = 0 -/

theorem es_inicioQ (h : Mansa (tablaZ tablaRaiz)) : Mansa fun n x => es_Q n x 0 := by
  refine ((mansa_h 1).por h).igual fun n hn x => ?_
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold es_Q
  rcases es_casilla n x with ⟨e,_,hx⟩ | hx
  · rw [hx,hx,← tablaCeldaV e,pow_one,one_div,inv_mul_cancel_left₀ hp]; rfl
  · rw [hx,hx,mul_zero]

theorem es_inicioY (hn : 128 ≤ n) : nucleoDe (es_Y n 0) = inversaFis tablaRaiz n := by
  have h0 : 0 < n := by omega
  have hx : (fun i j : Fin n => tablaRaiz n i j / n) = casillaRaiz n := by
    funext i j
    rw [tablaRaiz,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    rfl
  have hm : matrizR n 0 = matrizW n (raiz n) (masaPoisson n (raiz n)) := by
    have hmass : (fun e => masaPoisson n (raiz n) (enumera (atomos n (raiz n)) e)) =
        puntoEscala n (raiz n) 0 := funext (fp_pesoEnumera n (raiz n) _)
    ext i j
    rw [matrizR,matrizW,Matrix.of_apply,Matrix.of_apply,hmass,fo_respuestaCero]
  unfold es_Y inversaFis
  rw [hx,hm,identificaW h0 ⟨_,perfilOrigen hn⟩,Matrix.inv_submatrix_equiv]
  unfold es_fis
  rw [dif_pos h0]
  refine congrArg nucleoDe ?_
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]

/-! ## Inducción -/

/-- La forma lineal de la familia F en las dos primeras etiquetas. -/
def es_cambioF (F : Fam) : Cambio Bool (Option Bool) :=
  match F with
  | .R => ⟨fun b => if b then lee1 none else lee1 (some false),0,0⟩
  | .C => ⟨fun b => if b then lee1 none else lee1 (some true),0,0⟩
  | .D => ⟨fun b => if b then lee1 none else lee1 (some false) - lee1 (some true),0,0⟩
  | .A => ⟨fun b => if b then lee1 none else lee1 (some false) + lee1 (some true),0,0⟩

theorem es_cambioLee (F : Fam) (n : ℕ) (y : Option Bool → ℤ) :
    (es_cambioF F).forma n y false = idx F (y (some false)) (y (some true)) ∧
      (es_cambioF F).forma n y true = y none := by
  cases F <;> simp only [es_cambioF,Cambio.forma,afin,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,
    Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,suma1,Pi.zero_apply,zero_mul,add_zero,idx,
    and_self]

/-- El segundo miembro de la ecuación de las masas no pierde chorros. -/
theorem es_ChF (hS : LeySuma) (hQ : es_Ch r es_Q) (hY : es_NC r es_Y) : es_Ch r es_F := by
  refine (es_ChS hQ).menos ((es_ChG hQ).por (es_Ch.suma univ fun F _ => es_Ch.suma univ fun F' _ => ?_))
  have h1 : es_Ch r fun n (y : Option Bool → ℤ) t =>
      nucleoDe (es_Y n t) (F,idx F (y (some false)) (y (some true))) (F',y none) :=
    ((hY F F').afina (es_cambioF F)).igual fun n _ y t => by
      rw [(es_cambioLee F n y).1,(es_cambioLee F n y).2]
  have h2 := ((es_ChS hQ).linea hS (T := fun t n => es_celdas (es_fuente n t)) F').renombra
    fun _ => (none : Option Bool)
  exact (h1.por h2).lineas hS F' fun n _ t hy => by
    rw [es_nucleoFuera (es_Y n t) (Or.inr fun h => hy (enTodas.mp h)),zero_mul]

theorem es_ChMatriz (hS : LeySuma) (hQ : es_Ch r es_Q) : es_NC r fun n t => es_fis (matrizR n t) := by
  intro F F'
  refine (es_Ch.matriz hS (G := fun t n => es_celdas (respuestaEscala n t))
    (I := fun t n => es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a)
    (es_ChG hQ) (es_ChI hQ) F F').cambia ?_
  filter_upwards [eventually_ge_atTop 128] with n hn x
  filter_upwards [puntoCerca hn] with t ht
  exact es_nucleoMatriz (by omega) ht F F' x

theorem es_ChPrima (hS : LeySuma) (hQ : es_Ch (r+1) es_Q) :
    es_NC r fun n t => es_fis (es_prima (matrizR n) t) := fun F F' =>
  ((es_ChMatriz hS hQ) F F').deriv.igual fun n _ _ t => es_fisPrima (matrizR n) t _ _

theorem es_anQ : es_An es_Q := by
  filter_upwards [eventually_ge_atTop 128] with n hn x
  rcases es_casilla n x with ⟨e,_,h⟩ | h
  · rw [show es_Q n x = fun t => familiaRaiz n t (atomoCeldaV e) from funext fun t => h _]
    exact fisAnalitica hn _
  · rw [show es_Q n x = fun _ => 0 from funext fun t => h _]
    exact analyticAt_const

theorem es_anY (F F' : Fam) : es_An fun n (x : Bool → ℤ) t => nucleoDe (es_Y n t) (F,x false) (F',x true) := by
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd x
  exact es_fisAnalitica (M := fun t => (matrizR n t)⁻¹) (es_inversaAnalitica (M := matrizR n)
    (analiticaMatriz hn) (es_detCerca hn hd).self_of_nhds) _ _

/-- Las masas y la inversa tienen chorros mansos de todo orden. -/
theorem es_todos (hS : LeySuma) (hT : Mansa (tablaZ tablaRaiz))
    (hI : ∀ F F', Mansa (nucleoZ (inversaFis tablaRaiz) F F')) (r : ℕ) : es_Ch r es_Q ∧ es_NC r es_Y := by
  induction r with
  | zero => exact ⟨⟨es_anQ,fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun F F' => ⟨es_anY F F',fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  | succ r ih =>
    obtain ⟨hQ,hY⟩ := ih
    have hQ' : es_Ch (r+1) es_Q := by
      refine es_Ch.sube es_anQ (es_inicioQ hT) ?_ (es_ChF hS hQ hY)
      filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd x using es_ecuacionQ hn hd x
    refine ⟨hQ',fun F F' => ?_⟩
    refine es_Ch.sube (es_anY F F') (es_desde (hI F F') ?_) ?_
      (((hY.por hS (es_ChPrima hS hQ')).por hS hY).menos F F')
    · filter_upwards [eventually_ge_atTop 128] with n hn x
      rw [es_inicioY hn]; rfl
    · filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd _ using es_ecuacionY hn hd _ _

end
end ReinasMalla
