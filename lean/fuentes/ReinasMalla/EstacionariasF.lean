import ReinasMalla.EstacionariasE

/-! # Lectura de la fila estacionaria con `ordenFila` -/
namespace ReinasMalla
open Finset Filter Topology ReinasCoste ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas ReinasTramo
open ReinasConjunto
open ReinasComponentes (atomoCeldaV soporteCeldaV sumaCeldasV)
open ReinasC2Cierre.Celdas (clave)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {V : Type} [Fintype V] {n : ℕ}

/-! ## Las casillas -/

/-- La suma de una tabla en todas las etiquetas de casilla. -/
theorem es_totalTabla (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    ∑ x ∈ cajaT Bool 1 n, tablaZ T n x = ∑ e : Fin n × Fin n, T n e.1 e.2 := by
  simp only [es_tablaSuma]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  let y : Bool → ℤ := fun b => if b then e.2 else e.1
  have hy : y ∈ cajaT Bool 1 n := by
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    rw [enCajaT]
    intro b
    rw [mem_Icc]
    cases b
    · change _ ≤ (e.1:ℤ) ∧ (e.1:ℤ) ≤ _
      constructor <;> push_cast <;> omega
    · change _ ≤ (e.2:ℤ) ∧ (e.2:ℤ) ≤ _
      constructor <;> push_cast <;> omega
  rw [sum_eq_single_of_mem y hy]
  · exact if_pos ⟨rfl,rfl⟩
  · intro x _ hx
    refine if_neg fun h => hx (funext fun b => ?_)
    cases b
    · exact h.1.symm
    · exact h.2.symm

theorem es_piezaCero (k : ℕ) : pieza k (fun _ => 0) = 0 := by
  have h : dM (k+2) (fun _ : ℝ => (0:ℝ)) = 0 := by
    have := dMmul (k+2) 0 (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0)
    simpa using this
  have h1 : restoLog (fun _ => 0) = fun _ => 0 := by funext t; simp [restoLog]
  have h2 : cuatroT (fun _ => 0) = fun _ => 0 := by funext t; simp [cuatroT]
  unfold pieza
  rw [h2,h1,h]
  simp

/-- La pieza de una casilla, con etiquetas. -/
theorem es_piezaTabla (k n : ℕ) (x : Bool → ℤ) :
    pieza k (es_U n x) = tablaZ (fun n => es_celdas fun a => pieza k (escalarT n a)) n x := by
  rcases es_casilla n x with ⟨e,_,h⟩ | h
  · rw [h]
    change _ = pieza k (escalarT n (atomoCeldaV e))
    congr 1
    funext t
    unfold es_U es_Q escalarT
    rw [h]; rfl
  · rw [h,← es_piezaCero k]
    congr 1
    funext t
    unfold es_U es_Q
    rw [h,mul_zero]

theorem es_mansaPieza (hQ : ∀ r, es_Ch r es_Q) (k : ℕ) : Mansa fun n (x : Bool → ℤ) => pieza k (es_U n x) := by
  have h0 : ∀ᶠ n : ℕ in atTop, ∀ x, es_U n x 0 = 0 := Eventually.of_forall fun n x => by simp [es_U]
  have h1 := ((es_ChU (hQ (k+3))).resto h0).2 (k+2) (by omega)
  have h4 := (((es_ChU (hQ (k+3))).escala 4).resto (h0.mono fun n h x => by rw [h x,mul_zero])).2 (k+2)
    (by omega)
  refine (((h4.escala (1/2)).mas (h1.escala (3/((k:ℝ)+1)-2))).escala (1/((k+2).factorial:ℝ))).igual
    fun n _ x => ?_
  change (dM (k+2) (restoLog (fun t => 4*es_U n x t))/2 + _)/_ = _
  ring

theorem es_mansaCasillas (hS : LeySuma) (hQ : ∀ r, es_Ch r es_Q) (k : ℕ) :
    Mansa fun n (_ : Empty → ℤ) => (∑ a ∈ interiorT n, pieza k (escalarT n a))/(n:ℝ)^2 := by
  refine (((es_mansaPieza hQ k).total hS 1).por (mansa_h 2)).igual fun n _ _ => ?_
  unfold total
  simp only [es_piezaTabla]
  rw [es_totalTabla,sumaCeldasV,one_div,inv_pow,div_eq_mul_inv]
  rfl

/-! ## La diagonal -/

theorem es_mansaLineas (hS : LeySuma) {f : ℕ → (Option V → ℤ) → ℝ} (h : Mansa f) (F : Fam) :
    Mansa fun n x => ∑ v ∈ lineasFis n F, f n (pon v x) := by
  refine (((mansaLinea F (none : Option V)).por h).caja hS 2).igual fun n hn x => ?_
  have e : ∑ v ∈ lineasFis n F, f n (pon v x) =
      ∑ v ∈ lineasFis n F, (if pon v x none ∈ lineasFis n F then 1 else 0) * f n (pon v x) :=
    sum_congr rfl fun v hv => by rw [if_pos (show pon v x none ∈ lineasFis n F from hv),one_mul]
  rw [e]
  refine sum_subset (fun v hv => cajaLinea hn F hv) fun v _ hv => ?_
  rw [if_neg (show pon v x none ∉ lineasFis n F from hv),zero_mul]

/-- log D en la línea (F, v). -/
def es_L (n : ℕ) (F : Fam) (v : ℤ) (t : ℝ) : ℝ := Real.log (1-(-1)*
  es_linea n (es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a) F v)

theorem es_logLinea (n : ℕ) (i : Fin (raiz n).card) : logR n i = es_L n (clave i).1 (clave i).2 := by
  funext t
  unfold logR sumaR es_L
  rw [← es_margen (es_excesoNulo t),ReinasMascara.margen]
  have h (a : Ind n (raiz n)) : incrementoM n a t = respuestaEscala n t a - familiaRaiz n t a := by
    have h : respuestaEscala n t a = ramaM n a t + incrementoM n a t := congrFun (respuestaM a) t
    rw [h]
    unfold ramaM
    ring
  simp only [h]
  rfl

theorem es_mansaDiagonal (hS : LeySuma) (hQ : ∀ r, es_Ch r es_Q) (k : ℕ) :
    Mansa fun n (_ : Empty → ℤ) => dM k (diagEscala n) := by
  have hL (F : Fam) : Mansa fun n (x : Unit → ℤ) => dM k (es_L n F (x ())) := by
    have h := ((es_ChI (hQ (k+1))).linea hS
      (T := fun t n => es_celdas fun a => respuestaEscala n t a - familiaRaiz n t a) F).escala (-1)
    have h0 : ∀ᶠ n : ℕ in atTop, ∀ x : Unit → ℤ, (-1)*es_linea n
        (es_celdas fun a => respuestaEscala n 0 a - familiaRaiz n 0 a) F (x ()) = 0 :=
      Eventually.of_forall fun n x => by
        rw [es_linea,sum_eq_zero,mul_zero]
        intro e _
        simp [es_celdas,respuestaEscala]
    refine (((h.resto h0).menos h).2 k (Nat.lt_succ_self k)).igual fun n _ x => ?_
    congr 1
    funext t
    unfold es_L restoLog
    ring
  refine es_desde (Mansa.suma univ fun F _ => es_mansaLineas (V := Empty) hS
    ((hL F).renombra fun _ => none) F) ?_
  filter_upwards [eventually_ge_atTop 128] with n hn x
  rw [ordenDiag hn]
  simp only [es_logLinea]
  exact es_sumaIndices (by omega) fun l => dM k (es_L n l.1 l.2)

/-! ## El determinante -/

theorem es_mansaDet (hS : LeySuma) (hQ : ∀ r, es_Ch r es_Q) (hY : ∀ r, es_NC r es_Y) (k : ℕ) :
    Mansa fun n (_ : Empty → ℤ) => dM (k+1) fun t => Real.log (detEscala n t) := by
  have h := (((hY (k+1)).por hS (es_ChPrima hS (hQ (k+2)))).traza hS).2 k (Nat.lt_succ_self k)
  refine es_desde h ?_
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd _
  rw [dMs]
  refine dMc k ?_
  filter_upwards [es_logDet (M := matrizR n) (analiticaMatriz hn) (es_detCerca hn hd).self_of_nhds] with t ht
  refine Eq.trans ht ?_
  rw [es_traza (by omega : 0 < n),es_fisPor]
  rfl

/-! ## La ley -/

/-- La fila estacionaria es mansa si lo son las masas y la inversa de la raíz. -/
theorem reduccionEstacionarias : ReduccionEstacionarias := by
  intro hS hT hI j hj
  have hQ (r : ℕ) := (es_todos hS hT hI r).1
  have hY (r : ℕ) := (es_todos hS hT hI r).2
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have hd := es_mansaDiagonal hS hQ
  have h1 := ((hd (k+1+1)).por (mansa_h 1)).escala (1/(2*((k+1+1).factorial:ℝ)))
  have h2 := ((es_mansaDet hS hQ hY k).menos (hd (k+1))).escala (1/(2*((k+1).factorial:ℝ)))
  refine es_desde ((es_mansaCasillas hS hQ (k+1)).mas (h1.mas h2)) ?_
  filter_upwards [eventually_ge_atTop 128,detFisPos,regularEventual] with n hn hdet hr _
  have hda : AnalyticAt ℝ (detEscala n) 0 := regularDet (M := matrizR n) (analiticaMatriz hn)
  have hla : AnalyticAt ℝ (fun t => Real.log (detEscala n t)) 0 :=
    hda.log (by rw [fo_detCero]; exact hdet)
  have hB : AnalyticAt ℝ (campoB n) 0 := hr.2.2
  have hD : AnalyticAt ℝ (diagEscala n) 0 := by
    refine (hla.fun_sub ((analyticAt_const (v := (2:ℝ))).fun_mul hB)).congr
      (Eventually.of_forall fun t => ?_)
    simp only [campoB]
    ring
  have hc : bfis.coef (k+1) n = ((dM (k+1) (fun t => Real.log (detEscala n t)) - dM (k+1) (diagEscala n))/2)/
      ((k+1).factorial:ℝ) := by
    change dM (k+1) (fun t => (Real.log (detEscala n t)-diagEscala n t)/2)/((k+1).factorial:ℝ) = _
    rw [dMdiv (k+1) 2 (hla.fun_sub hD),dMsub (k+1) hla hD]
  rw [ordenFila hn hr.1,matrizT,hc]
  have hp : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end
end ReinasMalla

#print axioms ReinasMalla.reduccionEstacionarias
