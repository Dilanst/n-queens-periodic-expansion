import ReinasFormulas.Comun
import ReinasTercero.Filas3
import ReinasTercero.Cierre3

/-! # Chorros muestreados: lectura, margen, cruce y ecuación lineal

La misma inducción de `ReinasTercero/Filas3B`, con las tablas y los vectores de líneas muestreados en lugar de
los regulares. Lo que no depende de la clase se toma de allí. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
open ReinasTasas (dM dMc dM0 dMs dMadd dMsub dMmul dMsum)
noncomputable section
open scoped Classical

variable {r n : ℕ}

/-! ## 1. Las dos clases -/

/-- Las tablas de casillas muestreadas. -/
def fp_tablas : fi_Clase fun n => Fin n × Fin n where
  es u := MuestraTabla fun n i j => u n (i,j)
  desde h e := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact h.desde (M := N) fun n hn _ i j => hN n hn (i,j)
  mas h g := h.mas g
  por h g := h.por g
  cte c := cm_tablaCte c

/-- Los vectores de líneas muestreados. -/
def fp_lineas : fi_Clase LinFis where
  es u := MuestraLinea u
  desde h e := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact h.desde (M := N) fun n hn _ l => hN n hn l
  mas h g := h.mas g
  por h g := h.por g
  cte c := cm_lineaCte fun _ => c

/-! ## 2. Leer, sumar en una línea y cruzar -/

/-- Leer un vector de líneas en la línea de la familia F de cada casilla. -/
theorem fi_Ch.fp_lee {u : ∀ n, LinFis n → ℝ → ℝ} (h : fi_Ch fp_lineas r u) (F : Fam) :
    fi_Ch fp_tablas r fun n (e : Fin n × Fin n) => u n (ma_Lin n F e) :=
  ⟨h.1.mono fun _ a _ => a _,fun k hk =>
    MuestraLinea.lee (u := fun n l => dM k (u n l)) (h.2 k hk) F⟩

/-- El margen normalizado de una tabla con chorros muestreados. -/
theorem fi_Ch.fp_margen (hM : LeyMargenMuestra) {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} (h : fi_Ch fp_tablas r Z) :
    fi_Ch fp_lineas r fun n l t => ma_Mar n (fun i j => Z n (i,j) t) l.val := by
  have an {n : ℕ} (a : ∀ e, AnalyticAt ℝ (Z n e) 0) (l : LinFis n) (e : Fin n × Fin n) :
      AnalyticAt ℝ (fun t => delta l.val (lineaC n l.val.1 e) * Z n e t) 0 := analyticAt_const.fun_mul (a e)
  have e (n : ℕ) (l : LinFis n) : (fun t => ma_Mar n (fun i j => Z n (i,j) t) l.val) =
      fun t => (1/(n:ℝ)) * ∑ e : Fin n × Fin n, delta l.val (lineaC n l.val.1 e) * Z n e t := by
    funext t
    unfold ma_Mar
    congr 1
    exact sum_congr rfl fun e _ => mul_comm _ _
  constructor
  · filter_upwards [h.1] with n a l
    rw [e]
    exact analyticAt_const.fun_mul (Finset.analyticAt_sum
      (f := fun e t => delta l.val (lineaC n l.val.1 e) * Z n e t) _ fun e _ => an a l e)
  · intro k hk
    refine fp_lineas.desde (hM (fun n i j => dM k (Z n (i,j))) (h.2 k hk)) ?_
    filter_upwards [h.1] with n a l
    rw [e,dMmul k _ (Finset.analyticAt_sum (f := fun e t => delta l.val (lineaC n l.val.1 e) * Z n e t) _
      fun e _ => an a l e),dMsum _ (fun e t => delta l.val (lineaC n l.val.1 e) * Z n e t) k (an a l)]
    unfold ma_Mar
    congr 1
    exact sum_congr rfl fun e _ => by rw [dMmul k _ (a e),mul_comm]

/-- Los cruces de una tabla con chorros muestreados aplicados a un vector con chorros muestreados. -/
theorem fi_Ch.fp_cruza (hM : LeyMargenMuestra) {Z : ∀ n, Fin n × Fin n → ℝ → ℝ} {u : ∀ n, LinFis n → ℝ → ℝ}
    (hZ : fi_Ch fp_tablas r Z) (hu : fi_Ch fp_lineas r u) :
    fi_Ch fp_lineas r fun n l t => (fi_cruz n fun e => Z n e t).mulVec (fun b => u n b t) l := by
  have h (G : Fam) : fi_Ch fp_lineas r fun n l t => (if l.val.1 = G then 1 else 0) *
      ma_Mar n (fun i j => Z n (i,j) t * ∑ F, if G = F then 0 else u n (ma_Lin n F (i,j)) t) l.val := by
    refine (fi_Ch.cte (cm_lineaCte fun F => if F = G then 1 else 0)).por (fi_Ch.fp_margen hM
      (Z := fun n e t => Z n e t * ∑ F, if G = F then 0 else u n (ma_Lin n F e) t) ?_)
    refine hZ.por (fi_Ch.suma univ fun F _ => ?_)
    by_cases hF : G = F
    · simp only [if_pos hF]; exact fi_Ch.cte (fp_tablas.cte 0)
    · simp only [if_neg hF]; exact hu.fp_lee F
  refine (fi_Ch.suma univ fun G _ => h G).igual fun n _ l t => ?_
  rw [fi_cruzAccion]
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,if_pos (mem_univ _)]

/-! ## 3. La ecuación lineal -/

/-- La solución de la ecuación lineal tiene tantos chorros muestreados como los datos. -/
theorem fp_resuelve (hM : LeyMargenMuestra) (hI : LeyRespuestaMuestra)
    {G : ∀ n, Fin n × Fin n → ℝ → ℝ} {D : ∀ n, LinFis n → ℝ → ℝ}
    (hG0 : ∀ᶠ n : ℕ in atTop, ∀ e, G n e 0 = tablaRaiz n e.1 e.2) (hD0 : ∀ᶠ n : ℕ in atTop, ∀ l, D n l 0 = 0)
    (r : ℕ) {u b : ∀ n, LinFis n → ℝ → ℝ} (hG : fi_Ch fp_tablas r G) (hD : fi_Ch fp_lineas r D)
    (hb : fi_Ch fp_lineas r b) (hu : fi_An u)
    (e : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0, ∀ l, (1 + D n l t) * u n l t +
      (matH n fun i j => G n (i,j) t / n).mulVec (fun l => u n l t) l = b n l t) : fi_Ch fp_lineas r u := by
  induction r generalizing u b with
  | zero => exact fi_Ch.nada hu
  | succ r ih =>
    have hG' := hG.baja (Nat.le_succ r)
    have hD' := hD.baja (Nat.le_succ r)
    have h := ih hG' hD' (hb.baja (Nat.le_succ r)) hu e
    refine fi_Ch.sube (g := fun n l => deriv (u n l)) hu ?_
      (Eventually.of_forall fun n l => Eventually.of_forall fun t => rfl) (ih hG' hD'
        ((hb.deriv.menos (hD.deriv.por h)).menos (hG.deriv.fp_cruza hM h)) hu.deriv ?_)
    · have h0 : MuestraLinea fun n l => b n l 0 := by
        have := hb.2 0 (Nat.succ_pos r)
        simpa only [dM0] using this
      refine fp_lineas.desde (hI _ h0) ?_
      filter_upwards [e,hG0,hD0,fi_dosLados] with n e g d x l
      have k : (1 + matH n fun i j => tablaRaiz n i j / n).mulVec (fun l => u n l 0) = fun l => b n l 0 := by
        funext l
        rw [← e.self_of_nhds l,d l,add_zero,one_mul,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
        simp only [g]
      rw [← k,Matrix.mulVec_mulVec,x.1,Matrix.one_mulVec]
    · filter_upwards [e,hG.1,hD.1,hu] with n e a1 a2 a3 using fi_derivaEcuacion a1 a2 a3 e

end
end ReinasTercero
