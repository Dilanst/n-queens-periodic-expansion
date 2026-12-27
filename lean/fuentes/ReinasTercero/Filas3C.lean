import ReinasTercero.Filas3B

/-! # Los chorros de las masas de la raíz son tablas regulares

T = n q es la masa normalizada de una casilla. Con u = t T, la fuente es 3 T²/(1 − 4u), la respuesta
T (1 − u)/(1 − 4u) y el exceso su diferencia con T, sin potencias de n. La respuesta w de las líneas cumple
(1 + D) w + H(respuesta) w = margen(fuente), con D el margen del exceso, y T' = fuente − respuesta · lectura(w).
-/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasTramo ReinasConjunto
open ReinasComponentes (atomoCeldaV sumaCeldasV tablaCeldaV)
open ReinasC2Cierre.Celdas (clave familia esLinea cuatroFamilias)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {r n : ℕ}

/-! ## 1. Las piezas, normalizadas -/

/-- La masa de una casilla, por n. -/
def fi_T (n : ℕ) (e : Fin n × Fin n) (t : ℝ) : ℝ := (n:ℝ) * familiaRaiz n t (atomoCeldaV e)
/-- La fuente, por n. -/
def fi_S (n : ℕ) (e : Fin n × Fin n) (t : ℝ) : ℝ := 3*(fi_T n e t*fi_T n e t*(1/(1-4*(t*fi_T n e t))))
/-- La respuesta, por n. -/
def fi_G (n : ℕ) (e : Fin n × Fin n) (t : ℝ) : ℝ := fi_T n e t*(1-t*fi_T n e t)*(1/(1-4*(t*fi_T n e t)))
/-- El exceso de la respuesta sobre la masa, por n. -/
def fi_I (n : ℕ) (e : Fin n × Fin n) (t : ℝ) : ℝ := fi_G n e t - fi_T n e t
/-- El margen del exceso. -/
def fi_D (n : ℕ) (l : LinFis n) (t : ℝ) : ℝ := ma_Mar n (fun i j => fi_I n (i,j) t) l.val
/-- El margen de la fuente. -/
def fi_F (n : ℕ) (l : LinFis n) (t : ℝ) : ℝ := ma_Mar n (fun i j => fi_S n (i,j) t) l.val
/-- La matriz corregida, en las líneas físicas. -/
def fi_M (n : ℕ) (t : ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.diagonal (fun l => 1 + fi_D n l t) + matH n fun i j => fi_G n (i,j) t / n
/-- La respuesta de las líneas a la fuente. -/
def fi_w (n : ℕ) (l : LinFis n) (t : ℝ) : ℝ := (fi_M n t)⁻¹.mulVec (fun l => fi_F n l t) l

theorem fi_fuente (e : Fin n × Fin n) (t : ℝ) : (n:ℝ) * es_fuente n t (atomoCeldaV e) = fi_S n e t := by
  unfold fi_S fi_T es_fuente
  rw [if_pos (es_cardCelda e),show 4*((n:ℝ)*t)*familiaRaiz n t (atomoCeldaV e) =
    4*(t*((n:ℝ)*familiaRaiz n t (atomoCeldaV e))) by ring]
  ring

theorem fi_respuesta (e : Fin n × Fin n) (t : ℝ) :
    (n:ℝ) * respuestaEscala n t (atomoCeldaV e) = fi_G n e t := by
  unfold fi_G fi_T respuestaEscala
  rw [if_pos (es_cardCelda e),show 4*((n:ℝ)*t)*familiaRaiz n t (atomoCeldaV e) =
    4*(t*((n:ℝ)*familiaRaiz n t (atomoCeldaV e))) by ring]
  ring

/-- La suma de una función de casillas en una línea es el margen normalizado de n veces ella. -/
theorem fi_lineaMar (hn : 0 < n) {x : VectorR n} {c : Fin n → Fin n → ℝ}
    (hc : ∀ e : Fin n × Fin n, c e.1 e.2 = n * x (atomoCeldaV e)) (l : Fam × ℤ) :
    es_linea n (es_celdas x) l.1 l.2 = ma_Mar n c l := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold es_linea ma_Mar
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h : l = lineaC n l.1 e ↔ l.2 = idx l.1 e.1 e.2 :=
    ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext rfl h⟩
  rw [hc]
  unfold es_celdas ReinasCoste.delta
  by_cases a : l.2 = idx l.1 e.1 e.2
  · rw [if_pos a,if_pos (h.mpr a),mul_one,one_div,inv_mul_cancel_left₀ hp]
  · rw [if_neg a,if_neg fun b => a (h.mp b),mul_zero,mul_zero]

/-- La matriz de la biblioteca es ésta, cambiando índices. -/
theorem fi_matriz (hn : 0 < n) {t : ℝ} (hp : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t)) :
    matrizR n t = (fi_M n t).submatrix (equivRaiz hn) (equivRaiz hn) := by
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext a b
  rw [es_matriz hp,Matrix.submatrix_apply,fi_M,Matrix.add_apply]
  congr 1
  · rw [Matrix.diagonal_apply]
    by_cases h : equivRaiz hn a = equivRaiz hn b
    · have hc : clave a = clave b := congrArg Subtype.val h
      rw [if_pos h,ReinasCoste.delta,if_pos hc,one_mul]
      congr 1
      exact fi_lineaMar hn (c := fun i j => fi_I n (i,j) t) (fun e => by
        rw [mul_sub,fi_respuesta]; rfl) (clave a)
    · have hc : clave a ≠ clave b := fun e => h (Subtype.ext e)
      rw [if_neg h,ReinasCoste.delta,if_neg hc,zero_mul]
  · change _ = HFis n (fun i j => fi_G n (i,j) t / n) (clave a) (clave b)
    congr 1
    funext i j
    rw [← fi_respuesta,mul_div_cancel_left₀ _ hz]
    rfl

theorem fi_detUnidad (hn : 128 ≤ n) (hd : 0 < detFis n) : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (fi_M n t).det := by
  filter_upwards [puntoCerca hn,es_detCerca hn hd] with t hp h
  rw [← Matrix.det_submatrix_equiv_self (equivRaiz (by omega : 0 < n)) (fi_M n t),← fi_matriz _ hp]
  exact isUnit_iff_ne_zero.mpr h

/-! ## 2. Las dos ecuaciones -/

theorem fi_ecuacionW (hn : 128 ≤ n) (hd : 0 < detFis n) : ∀ᶠ t : ℝ in 𝓝 0, ∀ l,
    (1 + fi_D n l t) * fi_w n l t + (matH n fun i j => fi_G n (i,j) t / n).mulVec (fun l => fi_w n l t) l =
      fi_F n l t := by
  filter_upwards [fi_detUnidad hn hd] with t h l
  have k : (fi_M n t).mulVec (fun l => fi_w n l t) = fun l => fi_F n l t := by
    change (fi_M n t).mulVec ((fi_M n t)⁻¹.mulVec fun l => fi_F n l t) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]
  have k := congrFun k l
  rw [fi_M,Matrix.add_mulVec,Pi.add_apply,Matrix.mulVec_diagonal] at k
  exact k

theorem fi_ecuacionT (hn : 128 ≤ n) (hd : 0 < detFis n) : ∀ᶠ t : ℝ in 𝓝 0, ∀ e,
    deriv (fi_T n e) t = fi_S n e t - fi_G n e t * ∑ F, fi_w n (ma_Lin n F e) t := by
  have h0 : 0 < n := by omega
  filter_upwards [es_sistema hn hd,puntoCerca hn,es_analiticaCerca hn] with t ht hp ha e
  have h1 : deriv (fi_T n e) t = n * deriv (fun s => familiaRaiz n s (atomoCeldaV e)) t :=
    ((ha (atomoCeldaV e)).differentiableAt.hasDerivAt.const_mul (n:ℝ)).deriv
  have hW : (matrizR n t)⁻¹.mulVec (ReinasMascara.margen (inc n (raiz n)) univ (es_fuente n t)) =
      fun i => fi_w n (equivRaiz h0 i) t := by
    rw [fi_matriz h0 hp,Matrix.inv_submatrix_equiv,Matrix.submatrix_mulVec_equiv]
    funext i
    change (fi_M n t)⁻¹.mulVec _ (equivRaiz h0 i) = (fi_M n t)⁻¹.mulVec _ (equivRaiz h0 i)
    congr 1
    funext l
    have hl : clave ((equivRaiz h0).symm l) = l.val := congrArg Subtype.val ((equivRaiz h0).apply_symm_apply l)
    change ReinasMascara.margen (inc n (raiz n)) univ (es_fuente n t) ((equivRaiz h0).symm l) = _
    rw [es_margen (fun a ha => by unfold es_fuente; rw [if_neg ha]),hl]
    exact fi_lineaMar h0 (c := fun i j => fi_S n (i,j) t) (fun e => (fi_fuente e t).symm) l.val
  rw [h1,ht,mul_sub,fi_fuente,← mul_assoc,fi_respuesta,hW]
  congr 2
  unfold ReinasMascara.lectura
  rw [← cuatroFamilias e fun F => fi_w n (ma_Lin n F e) t]
  exact sum_congr rfl fun i hi => congrArg (fun l => fi_w n l t)
    (Subtype.ext (esLinea e hi) : equivRaiz h0 i = ma_Lin n (familia i) e)

/-! ## 3. La inducción -/

theorem fi_ceroU : ∀ᶠ n : ℕ in atTop, ∀ e : Fin n × Fin n, 4*((0:ℝ)*fi_T n e 0) = 0 :=
  Eventually.of_forall fun n e => by ring

section Chorros
variable (h : fi_Ch fi_tablas r fi_T)
include h

theorem fi_ChU : fi_Ch fi_tablas r fun n e t => t*fi_T n e t := fi_Ch.t.por h

theorem fi_ChCuatro : fi_Ch fi_tablas r fun n e t => 1/(1-4*(t*fi_T n e t)) :=
  ((fi_ChU h).escala 4).inversa fi_ceroU

theorem fi_ChS : fi_Ch fi_tablas r fi_S := ((h.por h).por (fi_ChCuatro h)).escala 3

theorem fi_ChG : fi_Ch fi_tablas r fi_G :=
  (h.por ((fi_Ch.cte (fi_tablas.cte 1)).menos (fi_ChU h))).por (fi_ChCuatro h)

theorem fi_ChI : fi_Ch fi_tablas r fi_I := (fi_ChG h).menos h

theorem fi_ChD (hM : LeyMargen) : fi_Ch fi_lineas r fi_D := (fi_ChI h).margen hM

theorem fi_ChF (hM : LeyMargen) : fi_Ch fi_lineas r fi_F := (fi_ChS h).margen hM

end Chorros

theorem fi_anT : fi_An fi_T := by
  filter_upwards [eventually_ge_atTop 128] with n hn e
  exact analyticAt_const.fun_mul (fisAnalitica hn (atomoCeldaV e))

theorem fi_inicioT (e : Fin n × Fin n) : fi_T n e 0 = tablaRaiz n e.1 e.2 := tablaCeldaV e

theorem fi_inicioG (e : Fin n × Fin n) : fi_G n e 0 = tablaRaiz n e.1 e.2 := by
  unfold fi_G; rw [fi_inicioT]; ring

theorem fi_inicioD (l : LinFis n) : fi_D n l 0 = 0 := by
  unfold fi_D ma_Mar
  rw [sum_eq_zero fun e _ => ?_,mul_zero]
  change (fi_G n e 0 - fi_T n e 0) * _ = 0
  rw [fi_inicioG,fi_inicioT,sub_self,zero_mul]

theorem fi_anW (hM : LeyMargen) : fi_An fi_w := by
  have hF : fi_An fi_F := (fi_ChF (fi_Ch.nada fi_anT) hM).1
  filter_upwards [eventually_ge_atTop 128,detFisPos,hF] with n hn hd aF l
  have h0 : 0 < n := by omega
  have hi := es_inversaAnalitica (M := matrizR n) (analiticaMatriz hn) (es_detCerca hn hd).self_of_nhds
  have a : AnalyticAt ℝ (fun t => ∑ b, (matrizR n t)⁻¹ ((equivRaiz h0).symm l) ((equivRaiz h0).symm b) *
      fi_F n b t) 0 := Finset.analyticAt_sum (f := fun b t => (matrizR n t)⁻¹ ((equivRaiz h0).symm l)
        ((equivRaiz h0).symm b) * fi_F n b t) _ fun b _ => (hi _ _).fun_mul (aF b)
  refine a.congr ?_
  filter_upwards [puntoCerca hn] with t hp
  change _ = ∑ b, (fi_M n t)⁻¹ l b * fi_F n b t
  refine sum_congr rfl fun b _ => ?_
  rw [fi_matriz h0 hp,Matrix.inv_submatrix_equiv,Matrix.submatrix_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- La respuesta de las líneas tiene tantos chorros regulares como las masas. -/
theorem fi_ChW (hM : LeyMargen) (hI : LeyInversaRegular) (hR : LeyMasasRegular)
    (h : fi_Ch fi_tablas r fi_T) : fi_Ch fi_lineas r fi_w := by
  refine fi_resuelve hM hI hR (Eventually.of_forall fun n e => fi_inicioG e)
    (Eventually.of_forall fun n l => fi_inicioD l) r (fi_ChG h) (fi_ChD h hM) (fi_ChF h hM) (fi_anW hM) ?_
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd using fi_ecuacionW hn hd

/-- Los chorros de las masas normalizadas son tablas regulares, de todo orden. -/
theorem fi_todos (hM : LeyMargen) (hI : LeyInversaRegular) (hR : LeyMasasRegular) (r : ℕ) :
    fi_Ch fi_tablas r fi_T := by
  induction r with
  | zero => exact fi_Ch.nada fi_anT
  | succ r ih =>
    refine fi_Ch.sube fi_anT ?_ ?_ ((fi_ChS ih).menos ((fi_ChG ih).por
      (fi_Ch.suma univ fun F _ => (fi_ChW hM hI hR ih).lee F)))
    · exact fi_tablas.desde (u := fun n e => tablaRaiz n e.1 e.2) hR
        (Eventually.of_forall fun n e => fi_inicioT e)
    · filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd e
      exact (fi_ecuacionT hn hd).mono fun t h => h e

end
end ReinasTercero
