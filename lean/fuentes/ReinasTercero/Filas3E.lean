import ReinasTercero.Filas3D

/-! # El determinante de la fila, como trazas de palabras

La biblioteca escribe el campo de las trazas como la mitad de log det M menos la suma de los logaritmos de la
diagonal D, y cada uno por separado es O(n). Aquí se juntan antes de derivar: M = D B, con
B = 1 + D⁻¹ (cruces/n + E), así que el campo es la mitad de log det B, y B en t = 0 es I + H. La diagonal D no
lleva el proyector E. Con X = (I + H)⁻¹, V = B⁻¹ B(0) y K = −X B', se tiene V' = V K V y
(log det B)' = −tr(V K). Los chorros de K son sumas de palabras; por inducción, los de V K también. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasTramo ReinasConjunto
open ReinasC2Cierre.Celdas (clave)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {r n : ℕ}

/-! ## 1. Inversa y determinante de una curva de matrices, con índices cualesquiera -/

theorem fi_indices {α : Type} [Fintype α] [DecidableEq α] {M : ℝ → Matrix α α ℝ}
    (h : ∀ a b, AnalyticAt ℝ (fun t => M t a b) 0) (hd : (M 0).det ≠ 0) :
    (∀ a b, AnalyticAt ℝ (fun t => (M t)⁻¹ a b) 0) ∧ (∀ᶠ t : ℝ in 𝓝 0, IsUnit (M t).det) ∧
      ∀ᶠ t : ℝ in 𝓝 0, deriv (fun s => Real.log (M s).det) t = ((M t)⁻¹ * fi_der M t).trace := by
  let e := Fintype.equivFin α
  let N (t : ℝ) := (M t).submatrix e.symm e.symm
  have hN (i j) : AnalyticAt ℝ (fun t => N t i j) 0 := h _ _
  have det (t : ℝ) : (N t).det = (M t).det := Matrix.det_submatrix_equiv_self e.symm (M t)
  have inv (t : ℝ) : (N t)⁻¹ = (M t)⁻¹.submatrix e.symm e.symm := Matrix.inv_submatrix_equiv _ _ _
  have hN0 : (N 0).det ≠ 0 := by rw [det]; exact hd
  refine ⟨fun a b => ?_,?_,?_⟩
  · have := es_inversaAnalitica hN hN0 (e a) (e b)
    simp only [inv,Matrix.submatrix_apply,Equiv.symm_apply_apply] at this
    exact this
  · filter_upwards [(regularDet hN).continuousAt.eventually_ne hN0] with t ht
    rw [← det]; exact isUnit_iff_ne_zero.mpr ht
  · filter_upwards [es_logDet hN hN0] with t ht
    simp only [det,inv] at ht
    rw [ht]
    have p : es_prima N t = (fi_der M t).submatrix e.symm e.symm := rfl
    rw [p,Matrix.submatrix_mul_equiv]
    exact e.symm.sum_comp fun a => ((M t)⁻¹ * fi_der M t) a a

/-! ## 2. La matriz con la diagonal sacada -/

/-- La diagonal invertida, cambiada de signo. -/
def fi_p (n : ℕ) (l : LinFis n) (t : ℝ) : ℝ := (-1) * (1/(1-(-1)*fi_D n l t))

/-- La matriz corregida, dividida por su diagonal sin el proyector. -/
def fi_B (n : ℕ) (t : ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  1 - Matrix.diagonal (fun l => fi_p n l t) * (fi_cruz n (fun e => fi_G n e t) + matE n)

theorem fi_ChP (hM : LeyMargen) (h : fi_Ch fi_tablas r fi_T) : fi_Ch fi_lineas r fi_p :=
  (((fi_ChD h hM).escala (-1)).inversa (Eventually.of_forall fun n l => by
    rw [fi_inicioD,mul_zero])).escala (-1)

theorem fi_factor {t : ℝ} (h : ∀ l, 1 + fi_D n l t ≠ 0) :
    fi_M n t = Matrix.diagonal (fun l => 1 + fi_D n l t) * fi_B n t := by
  have hp : (fun l => (1 + fi_D n l t) * fi_p n l t) = fun _ => -1 := by
    funext l
    have := h l
    unfold fi_p
    rw [neg_one_mul (fi_D n l t),sub_neg_eq_add]
    field_simp
  have hm : Matrix.diagonal (fun _ : LinFis n => (-1:ℝ)) = -1 := by
    rw [← Matrix.diagonal_one,Matrix.diagonal_neg]
  rw [fi_B,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.diagonal_mul_diagonal,hp,hm,Matrix.neg_mul,
    Matrix.one_mul,sub_neg_eq_add]
  rfl

theorem fi_BCero : fi_B n 0 = 1 + matH n fun i j => tablaRaiz n i j / n := by
  have hp : (fun l => fi_p n l 0) = fun _ => -1 := by
    funext l
    unfold fi_p
    rw [fi_inicioD]; norm_num
  have hm : Matrix.diagonal (fun _ : LinFis n => (-1:ℝ)) = -1 := by
    rw [← Matrix.diagonal_one,Matrix.diagonal_neg]
  have hG : (fun e : Fin n × Fin n => fi_G n e 0) = fun e => tablaRaiz n e.1 e.2 := funext fi_inicioG
  rw [fi_B,hp,hm,Matrix.neg_mul,Matrix.one_mul,sub_neg_eq_add,hG]
  rfl

theorem fi_anB (hM : LeyMargen) : fi_AM fi_B := by
  have h := fi_Ch.nada (K := fi_tablas) fi_anT
  filter_upwards [(fi_ChP hM h).1,(fi_ChG h).1] with n hp hG a b
  have e : (fun t => fi_B n t a b) = fun t => (1 : Matrix (LinFis n) (LinFis n) ℝ) a b -
      fi_p n a t * (fi_cruz n (fun e => fi_G n e t) a b + matE n a b) := by
    funext t
    rw [fi_B,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.add_apply]
  rw [e]
  exact analyticAt_const.fun_sub ((hp a).fun_mul ((fi_cruzAnalitica hG a b).fun_add analyticAt_const))

theorem fi_detB : ∀ᶠ n : ℕ in atTop, (fi_B n 0).det ≠ 0 := by
  filter_upwards [fi_dosLados] with n h
  rw [fi_BCero]
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_left_inverse h.1)

/-- Cerca de t = 0 la suma de los logaritmos de la diagonal, en las líneas físicas. -/
theorem fi_diagonal (hn : 128 ≤ n) :
    diagEscala n =ᶠ[𝓝 0] fun t => ∑ l, Real.log (1 + fi_D n l t) := by
  have h0 : 0 < n := by omega
  filter_upwards [puntoCerca hn] with t hp
  rw [← (equivRaiz h0).sum_comp fun l => Real.log (1 + fi_D n l t)]
  unfold diagEscala
  refine sum_congr rfl fun i _ => ?_
  rw [es_cruceDiagonal hp]
  congr 2
  exact fi_lineaMar h0 (c := fun i j => fi_I n (i,j) t) (fun e => by rw [mul_sub,fi_respuesta]; rfl) (clave i)

/-- El campo de las trazas es la mitad de log det B. -/
theorem fi_campo (hM : LeyMargen) : ∀ᶠ n : ℕ in atTop,
    campoB n =ᶠ[𝓝 0] fun t => 1/2 * Real.log (fi_B n t).det := by
  filter_upwards [eventually_ge_atTop 128,(fi_ChD (fi_Ch.nada fi_anT) hM).1,fi_anB hM,fi_detB]
    with n hn hD hB hd
  have h0 : 0 < n := by omega
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ l, 1 + fi_D n l t ≠ 0 := eventually_all.mpr fun l =>
    (continuousAt_const.add (hD l).continuousAt).eventually_ne (by rw [fi_inicioD]; norm_num)
  filter_upwards [puntoCerca hn,fi_diagonal hn,hc,(fi_indices hB hd).2.1] with t hp e hc hB
  have h1 : detEscala n t = (∏ l, (1 + fi_D n l t)) * (fi_B n t).det := by
    change (matrizR n t).det = _
    rw [fi_matriz h0 hp,Matrix.det_submatrix_equiv_self,fi_factor hc,Matrix.det_mul,Matrix.det_diagonal]
  rw [campoB,e,h1,Real.log_mul (prod_ne_zero_iff.mpr fun l _ => hc l) (isUnit_iff_ne_zero.mp hB),
    Real.log_prod _ _ fun l _ => hc l]
  ring

/-! ## 3. V y K -/

/-- X (1 − B), como dos eslabones con parámetro. -/
def fi_A (n : ℕ) (t : ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  fi_eslabonT fi_p (fun n t => fi_cruz n fun e => fi_G n e t) n t + fi_eslabonT fi_p (fun n _ => matE n) n t

/-- B⁻¹ B(0). -/
def fi_V (n : ℕ) (t : ℝ) : Matrix (LinFis n) (LinFis n) ℝ := (fi_B n t)⁻¹ * fi_B n 0

theorem fi_AVale (n : ℕ) (t : ℝ) : fi_A n t = inversaT tablaRaiz n * (1 - fi_B n t) := by
  unfold fi_A fi_eslabonT fi_B
  rw [sub_sub_cancel,Matrix.mul_add,Matrix.mul_add]

theorem fi_MoK (hM : LeyMargen) (h : ∀ r, fi_Ch fi_tablas r fi_T) (r : ℕ) : fi_Mo r fun n => fi_der (fi_A n) :=
  fi_Mo.deriv (A := fi_A) ((fi_MoTabla (fi_ChP hM (h (r+1))) (fi_ChG (h (r+1)))).mas
    (fi_MoEje (fi_ChP hM (h (r+1)))))

theorem fi_anV (hM : LeyMargen) : fi_AM fi_V := by
  filter_upwards [fi_anB hM,fi_detB] with n h hd a b
  simp only [fi_V,Matrix.mul_apply]
  exact Finset.analyticAt_sum (f := fun c t => (fi_B n t)⁻¹ a c * fi_B n 0 c b) _ fun c _ =>
    ((fi_indices h hd).1 a c).fun_mul analyticAt_const

/-- B⁻¹ B' = −V K y V' = V K V. -/
theorem fi_derivaV (hM : LeyMargen) : ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝 0,
    (fi_B n t)⁻¹ * fi_der (fi_B n) t = -(fi_V n t * fi_der (fi_A n) t) ∧
      fi_der (fi_V n) t = fi_V n t * fi_der (fi_A n) t * fi_V n t := by
  filter_upwards [fi_dosLados,fi_anB hM,fi_detB,(fi_anB hM).cerca,(fi_anV hM).cerca] with n hX hB hd cB cV
  filter_upwards [cB,cV,eventually_eventually_nhds.mpr (fi_indices hB hd).2.1] with t dB dV hu
  have u := hu.self_of_nhds
  -- K = −X B'
  have k : fi_der (fi_A n) t = -(inversaT tablaRaiz n * fi_der (fi_B n) t) := by
    ext a b
    have e : (fun s => fi_A n s a b) = fun s => ∑ c, inversaT tablaRaiz n a c *
        ((1 : Matrix (LinFis n) (LinFis n) ℝ) c b - fi_B n s c b) := by
      funext s
      rw [fi_AVale,Matrix.mul_apply]; rfl
    have h : HasDerivAt (fun s => ∑ c, inversaT tablaRaiz n a c *
        ((1 : Matrix (LinFis n) (LinFis n) ℝ) c b - fi_B n s c b))
        (∑ c, inversaT tablaRaiz n a c * -fi_der (fi_B n) t c b) t :=
      HasDerivAt.sum (A := fun c s => inversaT tablaRaiz n a c *
        ((1 : Matrix (LinFis n) (LinFis n) ℝ) c b - fi_B n s c b)) fun c _ =>
          ((dB c b).hasDerivAt.const_sub _).const_mul _
    change deriv (fun s => fi_A n s a b) t = _
    rw [e,h.deriv,Matrix.neg_apply,Matrix.mul_apply,← sum_neg_distrib]
    exact sum_congr rfl fun c _ => mul_neg _ _
  have k0 : fi_B n 0 * fi_der (fi_A n) t = -fi_der (fi_B n) t := by
    rw [k,Matrix.mul_neg,← Matrix.mul_assoc,fi_BCero,hX.2,Matrix.one_mul]
  have k1 : (fi_B n t)⁻¹ * fi_der (fi_B n) t = -(fi_V n t * fi_der (fi_A n) t) := by
    rw [fi_V,Matrix.mul_assoc,k0,Matrix.mul_neg,neg_neg]
  refine ⟨k1,?_⟩
  have h1 : fi_der (fun s => fi_B n s * fi_V n s) t = 0 := by
    ext a b
    have e : (fun s => (fi_B n s * fi_V n s) a b) =ᶠ[𝓝 t] fun _ => fi_B n 0 a b := by
      filter_upwards [hu] with s hs
      rw [fi_V,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hs,Matrix.one_mul]
    change deriv (fun s => (fi_B n s * fi_V n s) a b) t = 0
    rw [e.deriv_eq,deriv_const]
  rw [fi_derPor dB dV] at h1
  have h2 := congrArg ((fi_B n t)⁻¹ * ·) h1
  simp only [Matrix.mul_add,Matrix.mul_zero,← Matrix.mul_assoc] at h2
  rw [Matrix.nonsing_inv_mul _ u,Matrix.one_mul,k1,Matrix.neg_mul] at h2
  exact (neg_add_eq_zero.mp h2).symm

/-- Multiplicar por V conserva los chorros. -/
theorem fi_MoV (hM : LeyMargen) (h : ∀ r, fi_Ch fi_tablas r fi_T) (r : ℕ)
    {C : ∀ n, ℝ → Matrix (LinFis n) (LinFis n) ℝ} (hC : fi_Mo r C) : fi_Mo r fun n t => fi_V n t * C n t := by
  induction r generalizing C with
  | zero => exact fi_Mo.nada ((fi_anV hM).por hC.1)
  | succ r ih =>
    have hC' := hC.baja (Nat.le_succ r)
    refine fi_Mo.sube ((fi_anV hM).por hC.1) (hC.cero.desde ?_) ?_
      (((ih (fi_MoK hM h r)).por (ih hC')).mas (ih hC.deriv))
    · filter_upwards [fi_detB] with n hd
      rw [fi_V,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
    · filter_upwards [fi_derivaV hM,(fi_anV hM).cerca,hC.1.cerca] with n d a b
      filter_upwards [d,a,b] with t d a b
      rw [fi_derPor a b,d.2]
      simp only [Matrix.mul_assoc]

/-- Los coeficientes del campo de las trazas sólo ven la paridad. -/
theorem fi_paresTraza (hM : LeyMargen) (hL : LeyLazos) (h : ∀ r, fi_Ch fi_tablas r fi_T) (k : ℕ) :
    Pares 3 fun n => bfis.coef (k+1) n := by
  have hP := fi_MoV hM h (k+1) (fi_MoK hM h (k+1))
  have a := (((hP.2 k (Nat.lt_succ_self k)).traza hL).escala (-(1/2))).escala (1/((k+1).factorial:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((fi_campo hM).and ((fi_derivaV hM).and ((fi_anB hM).and
    (fi_detB.and hP.1))))
  refine a.desde (N := N) fun n hn => ?_
  obtain ⟨c,d,hB,hd,hA⟩ := hN n hn
  have key : dM (k+1) (campoB n) = -(1/2) * (Matrix.of fun a b => dM k fun t =>
      (fi_V n t * fi_der (fi_A n) t) a b).trace := by
    have e : deriv (campoB n) =ᶠ[𝓝 0] fun t => -(1/2) * ∑ a, (fi_V n t * fi_der (fi_A n) t) a a := by
      have hl : ∀ᶠ t : ℝ in 𝓝 0, deriv (campoB n) t = deriv (fun t => 1/2 * Real.log (fi_B n t).det) t := by
        filter_upwards [eventually_eventually_nhds.mpr c] with t c using Filter.EventuallyEq.deriv_eq c
      filter_upwards [hl,d,(fi_indices hB hd).2.2] with t hl d j
      rw [hl,deriv_const_mul_field,j,d.1,Matrix.trace_neg]
      change _ = -(1/2) * (fi_V n t * fi_der (fi_A n) t).trace
      ring
    have as (a : LinFis n) : AnalyticAt ℝ (fun t => (fi_V n t * fi_der (fi_A n) t) a a) 0 := hA a a
    rw [dMs,dMc k e,dMmul k _ (Finset.analyticAt_sum (f := fun a t => (fi_V n t * fi_der (fi_A n) t) a a) _
      fun a _ => as a),dMsum _ (fun a t => (fi_V n t * fi_der (fi_A n) t) a a) k as]
    rfl
  change dM (k+1) (campoB n) / ((k+1).factorial:ℝ) = _
  rw [key]
  ring

end
end ReinasTercero
