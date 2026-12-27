import ReinasFormulas.FilasMD

/-! # Toda fila estacionaria tiene límite con error o(1/n), desde las cinco leyes

`ordenFila` escribe la fila k como la media en las casillas de una tabla, la suma en las líneas de un chorro del
logaritmo de la diagonal y un coeficiente del campo de las trazas. La suma en las líneas se deriva una vez y
pasa a las casillas: así no quedan sumas en las líneas oblicuas, que no van centradas. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasTramo ReinasConjunto ReinasExistencia
open ReinasEnergia (estacionarios)
open ReinasComponentes (atomoCeldaV sumaCeldasV)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ}

/-! ## 1. Las casillas -/

/-- La pieza local de una casilla es una tabla muestreada. -/
theorem fp_pieza (h : ∀ r, fi_Ch fp_tablas r fi_T) (k : ℕ) :
    fp_tablas.es fun n e => pieza k fun t => t*fi_T n e t := by
  have h0 : ∀ᶠ n : ℕ in atTop, ∀ e : Fin n × Fin n, (0:ℝ)*fi_T n e 0 = 0 :=
    Eventually.of_forall fun n e => zero_mul _
  have h1 := ((fp_ChU (h (k+3))).resto h0).2 (k+2) (by omega)
  have h4 := (((fp_ChU (h (k+3))).escala 4).resto fi_ceroU).2 (k+2) (by omega)
  refine fp_tablas.desde (fp_tablas.por (fp_tablas.cte (1/((k+2).factorial:ℝ)))
    (fp_tablas.mas (fp_tablas.por (fp_tablas.cte (1/2)) h4)
      (fp_tablas.por (fp_tablas.cte (3/((k:ℝ)+1)-2)) h1))) (Eventually.of_forall fun n e => ?_)
  change (dM (k+2) (restoLog (fun t => 4*(t*fi_T n e t)))/2 + _)/_ = _
  ring

theorem fp_planaCasillas (hC : LeyCasillasMuestra) (h : ∀ r, fi_Ch fp_tablas r fi_T) (k : ℕ) :
    ∃ t, Plano (fun n => (∑ a ∈ interiorT n, pieza k (escalarT n a))/(n:ℝ)^2) t := by
  obtain ⟨t,ht⟩ := hC (fun n i j => pieza k fun t => t*fi_T n (i,j) t) (fp_pieza h k)
  refine ⟨t,fc_plano_congr (fun n _ => ?_) ht⟩
  have e (e : Fin n × Fin n) : escalarT n (atomoCeldaV e) = fun t => t*fi_T n e t := by
    funext t
    unfold escalarT fi_T
    ring
  rw [sumaCeldasV,Fintype.sum_prod_type]
  simp only [e]

/-! ## 2. La diagonal, pasada a las casillas -/

/-- El recíproco de 1 + D, con D el margen del exceso. -/
def fp_g (n : ℕ) (l : LinFis n) (t : ℝ) : ℝ := 1/(1-(-1)*fi_D n l t)

/-- La derivada de la suma de los logaritmos de la diagonal, repartida en las casillas. -/
def fp_W (n : ℕ) (e : Fin n × Fin n) (t : ℝ) : ℝ := deriv (fi_I n e) t * ∑ F, fp_g n (ma_Lin n F e) t

theorem fp_ChW2 (hM : LeyMargenMuestra) {r : ℕ} (h : fi_Ch fp_tablas (r+1) fi_T) : fi_Ch fp_tablas r fp_W := by
  have h' := h.baja (Nat.le_succ r)
  have g : fi_Ch fp_lineas r fp_g := ((fp_ChD h' hM).escala (-1)).inversa (Eventually.of_forall fun n l => by
    rw [fi_inicioD,mul_zero])
  exact (fp_ChI h).deriv.por (fi_Ch.suma univ fun F _ => g.fp_lee F)

theorem fp_diagonal (hn : 128 ≤ n) (hI : ∀ e, AnalyticAt ℝ (fi_I n e) 0) (hD : ∀ l, AnalyticAt ℝ (fi_D n l) 0) :
    deriv (diagEscala n) =ᶠ[𝓝 0] fun t => (1/(n:ℝ)) * ∑ e, fp_W n e t := by
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ l, 1 + fi_D n l t ≠ 0 := eventually_all.mpr fun l =>
    (continuousAt_const.add (hD l).continuousAt).eventually_ne (by rw [fi_inicioD]; norm_num)
  filter_upwards [eventually_eventually_nhds.mpr (fi_diagonal hn),hc,
    eventually_all.mpr fun e => (hI e).eventually_analyticAt] with t d c anI
  have dD (l : LinFis n) : HasDerivAt (fi_D n l)
      ((1/(n:ℝ)) * ∑ e : Fin n × Fin n, deriv (fi_I n e) t * delta l.val (lineaC n l.val.1 e)) t := by
    change HasDerivAt (fun s => (1/(n:ℝ)) * ∑ e : Fin n × Fin n, fi_I n (e.1,e.2) s *
      delta l.val (lineaC n l.val.1 e)) _ t
    exact (HasDerivAt.sum (A := fun e s => fi_I n (e.1,e.2) s * delta l.val (lineaC n l.val.1 e)) fun e _ =>
      (anI e).differentiableAt.hasDerivAt.mul_const _).const_mul _
  have dL (l : LinFis n) : HasDerivAt (fun s => Real.log (1 + fi_D n l s))
      (((1/(n:ℝ)) * ∑ e : Fin n × Fin n, deriv (fi_I n e) t * delta l.val (lineaC n l.val.1 e)) *
        fp_g n l t) t := by
    have := ((dD l).const_add 1).log (c l)
    convert this using 1
    unfold fp_g
    rw [show 1 - -1*fi_D n l t = 1 + fi_D n l t by ring,mul_one_div]
  rw [Filter.EventuallyEq.deriv_eq d,
    (HasDerivAt.sum (A := fun l s => Real.log (1 + fi_D n l s)) fun l _ => dL l).deriv]
  simp only [mul_assoc,← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold fp_W
  rw [← ma_porCasilla e fun l => fp_g n l t,mul_sum]
  exact sum_congr rfl fun l _ => by ring

theorem fp_planaDiagonal (hM : LeyMargenMuestra) (hC : LeyCasillasMuestra) (h : ∀ r, fi_Ch fp_tablas r fi_T)
    (k : ℕ) :
    ∃ t, Plano (fun n => dM (k+1) (diagEscala n)/(2*(n:ℝ)*((k+1).factorial:ℝ))) t := by
  have W := fp_ChW2 hM (h (k+2))
  obtain ⟨t,ht⟩ := hC (fun n i j => dM k (fp_W n (i,j))) (W.2 k (Nat.lt_succ_self k))
  refine ⟨_,cambiaPlano ?_ (fc_plano_mul (fc_plano_const (1/(2*((k+1).factorial:ℝ)))) ht)⟩
  filter_upwards [eventually_ge_atTop 128,(fp_ChI (h 1)).1,(fp_ChD (h 1) hM).1,W.1] with n hn hI hD hW
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [dMs,dMc k (fp_diagonal hn hI hD),
    dMmul k _ (Finset.analyticAt_sum (f := fun e t => fp_W n e t) _ fun e _ => hW e),
    dMsum _ (fun e t => fp_W n e t) k hW,Fintype.sum_prod_type]
  generalize (∑ i, ∑ j, dM k (fun t => fp_W n (i,j) t)) = S
  have hf : ((k+1).factorial:ℝ) ≠ 0 := by positivity
  rw [div_mul_div_comm,one_mul,div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

/-! ## 3. La reducción -/

theorem reduccionFilasPlanas : ReduccionFilasPlanas := by
  intro hR hM hI hC hL j hj
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  have h := fp_todos hM hI hR
  obtain ⟨a,ha⟩ := fp_planaCasillas hC h (k+1)
  obtain ⟨b,hb⟩ := fp_planaDiagonal hM hC h (k+1)
  obtain ⟨c,hc⟩ := fp_planaTraza hM hL h k
  refine ⟨a+(b+c),cambiaPlano ?_ (fc_plano_add ha (fc_plano_add hb hc))⟩
  filter_upwards [eventually_ge_atTop 128,regularEventual] with n hn hr
  rw [ordenFila hn hr.1,matrizT]

end
end ReinasTercero
#print axioms ReinasTercero.reduccionFilasPlanas
