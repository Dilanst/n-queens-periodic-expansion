import ReinasTercero.Filas3E

/-! # Las filas estacionarias sólo ven la paridad

`ordenFila` escribe la fila k como la suma normalizada en las casillas de una tabla regular, la suma normalizada
en las líneas de un vector regular y un coeficiente del campo de las trazas. Los tres sólo ven la paridad hasta
O(1/n³), para todo k ≥ 1. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasFila.Fisico ReinasTrayecto ReinasPuente ReinasTasas
open ReinasTramo ReinasConjunto
open ReinasEnergia (estacionarios)
open ReinasComponentes (atomoCeldaV sumaCeldasV)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ}

/-! ## 1. Las casillas -/

/-- La pieza local de una casilla es una tabla regular. -/
theorem fi_piezaRegular (h : ∀ r, fi_Ch fi_tablas r fi_T) (k : ℕ) :
    fi_tablas.es fun n e => pieza k fun t => t*fi_T n e t := by
  have h0 : ∀ᶠ n : ℕ in atTop, ∀ e : Fin n × Fin n, (0:ℝ)*fi_T n e 0 = 0 :=
    Eventually.of_forall fun n e => zero_mul _
  have h1 := ((fi_ChU (h (k+3))).resto h0).2 (k+2) (by omega)
  have h4 := (((fi_ChU (h (k+3))).escala 4).resto fi_ceroU).2 (k+2) (by omega)
  refine fi_tablas.desde (fi_tablas.por (fi_tablas.cte (1/((k+2).factorial:ℝ)))
    (fi_tablas.mas (fi_tablas.por (fi_tablas.cte (1/2)) h4)
      (fi_tablas.por (fi_tablas.cte (3/((k:ℝ)+1)-2)) h1))) (Eventually.of_forall fun n e => ?_)
  change (dM (k+2) (restoLog (fun t => 4*(t*fi_T n e t)))/2 + _)/_ = _
  ring

theorem fi_paresCasillas (hP : LeyParalelos) (h : ∀ r, fi_Ch fi_tablas r fi_T) (k : ℕ) :
    Pares 3 fun n => (∑ a ∈ interiorT n, pieza k (escalarT n a))/(n:ℝ)^2 := by
  refine (co_sumaTabla hP (T := fun n i j => pieza k fun t => t*fi_T n (i,j) t) (fi_piezaRegular h k)).desde
    (N := 0) fun n _ => ?_
  have e (e : Fin n × Fin n) : escalarT n (atomoCeldaV e) = fun t => t*fi_T n e t := by
    funext t
    unfold escalarT fi_T
    ring
  rw [sumaCeldasV,Fintype.sum_prod_type]
  simp only [e]
  ring

/-! ## 2. La diagonal -/

/-- Los chorros del logaritmo de la diagonal son vectores de líneas regulares. -/
theorem fi_ChLog (hM : LeyMargen) {r : ℕ} (h : fi_Ch fi_tablas r fi_T) :
    fi_Ch fi_lineas r fun n l t => Real.log (1 + fi_D n l t) := by
  have a := (fi_ChD h hM).escala (-1)
  refine ((a.resto (Eventually.of_forall fun n l => by rw [fi_inicioD,mul_zero])).menos a).igual
    fun n _ l t => ?_
  unfold restoLog
  rw [show 1 - -1*fi_D n l t = 1 + fi_D n l t by ring]
  ring

theorem fi_paresDiagonal (hP : LeyParalelos) (hM : LeyMargen) (h : ∀ r, fi_Ch fi_tablas r fi_T) (k : ℕ) :
    Pares 3 fun n => dM (k+1) (diagEscala n)/(2*(n:ℝ)*((k+1).factorial:ℝ)) := by
  have a := fi_ChLog hM (h (k+2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 128).and a.1)
  refine ((co_sumaTodas hP (a.2 (k+1) (Nat.lt_succ_self _))).escala (1/(2*((k+1).factorial:ℝ)))).desde
    (N := N) fun n hn => ?_
  obtain ⟨hn,a⟩ := hN n hn
  rw [dMc (k+1) (fi_diagonal hn),dMsum _ (fun l t => Real.log (1 + fi_D n l t)) (k+1) a]
  ring

/-! ## 3. La ley -/

/-- Todas las filas estacionarias, desde la primera, sólo ven la paridad hasta O(1/n³). -/
theorem fi_estacionarias (hP : LeyParalelos) (hM : LeyMargen) (hI : LeyInversaRegular) (hR : LeyMasasRegular)
    (hL : LeyLazos) (k : ℕ) : Pares 3 (estacionarios Efis Lfis bfis (k+1)) := by
  have h := fi_todos hM hI hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 128).and regularEventual)
  refine (((fi_paresCasillas hP h (k+1)).mas ((fi_paresDiagonal hP hM h (k+1)).mas
    (fi_paresTraza hM hL h k)))).desde (N := N) fun n hn => ?_
  obtain ⟨hn,hr⟩ := hN n hn
  rw [ordenFila hn hr.1,matrizT]

/-- Las tres primeras filas estacionarias sólo ven la paridad en los órdenes que entran en c₃. -/
theorem reduccionEstacionariasPares : ReduccionEstacionariasPares := by
  intro hP hM hI hR hL j hj _
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  exact (fi_estacionarias hP hM hI hR hL k).baja (by omega)

end
end ReinasTercero
#print axioms ReinasTercero.fi_estacionarias
#print axioms ReinasTercero.reduccionEstacionariasPares
