import ReinasPuente.Invariante
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Desplazar un coeficiente constante de cada fila preserva exactamente
los periodos de su corte. El umbral n>0 permite cambiar en n=0. -/
theorem trasladaCorte {u v : ℕ → ℝ} {w : ℝ}
    (hv : ∀ n, 0 < n → v n = u n + w) {a : ℕ → ℕ → ℝ} {p : ℕ}
    (h : Corte u a p) :
    Corte v (fun i n => a i n + if i = 0 then w else 0) p := by
  constructor
  · intro i hi
    obtain ⟨d,hd,he⟩ := h.1 i hi
    refine ⟨d,hd,fun n => ?_⟩
    dsimp only
    rw [he n]
  · obtain ⟨C,N,hC,hN⟩ := h.2
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    have eq : sumaMalla (fun i n => a i n + if i = 0 then w else 0) p n =
        sumaMalla a p n + w := by
      unfold sumaMalla
      simp only [add_div,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    change |v n - _| ≤ _
    rw [hv n hp,eq,add_sub_add_right_eq_sub]
    exact hN n hn hp

theorem mallasN (h : Mallas (juntaFis Λlazos)) : Mallas filaN := by
  intro j hj p
  obtain ⟨a,ha⟩ := h j hj p
  exact ⟨_,trasladaCorte (fun n hp => (normalizacion j n hj hp).2) ha⟩

theorem raizN (a ρ : ℕ → ℝ) (m : ℕ → ℕ) (ho : LeyOrigenFilaFisica)
    (hE : SumaAcotada Efis) (hL : SumaAcotada Lfis) (hb : SumaAcotada bfis) :
    OrdenRaiz (motorReal a ρ m) predictorFis filaN := by
  have hr : NormalizacionRaiz (motorReal a ρ m) Pfis detFis fisN fondoN := by
    intro J _
    exact ⟨1,fun n _ hn => ⟨inicioN (m J) J n hn,
      fun i _ => (normalizacion (i+1) n (Nat.succ_pos _) hn).1⟩⟩
  have h : DatosArranque detFis M₂fis fisN fondoN Efis Lfis :=
    arranqueFila (T:=Tfis Λlazos) (T₀:=torresLazos) costeN ho
  exact raizOperador (motorReal a ρ m) Pfis detFis principalExacto coefStirling
    predictorFis (estacionarios Efis Lfis bfis) fisN fondoN hr stirlingPi
    (fun k _ => origen (P:=Pfis) (arranque h) hE hL hb k)

theorem todosK : LeyTodosK := by
  intro ho hE hL hb ht hm
  obtain ⟨a,ρ,m,h⟩ := ht
  have hM := mallasN hm
  obtain ⟨_,hq,tr⟩ := OrdenTransferencia _ _ _ (raizN a ρ m ho hE hL hb) h hM
  exact ⟨hq,tr,trianguloZ _ _ tr hM⟩

end
end ReinasPuente
