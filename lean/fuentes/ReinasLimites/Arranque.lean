import ReinasLimites.ArranqueMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {X : ∀ n, Tabla n} {V : ∀ n, ℂ → Indice n → ℂ}


/-- La variación vive simultáneamente en casillas y vacantes. Se deriva
en la misma rama holomorfa que se usa en todas las lecturas de la red. -/
theorem derivadaMasa : LeyMasaPrima := by
  intro X V hv n hn i
  obtain ⟨hx,_,h0,hc,ha⟩ := hv n hn
  let y := levanta (X n)
  have hn' : 0 < n := by omega
  have hr := (bolaCerrada bajoPos altoPos).2.1
  have hz : (0:ℂ) ∈ discoP := Metric.mem_ball_self hr
  have hd (j) : DifferentiableAt ℂ (fun t => V n t j) 0 :=
    ((ha j).1 0 hz).differentiableAt
  have hg (j) : HasDerivAt (fun t => V n t j) (tangenteAux y j : ℂ) 0 := by
    refine (derivadaPaso hn' y (V n) h0 hd j).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with t ht
    have hb : ‖t‖ ≤ radioT bajo alto := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp ht).le
    exact (congrFun ((campoFijoC hn' hx t _).mp (hc t hb).2.1) j).symm
  have hp := derivadaProyeccionC hn' y (v:=V n)
    (w:=fun j => (tangenteAux y j : ℂ)) hg i
  rw [masaPrima,Complex.ofReal_mul,Complex.ofReal_add,← potencialTangenteReal hn' X i,
      ← sub_eq_add_neg]
  exact (((hg i).sub hp).const_add 1).const_mul (Real.exp (y i) : ℂ)

/-- El signo de la derivada está fijado por la carga de Gram. En este
paso se conservan los cuatro márgenes lineales, incluidas las vacantes. -/
theorem margenPrima : LeyMargenPrima := by
  intro X n hn a ha
  have he (i : Indice n) : masaPrima X n i =
      inicial (quieta X) n i * respuestaDos X n i - fuenteDos X n i := by
    cases i <;> simp [masaPrima,tangenteAux,inicial,quieta,fuenteDos,factorCelda,levanta,p]
    ring
  have h := (gramAdjunta hn (quieta X) (fuenteDos X n)).2 a ha
  simp only [parFisico,he,mul_sub,sub_mul,sum_sub_distrib,← mul_assoc]
  exact sub_eq_zero.mpr h

theorem margenPrimaEjes (X : ∀ n, Tabla n) (hn : 0 < n) :
    (∀ i, ∑ j, masaPrima X n (.inl (i,j)) = 0) ∧
    (∀ j, ∑ i, masaPrima X n (.inl (i,j)) = 0) := by
  have h (x : Tabla n) := margenPrima X hn (levanta x) ⟨x,rfl⟩
  constructor
  · intro i
    have hr := h ⟨fun a => if a = i then 1 else 0,0,0,0⟩
    simp [parFisico,Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,z,
      mul_ite] at hr
    rw [sum_comm] at hr
    simpa using hr
  · intro j
    have hc := h ⟨0,fun a => if a = j then 1 else 0,0,0⟩
    simpa [parFisico,Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,z,
      mul_ite] using hc

/-- Puente de P2. La variación de la identidad estacionaria se obtiene
del perfil físico y su propia derivada, sin escoger una velocidad auxiliar. -/
theorem arranqueFisico : LeyArranqueFisico := by
  intro X V hv n hn
  obtain ⟨hf,hc⟩ := margenPrimaEjes X (by omega : 0 < n)
  let x := X n
  let u : Variacion n := ⟨p x,fun i j => masaPrima X n (.inl (i,j)),
    x.r,x.c,x.d,x.a,fun i j => Real.log_exp (z x i j),hf,hc⟩
  refine ⟨u,rfl,rfl,rfl,rfl,rfl,?_,fun i j => derivadaMasa hv hn (.inl (i,j))⟩
  simp only [u,x,segundoFisico,ReinasOperador.mediaCelda,ReinasOperador.mediaLinea,masaFisicaDos,masaCuadrada,← mul_sum]
  ring

end
end ReinasLimites
