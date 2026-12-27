import ReinasMomentos.DerivadaMeta

namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}

theorem derivadaProyeccionC (hn : 0 < n) (y : Indice n → ℝ)
    {v : ℂ → Indice n → ℂ} {w : Indice n → ℂ}
    (h : ∀ j, HasDerivAt (fun t => v t j) (w j) 0) (i : Indice n) :
    HasDerivAt (fun t => proyC y (v t) i) (proyC y w i) 0 := by
  obtain ⟨A,hA⟩ := matrizC hn y
  simp only [hA]
  exact HasDerivAt.sum (A:=fun j t => A i j * v t j)
    (A':=fun j => A i j * w j) fun j _ => (h j).const_mul (A i j)

theorem derivadaColaC {g : ℂ → ℂ} {u : ℂ} (h : HasDerivAt g u 0) (hz : g 0 = 0) :
    HasDerivAt (fun t => colaC (g t)) 0 0 := by
  have hh := (h.cexp.sub_const 1).sub h
  simpa only [colaC,hz,Complex.exp_zero,one_mul,sub_self] using hh

theorem derivadaCuboC {x : ℂ → ℂ} {u : ℂ} (h : HasDerivAt x u 0) (hz : x 0 = 1)
    (a b : ℂ) : HasDerivAt (fun t : ℂ => cuboC (t * a * b) (x t)) (3*a*b) 0 := by
  have hp := ((hasDerivAt_id' (0:ℂ)).mul_const a).mul_const b
  have hh := h.mul ((((hp.mul h).const_sub 1).pow 3).const_sub 1)
  unfold cuboC
  convert hh using 1
  rw [hz]
  norm_num
  ring

theorem derivadaPaso : LeyDerivadaPaso := by
  intro n hn y v h0 hv i
  let w (j : Indice n) := deriv (fun t => v t j) 0
  have h := derivadaProyeccionC hn y (v:=v) (w:=w) (fun j => (hv j).hasDerivAt) i
  have hz : proyC y (v 0) i = 0 := by rw [h0,proyNula _ hn]
  have hg := derivadaColaC h.neg (by simp only [hz,neg_zero])
  have hc := derivadaCuboC (((hv i).hasDerivAt.sub h).const_add 1)
    (by simp only [hz,h0,Pi.zero_apply,proyNula _ hn,sub_zero,add_zero])
    (factorCelda i) (Real.exp (y i))
  simpa only [zero_add,tangenteAux,Complex.ofReal_mul,Complex.ofReal_ofNat,pasoC] using hg.add hc

theorem potencialTangenteReal (hn : 0 < n) (X : ∀ n, Tabla n) (i : Indice n) :
    let y := levanta (X n);
    -proyC y (fun j => (tangenteAux y j : ℂ)) i = (respuestaDos X n i : ℂ) := by
  let y := levanta (X n)
  let u := tangenteAux y
  have hzero : resolvente y 0 = 0 := by
    have h := restaResolvente hn y 0 0
    rw [sub_self,sub_self] at h
    exact h.symm
  have hr : proyC y (fun j => (u j : ℂ)) i = (resolvente y u i : ℂ) := by
    apply Complex.ext
    · simp only [proyC,Complex.ofReal_re]
    · change resolvente y 0 i = 0
      rw [hzero]
      rfl
  have hb : (fun j => Real.exp (y j) * (-u) j) = fuenteDos X n := by
    funext j
    cases j <;> simp [u,y,tangenteAux,factorCelda,fuenteDos,levanta,p] <;> ring
  have hneg := restaResolvente hn y 0 u
  rw [hzero,zero_sub,zero_sub] at hneg
  have h := gramResolvente hn y (-u)
  rw [hb,←hneg] at h
  have he : -resolvente y u = respuestaDos X n :=
    (existeFirme hn (fun j => Real.exp_pos (y j))).unique h
      (gramAdjunta hn (quieta X) (fuenteDos X n))
  change -proyC y (fun j => (u j : ℂ)) i = _
  rw [hr,← Complex.ofReal_neg,← he]
  rfl

theorem derivadaPotencial : LeyDerivadaPotencial := by
  intro X n hn hx v h0 ha hc i
  let y := levanta (X n)
  have hr := (bolaCerrada bajoPos altoPos).2.1
  have hz : (0:ℂ) ∈ discoP := Metric.mem_ball_self hr
  have hv (j) : DifferentiableAt ℂ (fun t => v t j) 0 :=
    (ha j 0 hz).differentiableAt
  have hg (j) : HasDerivAt (fun t => v t j) (tangenteAux y j : ℂ) 0 := by
    refine (derivadaPaso hn y v h0 hv j).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with t ht
    have hb : ‖t‖ ≤ radioT bajo alto := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp ht).le
    exact (congrFun ((campoFijoC hn hx t _).mp (hc t hb)) j).symm
  have hp := derivadaProyeccionC hn y (v:=v)
    (w:=fun j => (tangenteAux y j : ℂ)) hg i
  rw [← potencialTangenteReal hn X i]
  exact hp.const_sub (y i : ℂ)

theorem derivadaLectura : LeyDerivadaLectura := by
  intro X Y n hn hx v h0 ha hc
  have he :
      (fun i => (deriv (fun t => potencialC (levanta (X n)) (v t) i) 0).re) =
      respuestaDos X n := by
    funext i
    rw [(derivadaPotencial X hn hx v h0 ha hc i).deriv,Complex.ofReal_re]
  rw [he]
  exact lecturaCuadrada hn X Y _ (gramAdjunta hn (quieta X) _)

end
end ReinasMomentos
