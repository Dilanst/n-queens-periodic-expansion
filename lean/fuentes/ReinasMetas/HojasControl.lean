import ReinasMetas.Hojas

namespace ReinasMetas.Hojas
open Finset Filter Topology Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {n s J : ℕ} {U : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {L : Finset ℕ}
  {K r b R B lam V : ℝ} {P : ℂ → ℂ} {D : Fin s → Fin s → ℝ}

/-- Sólo se pide una cota de orden uno para el producto en la circunferencia.
    Se permiten ceros tanto en la circunferencia como en el interior. -/
def Borde (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ) (R B : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = R → ‖perDisco D z * Complex.exp (-(P z))‖ ≤ B

theorem delBorde (hr : 0 < R) (hp : DifferentiableOn ℂ P (closedBall 0 R))
    (hb : Borde D P R B) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖perDisco D z * Complex.exp (-(P z))‖ ≤ B := by
  let Q := fun z => perDisco D z * Complex.exp (-(P z))
  have hc : DiffContOnCl ℂ Q (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact (perDiferenciable D).differentiableOn.mul hp.neg.cexp
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_ ?_
  · rw [frontier_ball _ hr.ne']
    exact fun y hy => hb y (by simpa only [mem_sphere,dist_zero_right] using hy)
  rwa [closure_ball _ hr.ne']

theorem bordePolinomio {M W : ℝ} (hs : 0 < s)
    (hm : ∀ z : ℂ, ‖z‖ = R → ‖polDisco D z‖ ≤ M)
    (hw : ∀ z : ℂ, ‖z‖ = R → logUnif s - (P z).re ≤ W)
    (hB : M*Real.exp W ≤ B) : Borde D P R B := by
  intro z hz
  rw [discoNormalizado hs,Complex.ofReal_exp,mul_comm (Complex.exp _),mul_assoc,
    ← Complex.exp_add,norm_mul,Complex.norm_exp,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re,← sub_eq_add_neg]
  exact (mul_le_mul (hm z hz) (Real.exp_le_exp.mpr (hw z hz)) (Real.exp_pos _).le
    ((norm_nonneg _).trans (hm z hz))).trans hB

/-- El escalado se comprueba contra el plano físico. La apertura usa sólo
    el catálogo auxiliar y las mismas etiquetas. -/
def Datos (H : PlanoTorres s U L w) (V r R b K B : ℝ) (J n : ℕ) : Prop :=
  ∃ (D : Fin s → Fin s → ℝ) (a c : Fin s → ℝ) (q : ℝ) (P : ℂ → ℂ),
    (∀ i j, H.entrada i j = a i * c j * D i j) ∧
    (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, c j) = Real.exp q ∧
    DifferentiableOn ℂ P (closedBall 0 R) ∧ P 1 = ((V-q:ℝ):ℂ) ∧
    Realiza (auxiliar H) L (curva H D) P r b K J n ∧
    (Borde D P R B ∨ Mayorante D P R B)

theorem equilibraDosPlanos (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 < lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hk : 1 ≤ K)
    (hB : constanteRecorte b (baseCoste (baseDiagramas*K^18)) J ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
      {w : Finset ℕ → ℝ} (H : PlanoTorres s U L w) (V : ℝ), 0 < s →
      Datos H V r R b K B J n → Equilibra H V (caja (2*B)*pesoOrden n J lam) := by
  let A : ℝ := baseDiagramas*K^18
  have hA : 0 ≤ A := by unfold A; positivity
  let d := constanteRecorte b (baseCoste A) J
  have hd : 1 ≤ d := le_max_left _ _
  filter_upwards [equilibraDisco hr hR hl hl' he hb hA hB,
    realizaRecorte hb (baseCoste_nn hA) J,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop d,encogeAncla hl J B]
    with n hEq hrec hn hd' hsml
  intro s U L w H V hs hh
  obtain ⟨D,a,c,q,P,hD,hq,hp,hp1,hreal,hc⟩ := hh
  have ha := apertura H D hs hk hr.le hreal
  rcases hc with hbord|hm
  · let g := V-q-logUnif s
    have hq' : logUnif s + g = V-q := by unfold g; ring
    have hp' := analiticaDisco hr (hp.mono (closedBall_subset_closedBall hR))
    have hz := perDiferenciable D
    have hz' : AnalyticAt ℂ (perDisco D) 0 :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall hz)
    have hloc := hrec _ _ r hr hp'.differentiableAt (aperturaRecorta hA hz' hp' ha)
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hδ : d / (n:ℝ)^(J+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (hd'.trans (le_self_pow₀ hn' (by omega)))
    have herr := alcanzaUno hn (hd.trans hB) hr hR hl.le hl' he hz hp
      (delBorde (by linarith) hp hbord) hδ
      (colaAdmisible hn hd) (div_le_div_of_nonneg_right hB (by positivity)) hloc
    rw [errorPermanente (D:=D) hs (P:=P) (g:=g) (by rw [hq',hp1])] at herr
    refine ⟨D,a,c,q,g,_,hD,hq,herr,hsml,?_⟩
    rw [show q + logUnif s + g - V = 0 by unfold g; ring,abs_zero,zero_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold pesoOrden; positivity)
    unfold caja
    linarith only [show 0 ≤ B^2 * Real.exp 2 by positivity]
  · exact hEq H V hs ⟨D,a,c,q,P,hD,hq,hp,hp1,hm,ha⟩

theorem controlDosPlanos (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 < lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hk : 1 ≤ K)
    (hB : constanteRecorte b (baseCoste (baseDiagramas*K^18)) J ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
      {w : Finset ℕ → ℝ} (H : PlanoTorres s U L w) (V : ℝ), 0 < s →
      Datos H V r R b K B J n → ControlHoja U w L V (caja (2*B)*pesoOrden n J lam) := by
  filter_upwards [equilibraDosPlanos hr hR hl hl' he hb hk hB] with n hen
  intro s U L w H V hs hh
  obtain ⟨D,a,c,q,g,δ,hD,hq,hγ,hsml,hp⟩ := hen H V hs hh
  exact ⟨s,hs,D,q,g,δ,H.enlaza D a c q hD hq,hγ,hsml,hp⟩

/-- Al aplicar el resultado a un alcance, renglones y columnas se reciben
    una sola vez. Ni la apertura ni el retorno exigen otra numeración. -/
theorem controlAlcanzado (hr : 0 < r) (hR : 2*r ≤ R) (hl : 0 < lam) (hl' : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hk : 1 ≤ K)
    (hB : constanteRecorte b (baseCoste (baseDiagramas*K^18)) J ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L F : Finset ℕ}
      {w : Finset ℕ → ℝ} {Y T : Finset (Fin n)} (ht : Tipos Y U w L)
      (ha : Alcance U w L Y F T) (hs : SoloTorres U w F)
      (f c : Fin s → Fin n) (hf : Function.Injective f) (hc : Function.Injective c)
      (hfF : ∀ k, k < n → (k ∈ F ↔ ∃ i, k = (f i).val))
      (hcF : ∀ k, n ≤ k → k < 2*n → (k ∈ F ↔ ∃ j, k = n+(c j).val))
      (hv : ∀ v ∈ F, 2*n ≤ v → {v} ∈ fibrasFila U F)
      (V : ℝ), 0 < s →
      Datos (planoAlcanzado ht ha hs f c hf hc hfF hcF hv) V r R b K B J n →
      ControlHoja U w F V (caja (2*B)*pesoOrden n J lam) := by
  filter_upwards [controlDosPlanos hr hR hl hl' he hb hk hB] with n hn
  intro s U L F w Y T ht ha hs f c hf hc hfF hcF hv V h
  exact hn (planoAlcanzado ht ha hs f c hf hc hfF hcF hv) V h

end
end ReinasMetas.Hojas
