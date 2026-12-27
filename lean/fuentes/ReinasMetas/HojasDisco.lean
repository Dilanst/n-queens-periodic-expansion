import ReinasMetas.HojasControl

namespace ReinasMetas.Hojas
open Finset Filter Topology Metric MeasureTheory ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open ReinasOperador (gradoAux)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {n s J : ℕ} {U : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {L : Finset ℕ}
  {K r b R : ℝ} {P : ℂ → ℂ} (H : PlanoTorres s U L w) {D : Fin s → Fin s → ℝ}

/-- Las vacantes constantes no contribuyen a la variación. -/
theorem sumaEnPares {α : Type*} [AddCommMonoid α] (f : Finset ℕ → α)
    (hv : ∀ v ∈ H.V, f {v} = 0) :
    ∑ e ∈ auxiliar H, f e = ∑ i, ∑ j, f (H.par i j) := by
  let p := fun a : Fin s × Fin s => H.par a.1 a.2
  have hi : Function.Injective p := by
    intro a b h
    have he := (parUnico H a.1 a.2 b.1 b.2).mp h
    exact Prod.ext he.1 he.2
  have hsub : univ.image p ⊆ auxiliar H := subset_union_left
  have hsum : ∑ e ∈ univ.image p, f e = ∑ e ∈ auxiliar H, f e := by
    apply sum_subset hsub
    intro e he hx
    rcases (enAuxiliar H).mp he with ⟨i,j,rfl⟩|⟨v,hv',rfl⟩
    · exact (hx (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)).elim
    · exact hv v hv'
  rw [← hsum,sum_image hi.injOn,Fintype.sum_prod_type]

theorem todosDentro (e : Finset ℕ) (he : e ∈ auxiliar H) : e ⊆ L := by
  rcases (enAuxiliar H).mp he with ⟨i,j,rfl⟩|⟨v,hv,rfl⟩
  · exact (mem_filter.mp (cadaPar H i j)).2
  · exact (mem_filter.mp (cadaVacante H hv)).2

theorem accionConstante (hs : 0 < s) (hD : ∀ i, ∑ j, D i j = 1) (z : ℂ) :
    accion (auxiliar H) (curva H D) z = accion (auxiliar H) (curva H D) 0 := by
  apply sub_eq_zero.mp
  unfold accion
  rw [← sum_sub_distrib,sumaEnPares H (fun e => curva H D e z - curva H D e 0)
    (fun v hv => by simp [curvaVacante H D hv])]
  refine sum_eq_zero fun i _ => ?_
  have h : ∑ j, centrada D (i,j) = 0 := by
    simp only [centrada,sum_sub_distrib,hD,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0),sub_self]
  simp only [curvaPar,zero_mul,add_zero,add_sub_cancel_left,← mul_sum,← Complex.ofReal_sum,
    h,Complex.ofReal_zero,mul_zero]

theorem cargaExacta (D : Fin s → Fin s → ℝ) (z : ℂ) :
    (∑ k ∈ L, ∑ e ∈ auxiliar H with k ∈ e, ‖curva H D e z - curva H D e 0‖) =
      2*‖z‖ * ∑ i, ∑ j, |centrada D (i,j)| := by
  let f := fun e => ‖curva H D e z - curva H D e 0‖
  have hid (e : Finset ℕ) (he : e ∈ auxiliar H) :
      (∑ k ∈ L, if k ∈ e then f e else 0) = (e.card:ℝ) * f e := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (todosDentro H e he),
      sum_const,nsmul_eq_mul]
  change (∑ k ∈ L, ∑ e ∈ auxiliar H with k ∈ e, f e) = _
  simp_rw [sum_filter]
  rw [sum_comm,sum_congr rfl hid,sumaEnPares H (fun e => (e.card:ℝ)*f e)
    (fun v hv => by simp [f,curvaVacante H D hv])]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hc : (H.par i j).card = 2 := card_pair (H.hfc i j)
  simp only [hc,Nat.cast_ofNat,f,curvaPar,zero_mul,add_zero,add_sub_cancel_left,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]

theorem masaCentrada (hs : 0 < s) (h0 : ∀ i j, 0 ≤ D i j) (hD : ∀ i, ∑ j, D i j = 1) :
    ∑ i, ∑ j, |centrada D (i,j)| ≤ (s:ℝ)*2 := by
  have hf (i : Fin s) : ∑ j, |centrada D (i,j)| ≤ 2 := by
    calc
      _ ≤ ∑ j, (D i j + (s:ℝ)⁻¹) := by
        refine sum_le_sum fun j _ => ?_
        change |D i j - (s:ℝ)⁻¹| ≤ D i j + (s:ℝ)⁻¹
        exact abs_le.mpr ⟨by linarith [h0 i j],by linarith [show 0 ≤ (s:ℝ)⁻¹ by positivity]⟩
      _ = 2 := by
        rw [sum_add_distrib,hD,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity : (s:ℝ) ≠ 0)]
        norm_num
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun i _ => hf i))

/-- El presupuesto 4R es independiente del número y de la posición de
    los ceros. Basta normalizar las filas y admitir entradas no negativas. -/
theorem discoCurva (hs : 0 < s) (hr : 0 < R) (h0 : ∀ i j, 0 ≤ D i j)
    (hD : ∀ i, ∑ j, D i j = 1) : Disco (auxiliar H) L (curva H D) s R (4*R) := by
  refine ⟨hr,by positivity,?_,?_,?_⟩
  · intro e _
    exact (show Differentiable ℂ (curva H D e) by unfold curva; fun_prop).differentiableOn
  · exact fun e he h => (h (todosDentro H e he)).elim
  · intro z hz
    rw [cargaExacta,hz]
    exact (mul_le_mul_of_nonneg_left (masaCentrada hs h0 hD)
      (by positivity : 0 ≤ 2*R)).trans_eq (by ring)

/-- La correspondencia se reduce a las dos contracciones locales y al
    campo del motor. El calibre es cero y la acción no depende de z. -/
theorem realizaCurva (M : Motor s K) (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (hr : r ≤ 1/288) (h0 : ∀ i j, 0 ≤ D i j)
    (hD : ∀ i, ∑ j, D i j = 1)
    (h : PruebaLocal M (bruta (auxiliar H) L (curva H D)
      (fun _ => accion (auxiliar H) (curva H D) 0) (cuentaFila (filasDe H)) r)
      (ordenInsercion J n) (gradoAux (ordenInsercion J n) J))
    (hp : P 0 = logPlano s)
    (hc : CampoConexo M P (fun _ => accion (auxiliar H) (curva H D) 0) r J
      (ordenInsercion J n)) :
    Realiza (auxiliar H) L (curva H D) P r b K J n := by
  have ha : accion (auxiliar H) (curva H D) =
      (fun _ => accion (auxiliar H) (curva H D) 0) :=
    funext (accionConstante H hs hD)
  refine realizaLocal (v:=fun _ _ => 0) M hs hb hn (fondo H) (origen H D)
    (fun _ _ => analyticAt_const) ?_ (discoCurva H hs (R:=1) zero_lt_one h0 hD) ?_ ?_ ?_ ?_
  · simp [Calibre]
  · unfold baseDisco
    linarith
  · rw [ha]
    exact h
  · simpa [sumaCampo] using hp
  · rw [ha]
    simpa [sumaCampo] using hc

/-- Una sola cota de crecimiento en el radio R' basta para todas las hojas
    de tamaño al menos b·n. También el orden de inserción cabe automáticamente.
    El radio local es fijo, independiente de J. -/
theorem controlConCrecimiento {R' W B M lam : ℝ} (C : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1/288) (hR : 2*r ≤ R) (hR' : R < R')
    (hl : 0 < lam) (hl' : lam ≤ 1) (he : Real.log R = lam*(Real.log R - Real.log r))
    (hb : 0 < b) (hk : 1 ≤ K)
    (hB : constanteRecorte b (baseCoste (baseDiagramas*K^18)) J ≤ B)
    (hM : 0 ≤ M) (hW : (M+1)*Real.exp W ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
      {w : Finset ℕ → ℝ} (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ)
      (a c : Fin s → ℝ) (q V : ℝ) (P : ℂ → ℂ) (m : Motor s K),
      b*(n:ℝ) ≤ (s:ℝ) → (∀ i j, 0 ≤ D i j) → (∀ i, ∑ j, D i j = 1) →
      (∀ i j, H.entrada i j = a i * c j * D i j) →
      (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, c j) = Real.exp q →
      DifferentiableOn ℂ P (closedBall 0 R) → P 0 = logPlano s → P 1 = ((V-q:ℝ):ℂ) →
      PruebaLocal m (bruta (auxiliar H) L (curva H D)
        (fun _ => accion (auxiliar H) (curva H D) 0) (cuentaFila (filasDe H)) r)
        (ordenInsercion J n) (gradoAux (ordenInsercion J n) J) →
      CampoConexo m P (fun _ => accion (auxiliar H) (curva H D) 0) r J
        (ordenInsercion J n) →
      (∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) →
      (∀ y : ℂ, ‖y‖ ≤ R' → ‖parcialesZ D y‖ ≤ M) →
      (∀ z : ℂ, ‖z‖ ≤ R' →
        (∫ t : ℝ in Set.Ioi 0, ‖integrando D z t‖) ≤ Real.exp (C*Real.sqrt s)) →
      ControlHoja U w L V (caja (2*B)*pesoOrden n J lam) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨S,hS⟩ := eventually_atTop.mp (mayoranteDeCrecimiento C hR0 hR' hM hW)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [controlDosPlanos hr hR hl hl' he hb hk hB,
    umbralOrdenInsercion hb (le_refl (0:ℝ)) J,
    (ht.const_mul_atTop hb).eventually_ge_atTop (S:ℝ)] with n hcontrol htam hgr
  intro s U L w H D a c q V P m hs h0 hD heq hq hp hp0 hp1 hloc hcampo hw hcen hcre
  obtain ⟨h1,h2,_⟩ := htam _ hs
  have hs' : 0 < s := by exact_mod_cast h1
  have hN : ordenInsercion J n ≤ s := by
    have h : (ordenInsercion J n:ℝ) ≤ (s:ℝ) := by
      nlinarith only [h1,h2,sq_nonneg (2*(ordenInsercion J n:ℝ)-1)]
    exact_mod_cast h
  have hS' : S ≤ s := by exact_mod_cast (show (S:ℝ) ≤ (s:ℝ) from hgr.trans hs)
  exact hcontrol H V hs' ⟨D,a,c,q,P,heq,hq,hp,hp1,
    realizaCurva H m hs' hs hN hr' h0 hD hloc hp0 hcampo,
    Or.inr (hS s hS' D P hw hcen hcre)⟩

end
end ReinasMetas.Hojas
