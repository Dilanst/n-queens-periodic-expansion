import ReinasLlegadaSeis.PotencialComunE

/-!
# Ley L1 · Potencial común de las caras

`pcLey : LeyPotencialComun`. El potencial se define en el polidisco de radio 8 con el equilibrio ya construido,

  g(y) = log(s!/sˢ) − log per M + Σ (masas − fondo) − ½ log(det W(y)/2) + lazos(y) − lazos(0) − Σ x(y).

El determinante no se anula en la bola, que es convexa, así que su logaritmo es analítico (`pcLogaritmo`). Su
parte real es O(s) y la cota del módulo en |b| = 4 sale de Borel y Carathéodory. No hace falta que las masas
sean lipschitzianas hasta el borde ni partir el rayo en un número fijo de tramos.
-/

namespace ReinasLlegadaSeis
open Finset Metric Filter ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Cierre ReinasFisica ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasTrayecto (numerados Corto parada)
open ReinasMascara (cardCuatro)
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open ReinasMetas.Exterior (Margen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n t s : ℕ} {C σ α κ : ℝ}

theorem pcExponencial {n s : ℕ} (R G : Fin s → Fin n) {x : Mascaras.Estado n s} (hx : 4*‖x‖ ≤ 1)
    (a : Mascaras.Tipo n s) : ‖Mascaras.expLinea R G x a‖ ≤ 3 := by
  rw [Mascaras.expLinea,Complex.norm_exp]
  have h1 := (Complex.re_le_norm _).trans ((Mascaras.lineasLe R G x a).trans hx)
  have h2 := Real.exp_le_exp.mpr h1
  have h3 := Real.exp_one_lt_d9
  linarith

/-- Tamaño de las masas en el polidisco. -/
theorem pcTamano {M : Fin s → Fin s → ℝ} {z : Fin s → ℂ} (hM : ∀ i j, 0 ≤ M i j ∧ M i j ≤ C/s)
    (hz : ∀ i, ‖z i‖ ≤ 8) (R G : Fin s → Fin n) {x : Mascaras.Estado n s} (hx : 4*‖x‖ ≤ 1) :
    (∀ e, ‖pcCoef M z (.inl e : Mascaras.Tipo n s) * Mascaras.expLinea R G x (.inl e)‖ ≤ 27*(C/s)) ∧
    ∀ k, ‖pcCoef M z (.inr k : Mascaras.Tipo n s) * Mascaras.expLinea R G x (.inr k)‖ ≤ 3 := by
  constructor
  · intro e
    have hc : ‖pcCoef M z (.inl e : Mascaras.Tipo n s)‖ ≤ (C/s)*9 := by
      rcases e with e|e
      · simp only [pcCoef]
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hM _ _).1]
        refine mul_le_mul (hM _ _).2 ?_ (norm_nonneg _) ((hM e.1 e.2).1.trans (hM _ _).2)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]
        linarith [hz e.1]
      · simp only [pcCoef]
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hM _ _).1]
        exact mul_le_mul (hM _ _).2 ((hz _).trans (by norm_num)) (norm_nonneg _)
          ((hM e.1 e.2).1.trans (hM _ _).2)
    rw [norm_mul]
    exact (mul_le_mul hc (pcExponencial R G hx _) (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq (by ring)
  · intro k
    simp only [pcCoef,one_mul]
    exact pcExponencial R G hx _

/-- Coste por línea del logaritmo del determinante. -/
def pcCosteDet (C σ κ : ℝ) : ℝ := 1+κ*(11*(6*C))+4*Mascaras.K C σ*2

/-- Constante de la cota cuadrática, sin la del permanente. -/
def pcCoste (C σ κ : ℝ) (J : ℕ) : ℝ :=
  (2+κ)*(28*C) + (5*(κ*pcCosteDet C σ κ+1)+6) +
    (ReinasRamas.Catalogo.precio (κ+4*Mascaras.K C σ*2*(11*(6*C))+5*(6*C)+1) J +
      ReinasRamas.Catalogo.precio (κ+1+0+1) J) + κ

/-- Potencial común de una máscara, antes de restar la constante del permanente. -/
theorem pcInstancia {π : OrdenFila n} {q : Posicion n} {R G : Fin (n-t) → Fin n}
    {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ}
    (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ Mascaras.umbral C σ) (hc : Corto π t q α) (h : numerados π t q R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v) (hκ : 1 ≤ κ)
    (hcard : 2*((n-t:ℕ):ℝ)+4*(n:ℝ) ≤ κ*((n-t:ℕ):ℝ)) (J : ℕ) :
    ∃ g : (Fin (n-t) → ℂ) → ℂ, AnalyticOnNhd ℂ g (ball 0 8) ∧
      (∀ y, ‖y‖ ≤ 4 → ‖g y‖ ≤ pcCoste C σ κ J*((n-t:ℕ):ℝ)^2) ∧
      ∀ Y : Finset (Fin (n-t)), potCara J R G (Precios.mascara π t q R G) Y (Cara.lineas R G) =
        Real.log ((∏ i, u i) * ∏ j, v j) + logUnif (n-t) + (g (bandera Y)).re := by
  let A := Precios.mascara π t q R G
  let L := Cara.lineas R G
  let U := catalogoCara R G
  let s := n-t
  let k := Mascaras.K C σ
  let r := 32*k*(α*C)
  have hR : Function.Injective R := h.1
  have hG : Function.Injective G := h.2.1
  have hC : 1 ≤ C := he.1.uno
  have hm := Fisico.deClase he hσ
  have hs0 : 0 < s := hm.pos
  have hs : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs0
  have hk : 1 ≤ k := (Mascaras.escala hC hσ).1
  obtain ⟨hε,_,_,hr4,_⟩ := Mascaras.pequeno hC hσ hα ht
  have H0 := fondoCara hR hG
  have hfuera := pcCeroFuera he
  have hMs (i j) : 0 ≤ M i j ∧ M i j ≤ C/(s:ℝ) :=
    ⟨(he.1.entrada i j).1,(le_div_iff₀ hs).mpr (by rw [mul_comm]; exact (he.1.entrada i j).2)⟩
  have hn : (n:ℝ) ≤ κ*(s:ℝ) := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hl : (L.card:ℝ) ≤ κ*(s:ℝ) := by
    rw [show L.card = 2*s+4*n from pcCuentaLineas hR hG]
    push_cast
    exact hcard
  obtain ⟨w,hw,hw'⟩ := Mascaras.equilibrio hσ hα ht hc h he
  let Q : (Fin s → ℂ) → Finset ℕ → ℂ := fun y => pcMasa M R G y (w y)
  have hwp {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) : 4*‖w y‖ ≤ 1 := by
    have := (hw' y hy).1
    linarith
  have hQt (y) (a : Mascaras.Tipo n s) : Q y (pcAtomo R G a) = pcCoef M y a * Mascaras.expLinea R G (w y) a :=
    pcMasaValor hR hG a
  have hQs {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) :=
    pcTamano (z:=y) hMs (Mascaras.cotaZ hy) R G (hwp hy)
  -- Analiticidad de las masas.
  have hQa {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) (a : Finset ℕ) :
      AnalyticAt ℂ (fun y => Q y a) y := by
    by_cases ha : ∃ b, pcAtomo R G b = a
    · obtain ⟨b,rfl⟩ := ha
      simp only [hQt]
      have hz (i : Fin s) : AnalyticAt ℂ (fun y : Fin s → ℂ => y i) y :=
        (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin s => ℂ) i).analyticAt y
      refine AnalyticAt.mul ?_ (((Mascaras.lineas R G b).analyticAt _).comp (hw y hy)).cexp
      rcases b with (e|e)|j
      · exact analyticAt_const.mul (analyticAt_const.sub (hz _))
      · exact analyticAt_const.mul (hz _)
      · exact analyticAt_const
    · have : (fun y => Q y a) = fun _ => 0 := by
        funext y
        exact Function.extend_apply' _ _ _ ha
      rw [this]
      exact analyticAt_const
  -- Márgenes, difusión e inversa en todo el polidisco.
  have hmar {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) : Margen U L (fun a _ => Q y a) 0 :=
    pcMargen hR hG hfuera hm (hw' y hy).2.1
  have hdif {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) :
      ∀ a ∈ fibrasFila U L, 1 < a.card → ‖Q y a‖ ≤ 5*(6*C)/(s:ℝ) := by
    intro a ha ha'
    rw [show fibrasFila U L = univ.image (pcAtomo R G) from pcFibras,mem_image] at ha
    obtain ⟨(b|b),_,rfl⟩ := ha
    · rw [hQt]
      refine ((hQs hy).1 b).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    · simp [pcAtomo] at ha'
  have hctl {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) := by
    have hinv := pcRespuesta (z:=y) (x:=w y) hR hG hfuera hm
      (Mascaras.inversoFinal hσ hα ht hc h he hy (hw' y hy).1.le) (by linarith : 0 ≤ 4*k)
    exact pcControl (Q:=Q y) (Subset.refl U) H0 hs0 hκ (by linarith : 1 ≤ 6*C) (by linarith : 0 ≤ 4*k*2) hn hl
      (hmar hy) (hdif hy) hinv.1 hinv.2
  -- Logaritmo del determinante.
  have hdetA : AnalyticOnNhd ℂ (fun y => (pcGram n U L s (Q y)).det/2) (ball 0 8) := fun y hy =>
    (pcDetAnalitico fun i j => pcGramAnalitico (hQa hy) i j).div analyticAt_const (by norm_num)
  have hκ0 := zero_le_one.trans hκ
  have hc1 : 1 ≤ pcCosteDet C σ κ := by
    have : 0 ≤ κ*(11*(6*C)) := by positivity
    have hk' : 0 ≤ 4*k*2 := by positivity
    unfold pcCosteDet
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogdet {y : Fin s → ℂ} (hy : y ∈ ball (0:Fin s → ℂ) 8) :
      Real.log ‖(pcGram n U L s (Q y)).det/2‖ = Real.log ‖(pcGram n U L s (Q y)).det‖ - Real.log 2 := by
    rw [norm_div,Complex.norm_ofNat,Real.log_div (norm_ne_zero_iff.mpr (hctl hy).2.1) (by norm_num)]
  obtain ⟨l,hla,hlr,hlb⟩ := pcLogAcotado (a:=κ*(s:ℝ)*pcCosteDet C σ κ+1) hdetA
    (fun y hy => div_ne_zero (hctl hy).2.1 (by norm_num)) (fun y hy => by
      rw [hlogdet hy]
      have h1 : |Real.log ‖(pcGram n U L s (Q y)).det‖| ≤ κ*(s:ℝ)*pcCosteDet C σ κ := (hctl hy).2.2
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1,h1.2])
  -- El potencial.
  let p : Finset ℕ → ℝ := precioOrigen (ejesF n L) (ejesC n L) s
  let g : (Fin s → ℂ) → ℂ := fun y => ∑ a ∈ fibrasFila U L, (Q y a - (p a:ℂ)) - l y/2 +
    (pcLazos J n U L s (Q y) - pcLazos J n U L s fun a => (p a:ℂ)) - ∑ i, pcCoord (w y) i
  have hs2 : (1:ℝ) ≤ (s:ℝ)^2 := one_le_pow₀ hs1
  have hss : (s:ℝ) ≤ (s:ℝ)^2 := le_self_pow₀ hs1 (by norm_num)
  refine ⟨g,?_,?_,?_⟩
  · intro y hy
    have hcoord (i : PcLinea n s) : AnalyticAt ℂ (fun y => pcCoord (w y) i) y := by
      have h1 : AnalyticAt ℂ (fun y => (w y).1) y :=
        ((ContinuousLinearMap.fst ℂ (Newton.X s) (Mascaras.Ob n → ℂ)).analyticAt _).comp (hw y hy)
      have h2 : AnalyticAt ℂ (fun y => (w y).2) y :=
        ((ContinuousLinearMap.snd ℂ (Newton.X s) (Mascaras.Ob n → ℂ)).analyticAt _).comp (hw y hy)
      have h3 : AnalyticAt ℂ (fun y => (w y).1.1) y :=
        ((ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt _).comp h1
      have h4 : AnalyticAt ℂ (fun y => (w y).1.2) y :=
        ((ContinuousLinearMap.snd ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt _).comp h1
      rcases i with (i|i)|i
      · exact analyticAt_pi_iff.mp h3 i
      · exact analyticAt_pi_iff.mp h4 i
      · exact analyticAt_pi_iff.mp h2 i
    exact (((Finset.analyticAt_sum _ fun a _ => (hQa hy a).sub analyticAt_const).sub
      ((hla y hy).div analyticAt_const (by norm_num))).add
      ((pcLazosParametro (hQa hy) (hctl hy).2.1 J).sub analyticAt_const)).sub
      (Finset.analyticAt_sum _ fun i _ => hcoord i)
  · intro y hy4
    have hy : y ∈ ball (0:Fin s → ℂ) 8 := mem_ball_zero_iff.mpr (hy4.trans_lt (by norm_num))
    have hCs : C/(s:ℝ) ≤ C := div_le_self (by linarith) hs1
    have h1 : ‖∑ a ∈ fibrasFila U L, (Q y a - (p a:ℂ))‖ ≤ (2+κ)*(28*C)*(s:ℝ)^2 := by
      rw [show ∑ a ∈ fibrasFila U L, (Q y a - (p a:ℂ)) = _ from pcSuma hR hG _]
      have hp (a) : ‖(p a:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real]
        change ‖precioOrigen (ejesF n L) (ejesC n L) s a‖ ≤ 1
        unfold precioOrigen
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ hs1
        · simp
        · simp
      have hb (b : Mascaras.Tipo n s) : ‖Q y (pcAtomo R G b) - (p (pcAtomo R G b):ℂ)‖ ≤ 28*C := by
        refine (norm_sub_le _ _).trans ?_
        have h2 := hp (pcAtomo R G b)
        have h3 : ‖Q y (pcAtomo R G b)‖ ≤ 27*C := by
          rw [hQt]
          rcases b with b|b
          · exact ((hQs hy).1 b).trans (by linarith)
          · exact ((hQs hy).2 b).trans (by linarith)
        linarith
      refine (norm_sum_le _ _).trans ((sum_le_sum fun b _ => hb b).trans ?_)
      rw [sum_const,card_univ,nsmul_eq_mul]
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      push_cast
      have h2 : (s:ℝ)*s+s*s+(2*n+2*n) ≤ (2+κ)*(s:ℝ)^2 := by
        have h3 : κ*(s:ℝ) ≤ κ*(s:ℝ)^2 := mul_le_mul_of_nonneg_left hss hκ0
        have h4 : 2*(s:ℝ)+4*(n:ℝ) ≤ κ*(s:ℝ) := hcard
        nlinarith
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
    have h2 : ‖l y/2‖ ≤ (5*(κ*pcCosteDet C σ κ+1)+6)*(s:ℝ)^2 := by
      have h3 := hlb y hy4
      have h4 : κ*pcCosteDet C σ κ*(s:ℝ) ≤ κ*pcCosteDet C σ κ*(s:ℝ)^2 :=
        mul_le_mul_of_nonneg_left hss (by positivity)
      rw [norm_div,Complex.norm_ofNat]
      have h5 := norm_nonneg (l y)
      nlinarith
    have h3 : ‖pcLazos J n U L s (Q y) - pcLazos J n U L s fun a => (p a:ℂ)‖ ≤
        (ReinasRamas.Catalogo.precio (κ+4*Mascaras.K C σ*2*(11*(6*C))+5*(6*C)+1) J +
          ReinasRamas.Catalogo.precio (κ+1+0+1) J)*(s:ℝ)^2 := by
      have h4 : ‖pcLazos J n U L s (Q y)‖ ≤ ReinasRamas.Catalogo.precio
          (κ+4*Mascaras.K C σ*2*(11*(6*C))+5*(6*C)+1) J := ReinasRamas.Catalogo.todos (hctl hy).1 J
      have h5 := pcFondo H0 hs0 hκ hn hl J
      have h6 := (norm_sub_le _ _).trans (add_le_add h4 h5)
      exact h6.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h6) hs2)
    have h4 : ‖∑ i, pcCoord (w y) i‖ ≤ κ*(s:ℝ)^2 := by
      have hb (i : PcLinea n s) : ‖pcCoord (w y) i‖ ≤ 1 := by
        have h5 : ‖w y‖ ≤ 1 := by linarith [hwp hy,norm_nonneg (w y)]
        refine le_trans ?_ h5
        rw [Prod.norm_def]
        rcases i with (i|j)|i
        · exact ((Newton.coords _).1 i).trans (le_max_left _ _)
        · exact ((Newton.coords _).2 j).trans (le_max_left _ _)
        · exact (norm_le_pi_norm (w y).2 i).trans (le_max_right _ _)
      refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hb i).trans ?_)
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
      simp only [Fintype.card_sum,Fintype.card_fin]
      push_cast
      have h5 : κ*(s:ℝ) ≤ κ*(s:ℝ)^2 := mul_le_mul_of_nonneg_left hss hκ0
      have h6 : 2*(s:ℝ)+4*(n:ℝ) ≤ κ*(s:ℝ) := hcard
      linarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq ?_)
    unfold pcCoste
    ring
  · intro Y
    have hb1 : rayo Y ((1:ℝ):ℂ) = bandera Y := by simp [rayo]
    have hy : bandera Y ∈ ball (0:Fin s → ℂ) 8 := by
      have hv := (rayo Y).le_of_opNorm_le (normaRayo Y) ((1:ℝ):ℂ)
      rw [hb1,one_mul,Complex.norm_real,norm_one] at hv
      exact mem_ball_zero_iff.mpr (hv.trans_lt (by norm_num))
    obtain ⟨_,hexp⟩ := Mascaras.segmento hσ hα ht hc h he Y (b:=1) ⟨zero_le_one,le_rfl⟩ (x:=w (bandera Y))
      (hw' _ hy).1.le (by rw [hb1]; exact (hw' _ hy).2.1)
    obtain ⟨q',l',hq,hMas,hdual,hsum⟩ := pcBandera (Y:=Y) hR hG he hexp
      (pcMargen hR hG hfuera hm (hw' _ hy).2.1)
    have hfun : (fun a => (q' a:ℂ)) = Q (bandera Y) := funext hq
    have htal : talla n L = s := H0.nr
    have hfon (a) : masasFondo n L a = p a := by
      change precioOrigen (ejesF n L) (ejesC n L) (talla n L) a = _
      rw [htal]
    have hsum2 : ∑ a ∈ fibrasFila U L, (Q (bandera Y) a - (p a:ℂ)) =
        ((∑ a ∈ fibrasFila U L, (q' a - p a) : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun a _ => by rw [Complex.ofReal_sub,hq a]
    have hl2 : (l (bandera Y)/2).re = (Real.log ‖(pcGram n U L s (Q (bandera Y))).det‖ - Real.log 2)/2 := by
      rw [show l (bandera Y)/2 = l (bandera Y)/((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,hlr _ hy,hlogdet hy]
    have hpot : potCara J R G A Y L = potBalance J n U L q' - ∑ i ∈ L, l' i :=
      potDeMasas pesoNoNeg hMas hdual
    change potCara J R G A Y L = _
    rw [hpot,potBalance,pcGramReal,pcLazosReal,pcLazosReal,hfun]
    simp only [hfon,htal]
    rw [show ∑ i ∈ L, l' i = _ from hsum]
    change _ = _ + (∑ a ∈ fibrasFila U L, (Q (bandera Y) a - (p a:ℂ)) - l (bandera Y)/2 +
      (pcLazos J n U L s (Q (bandera Y)) - pcLazos J n U L s fun a => (p a:ℂ)) -
      ∑ i, pcCoord (w (bandera Y)) i).re
    rw [hsum2]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,hl2]
    ring

/-- Ley L1: potencial común en el polidisco de radio 8, cota cuadrática en |b| = 4 y valor en toda bandera. -/
theorem pcLey : LeyPotencialComun := by
  intro C σ hC hσ
  refine ⟨Mascaras.umbral C σ,(Mascaras.escala hC hσ).2,fun α hα hαu b hb hb1 J _ => ?_⟩
  obtain ⟨T,hT,hper⟩ := pcPermanente hC hσ
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp hper
  let κ : ℝ := 2+4/b
  have hκ : 1 ≤ κ := by
    have : 0 < 4/b := by positivity
    simp only [κ]
    linarith
  refine ⟨max 0 (T+pcCoste C σ κ J),le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop ⌈(s₀:ℝ)/b⌉₊] with n hn π q _ hc R G hr M u v he
  have hsn : b*(n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) := by
    have h1 : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) hb1.le)
    have h2 : n-parada b n = ⌈b*(n:ℝ)⌉₊ := by unfold parada; omega
    rw [h2]
    exact Nat.le_ceil _
  have hs : s₀ ≤ n-parada b n := by
    have h1 := (Nat.ceil_le.mp hn)
    rw [div_le_iff₀ hb] at h1
    have h2 : (s₀:ℝ) ≤ ((n-parada b n:ℕ):ℝ) := by linarith
    exact_mod_cast h2
  have hcard : 2*((n-parada b n:ℕ):ℝ)+4*(n:ℝ) ≤ κ*((n-parada b n:ℕ):ℝ) := by
    have h1 : (n:ℝ) ≤ ((n-parada b n:ℕ):ℝ)/b := (le_div_iff₀ hb).mpr (by linarith)
    have h2 : κ*((n-parada b n:ℕ):ℝ) = 2*((n-parada b n:ℕ):ℝ)+4*(((n-parada b n:ℕ):ℝ)/b) := by
      simp only [κ]
      ring
    rw [h2]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) _
  obtain ⟨g,hg,hgb,hgv⟩ := pcInstancia hσ hα hαu hc hr he hκ hcard J
  let c : ℝ := logUnif (n-parada b n) - Real.log (perHoja M)
  have hc' : |c| ≤ T*((n-parada b n:ℕ):ℝ)^2 := hs₀ _ hs _ M u v he
  refine ⟨fun y => (c:ℂ) + g y,fun y hy => analyticAt_const.add (hg y hy),fun Y b' hb' => ?_,fun Y => ?_⟩
  · have h1 : ‖rayo Y b'‖ ≤ 4 := by
      have hv := (rayo Y).le_of_opNorm_le (normaRayo Y) b'
      rwa [one_mul,hb'] at hv
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine (add_le_add hc' (hgb _ h1)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [hgv Y,Complex.add_re,Complex.ofReal_re,ReinasEmpareja.Llegada.origen]
    simp only [c]
    ring

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.pcLey
