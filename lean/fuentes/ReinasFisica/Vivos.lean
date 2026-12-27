import ReinasFisica.Coordenadas
import ReinasFisica.Gamma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ReinasFisica.Implicita




/-! Una única matriz viva por prescripción. No se eligen ni el menor,
ni sus exponentes, ni el campo S por separado en cada cara. -/
namespace ReinasFisica.Vivos
open Finset Metric ReinasExtraccion ReinasRecorte ReinasRetorno
open ReinasFisica.Coordenadas
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2200
variable {s : ℕ} {U A : Finset (Sit s)} {c K L B d ζ : ℝ}
    {a b : Campo s} {M : Fin s → Fin s → ℝ} {H W : E s → ℂ}

def ejeA (a : Campo s) (U : Finset (Sit s)) (i : Fin (s-(U.image Prod.fst).card)) :=
  -(a (izq U i) (borra U)).re

def ejeB (b : Campo s) (h : ejesLibres U) (i : Fin (s-(U.image Prod.fst).card)) :=
  -(b (der h i) (borra U)).re

def matriz (M : Fin s → Fin s → ℝ) (a b : Campo s) (h : ejesLibres U)
    (i j : Fin (s-(U.image Prod.fst).card)) : ℝ :=
  ((s:ℝ) / ((s-(U.image Prod.fst).card:ℕ):ℝ)) *
    (M (izq U i) (der h j) * Real.exp (-(ejeA a U i + ejeB b h j)))

theorem positiva (hm : ∀ i j, 0 ≤ M i j) (h : ejesLibres U) :
    ∀ i j, 0 ≤ matriz M a b h i j := by
  intro i j
  unfold matriz
  exact mul_nonneg (by positivity) (mul_nonneg (hm _ _) (Real.exp_pos _).le)

theorem escala (M : Fin s → Fin s → ℝ) (a b : Campo s) (h : ejesLibres U)
    (hu : U.card < s) :
    ∀ i j, menor (U.image Prod.fst) (prolonga h) M i j =
      ((((s-(U.image Prod.fst).card:ℕ):ℝ) / s * Real.exp (ejeA a U i) *
        Real.exp (ejeB b h j))) * matriz M a b h i j := by
  intro i j
  have hs : 0 < (s:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hu
  have hk : 0 < ((s-(U.image Prod.fst).card:ℕ):ℝ) := by
    exact_mod_cast (show 0 < s-(U.image Prod.fst).card by rw [vivos h]; omega)
  change M (izq U i) (der h j) = _
  rw [matriz,Real.exp_neg, Real.exp_add]
  field_simp
  ring

theorem factor (h : ejesLibres U) (hu : U.card < s) :
    Real.exp (Menores.ajuste s U) = Cociente.razon s (s - (U.image Prod.fst).card) := by
  rw [vivos h]
  have hs : 0 < (s:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hu
  exact Real.exp_log (by unfold Cociente.razon; positivity)

/-- La forma de ventana de Gamma.desdeVentana puede alimentar este
criterio. Sólo se pide el error absoluto con la ancla común, antes del log. -/
def Compara (M : Fin s → Fin s → ℝ) (a b : Campo s) (H : E s → ℂ)
    (A : Finset (Sit s)) (ζ L B d : ℝ) :=
  ‖(Hhoja M : ℂ) - H 0‖ * (2*Real.exp L) ≤ B*Real.exp (-(s/d)) ∧
  ∀ U ⊆ A, ∀ h : ejesLibres U, (U.card:ℝ) < ζ*s →
    ‖(Hhoja (matriz M a b h) : ℂ) - H (borra U)‖ * (2*Real.exp L) ≤ B*Real.exp (-(s/d))

theorem corto (hc' : c ≤ 1) (hz : ζ ≤ c)
    (hu : (U.card:ℝ) < ζ*s) :
    U.card < s ∧ borra U ∈ ball (0:E s) (c*s) := by
  have h1 := hu.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg s))
  have h2 := h1.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg s) hc')
  exact ⟨Nat.cast_lt.mp h2,mem_ball_zero_iff.mpr ((tam U).trans_lt h1)⟩

theorem carta (hs : 0 < s) (hm : ∀ i j, 0 ≤ M i j)
    (hc : 0 < c) (hc' : c ≤ 1) (hcd : 2 ≤ c*d) (hz : ζ ≤ c)
    (hk : 0 ≤ K) (hb : 4*K ≤ B) (hl : L+1 ≤ B)
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 (c*s)))
    (ha' : ∀ i, ∀ z ∈ ball (0:E s) (c*s), ‖a i z‖ ≤ K)
    (hb' : ∀ i, AnalyticOnNhd ℂ (b i) (ball 0 (c*s)))
    (hb'' : ∀ i, ∀ z ∈ ball (0:E s) (c*s), ‖b i z‖ ≤ K)
    (hg : Gamma.Carta H W (c*s) L) (he : Compara M a b H A ζ L B d) :
    Menores.HayCarta A M ζ B d := by
  have h0 : 0 ∈ ball (0:E s) (c*s) := mem_ball_self (by positivity)
  refine ⟨E s,inferInstance,inferInstance,⟨⟨atomo,1,c,by norm_num,hc,by simpa using hcd,
    fun e _ => (unitario e).le,S a b,Gamma.campo H W,?_,?_,?_,?_⟩⟩⟩
  · intro f hf
    simp only [mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact analitica ha hb'
    exact Gamma.analitica hg
  · intro f hf z hzz
    simp only [mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl
    · have hx : ‖z‖ ≤ (s:ℝ) := (mem_ball_zero_iff.mp hzz).le.trans
        (mul_le_of_le_one_left (Nat.cast_nonneg s) hc')
      exact (cota hx hk (fun i => ha' i z hzz) (fun i => hb'' i z hzz)).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
    exact (Gamma.cota hg hzz).trans (hl.trans
      (le_mul_of_one_le_right (by linarith : 0 ≤ B)
        (by exact_mod_cast (show 1 ≤ s from hs))))
  · exact Gamma.relativo hg h0 (Gamma.noNeg hm) he.1
  intro U hu hejes hcard
  obtain ⟨hU,ht⟩ := corto hc' hz hcard
  obtain ⟨x,hx,hD⟩ := Gamma.relativo hg ht (Gamma.noNeg (positiva hm hejes))
    (he.2 U hu hejes hcard)
  exact ⟨matriz M a b hejes,ejeA a U,ejeB b hejes,x,by rw [vivos hejes]; omega,
    Nat.sub_le _ _,escala M a b hejes hU,fisica a b hejes,factor hejes hU,hx,hD⟩

end
end ReinasFisica.Vivos




/-! El residuo de equilibrado conserva ambas masas. El término lineal se
retira antes de estimar. Las constantes no dependen del lado. -/
namespace ReinasFisica.Newton
open Finset Metric ReinasFisica.Coordenadas
open ReinasNexos.Escala (cen)
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2500

abbrev X (s : ℕ) := (Fin s → ℂ) × (Fin s → ℂ)
variable {s : ℕ} {M : Fin s → Fin s → ℝ} {z : E s} {c C δ B : ℝ}

def media (v : Fin s → ℂ) : ℂ := (s:ℂ)⁻¹ * ∑ i, v i

def J (M : Fin s → Fin s → ℝ) : X s →ₗ[ℂ] X s where
  toFun v := (fun i => v.1 i + ∑ j, (cen M i j : ℂ) * v.2 j + media v.1,
    fun j => v.2 j + ∑ i, (cen M i j : ℂ) * v.1 i + media v.2)
  map_add' v w := by
    apply Prod.ext <;> funext i <;>
      simp only [media, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib] <;> ring
  map_smul' a v := by
    apply Prod.ext <;> funext i <;>
      simp [media,smul_eq_mul,mul_add,mul_left_comm _ a,mul_sum]

def r (f : Sit s → Fin s) (w : Fin s → ℝ) (z : E s) (u : Fin s → ℂ) : ℂ :=
  (∑ j, (w j : ℂ)*(1 + u j - Complex.exp (u j))) +
  ∑ e : Sit s, z e * ((w (f e) : ℂ)*Complex.exp (u (f e)) - (s:ℂ)⁻¹)

def R (M : Fin s → Fin s → ℝ) (p : E s × X s) : X s :=
  (fun i => r Prod.snd (M i) p.1 (fun j => p.2.1 i + p.2.2 j),
   fun j => r Prod.fst (fun i => M i j) p.1 (fun i => p.2.1 i + p.2.2 j))

theorem caja (x : X s) (hb : 0 ≤ B) : ‖x‖ ≤ B ↔
    (∀ i, ‖x.1 i‖ ≤ B) ∧ ∀ j, ‖x.2 j‖ ≤ B := by
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hb]

theorem coords (x : X s) :
    (∀ i, ‖x.1 i‖ ≤ ‖x‖) ∧ ∀ j, ‖x.2 j‖ ≤ ‖x‖ :=
  (caja _ (norm_nonneg _)).mp le_rfl

theorem regular (M : Fin s → Fin s → ℝ) (p : E s × X s) :
    AnalyticAt ℂ (R M) p := by
  have hx := (ContinuousLinearMap.snd ℂ (E s) (X s)).analyticAt p
  have h₁ : ∀ i : Fin s, AnalyticAt ℂ (fun y : E s × X s => y.2.1 i) p :=
    analyticAt_pi_iff.mp (((ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt p.2).comp hx)
  have h₂ : ∀ i : Fin s, AnalyticAt ℂ (fun y : E s × X s => y.2.2 i) p :=
    analyticAt_pi_iff.mp (((ContinuousLinearMap.snd ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt p.2).comp hx)
  have aux (f : Sit s → Fin s) (w : Fin s → ℝ) (u : E s × X s → Fin s → ℂ)
      (hu : ∀ i, AnalyticAt ℂ (fun y => u y i) p) :
      AnalyticAt ℂ (fun y => r f w y.1 (u y)) p := by
    have hz (e : Sit s) : AnalyticAt ℂ (fun y : E s × X s => y.1 e) p :=
      (coordenada p.1 e).comp ((ContinuousLinearMap.fst ℂ (E s) (X s)).analyticAt p)
    exact (univ.analyticAt_sum (f:=fun j y =>
      (w j : ℂ)*(1 + u y j - Complex.exp (u y j))) (fun j _ =>
        analyticAt_const.mul ((analyticAt_const.add (hu j)).sub (hu j).cexp'))).add
      (univ.analyticAt_sum (f:=fun e (y : E s × X s) => y.1 e *
        ((w (f e) : ℂ)*Complex.exp (u y (f e)) - (s:ℂ)⁻¹))
        (fun e _ => (hz e).mul ((analyticAt_const.mul (hu _).cexp').sub analyticAt_const)))
  unfold R
  apply AnalyticAt.prod
  · exact AnalyticAt.pi fun i => aux Prod.snd (M i) (fun y j => y.2.1 i + y.2.2 j)
      (fun j => (h₁ i).add (h₂ j))
  exact AnalyticAt.pi fun j => aux Prod.fst (fun i => M i j) (fun y i => y.2.1 i + y.2.2 j)
    (fun i => (h₁ i).add (h₂ j))

theorem restoExp {u v : ℂ} (hd : 4*δ ≤ 1) (hu : ‖u‖ ≤ 2*δ) (hv : ‖v‖ ≤ 2*δ) :
    ‖(1+u-Complex.exp u)-(1+v-Complex.exp v)‖ ≤ 12*δ*‖u-v‖ ∧
    ‖Complex.exp u-Complex.exp v‖ ≤ 4*‖u-v‖ := by
  have hdv : ‖u-v‖ ≤ 4*δ := by linarith [norm_sub_le u v]
  have hh := Complex.norm_exp_sub_one_le (hdv.trans hd)
  have hb := Complex.norm_exp_sub_one_le (show ‖v‖ ≤ 1 by linarith)
  have he : Complex.exp (u-v)*Complex.exp v = Complex.exp u := by
    rw [← Complex.exp_add,sub_add_cancel]
  constructor
  · rw [show (1+u-Complex.exp u)-(1+v-Complex.exp v) =
      -((Complex.exp (u-v)-1)*(Complex.exp v-1)+(Complex.exp (u-v)-1-(u-v))) by
        linear_combination he,norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h := mul_le_mul hh hb (norm_nonneg _) (by positivity)
    nlinarith [Complex.norm_exp_sub_one_sub_id_le (hdv.trans hd),
      mul_le_mul_of_nonneg_right hv (norm_nonneg (u-v)),
      mul_le_mul_of_nonneg_right hdv (norm_nonneg (u-v))]
  rw [show Complex.exp u - Complex.exp v = (Complex.exp (u-v)-1)*Complex.exp v by
        rw [sub_mul,he,one_mul],norm_mul]
  have hh' := norm_add_le (Complex.exp v-1) 1
  rw [sub_add_cancel,norm_one] at hh'
  nlinarith [mul_le_mul hh (show ‖Complex.exp v‖ ≤ 2 by linarith) (norm_nonneg _) (by positivity)]

theorem indice (hs : 0 < s) (_hc : 0 ≤ c) (hz : ‖z‖ ≤ c*s) (hB : 0 ≤ B)
    (a : Sit s → ℂ) (ha : ∀ e, ‖a e‖ ≤ B/s) :
    ‖∑ e, z e * a e‖ ≤ c*B := by
  calc
    _ ≤ ∑ e, ‖z e‖ * (B/s) := (norm_sum_le _ _).trans (sum_le_sum fun e _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ha e) (norm_nonneg _))
    _ = ‖z‖ * (B/s) := by rw [←sum_mul, PiLp.norm_eq_of_L1]
    _ ≤ c*s*(B/s) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by field_simp; ring

theorem origen (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hm : ∀ i j, ‖(M i j : ℂ)‖ ≤ C/s) (hz : ‖z‖ ≤ c*s) :
    ‖R M (z,0)‖ ≤ c*(C+1) := by
  have aux (f : Sit s → Fin s) (w : Fin s → ℝ)
      (hw : ∀ i, ‖(w i:ℂ)‖ ≤ C/s) : ‖r f w z 0‖ ≤ c*(C+1) := by
    simp only [r, Pi.zero_apply, add_zero, Complex.exp_zero, sub_self, mul_zero,
      sum_const_zero,zero_add,mul_one]
    apply indice hs hc hz (by positivity)
    intro e
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv,Complex.norm_natCast,add_div,one_div]
    exact add_le_add (hw _) le_rfl
  apply (caja _ (by positivity)).mpr
  constructor
  · intro i
    simp only [R, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,add_zero]
    exact aux Prod.snd (M i) (hm i)
  intro j
  simp only [R, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,add_zero]
  exact aux Prod.fst (fun i => M i j) (fun i => hm i j)

theorem resta (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hd : 4*δ ≤ 1) (hz : ‖z‖ ≤ c*s)
    (f : Sit s → Fin s) (w : Fin s → ℝ) (hw : ∀ i, ‖(w i:ℂ)‖ ≤ C/s)
    (ht : ∑ i, ‖(w i:ℂ)‖ = 1)
    {u v : Fin s → ℂ} (hu : ∀ i, ‖u i‖ ≤ 2*δ) (hv : ∀ i, ‖v i‖ ≤ 2*δ)
    (hB : 0 ≤ B) (hdif : ∀ i, ‖u i-v i‖ ≤ 2*B) :
    ‖r f w z u - r f w z v‖ ≤ (24*δ+8*C*c)*B := by
  unfold r
  rw [add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖∑ j, ((w j : ℂ)*(1+u j-Complex.exp (u j)) -
      (w j : ℂ)*(1+v j-Complex.exp (v j)))‖ ≤ 24*δ*B := by
    refine (norm_sum_le _ _).trans ?_
    conv_rhs => rw [←one_mul (24*δ*B),← ht,sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [←mul_sub,norm_mul]
    refine mul_le_mul_of_nonneg_left ((restoExp hd (hu j) (hv j)).1.trans ?_) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (hdif j) hδ]
  have h₂ := indice hs hc hz (show 0 ≤ 8*C*B by positivity)
    (fun e => (w (f e):ℂ)*(Complex.exp (u (f e)) - Complex.exp (v (f e)))) (by
      intro e
      rw [norm_mul]
      refine (mul_le_mul (hw _) ((restoExp hd (hu _) (hv _)).2.trans
        (show 4 * ‖u (f e)-v (f e)‖ ≤ 8*B by linarith [hdif (f e)]))
        (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring))
  simp only [← mul_sub,sub_sub_sub_cancel_right] 
  have h₃ := add_le_add h₁ h₂
  simp only [← mul_sub] at h₃
  exact h₃.trans (le_of_eq (by ring))

theorem lipschitz (hs : 0 < s) (hc : 0 ≤ c) (hC : 0 ≤ C) (hd : 4*δ ≤ 1)
    (hm : ∀ i j, ‖(M i j : ℂ)‖ ≤ C/s)
    (hf : ∀ i, ∑ j, ‖(M i j:ℂ)‖ = 1) (hg : ∀ j, ∑ i, ‖(M i j:ℂ)‖ = 1)
    (hz : ‖z‖ ≤ c*s) (x y : X s) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) :
    ‖R M (z,x)-R M (z,y)‖ ≤ (24*δ+8*C*c)*‖x-y‖ := by
  have hδ := (norm_nonneg x).trans hx
  have aux (v : X s) (h : ‖v‖ ≤ δ) (i j : Fin s) : ‖v.1 i + v.2 j‖ ≤ 2*δ :=
    (norm_add_le _ _).trans (by linarith only [h,(coords v).1 i,(coords v).2 j])
  have hv (i j : Fin s) : ‖(x.1 i + x.2 j) - (y.1 i + y.2 j)‖ ≤ 2*‖x-y‖ := by
    rw [add_sub_add_comm]
    have ht := (norm_add_le ((x-y).1 i) ((x-y).2 j)).trans
      (add_le_add ((coords (x-y)).1 i) ((coords (x-y)).2 j))
    rw [← two_mul] at ht
    exact ht
  apply (caja _ (by positivity)).mpr
  exact ⟨fun i => resta hs hc hC hδ hd hz Prod.snd (M i) (hm i) (hf i)
      (aux x hx i) (aux y hy i) (norm_nonneg _) (hv i),
    fun j => resta hs hc hC hδ hd hz Prod.fst (fun i => M i j) (fun i => hm i j) (hg j)
      (fun i => aux x hx i j) (fun i => aux y hy i j) (norm_nonneg _) (fun i => hv i j)⟩

end
end ReinasFisica.Newton




/-! Se invierte la ecuación de márgenes en el calibre que iguala las
dos medias. La cota real de `Escala` se usa en ambas partes. -/
namespace ReinasFisica.Newton
open Finset Metric ReinasFisica.Coordenadas
open ReinasNexos
open ReinasNexos.Escala (cen coste Par)
open ReinasEstabilidad ReinasMascara ReinasDiscrepancia ReinasTrayecto
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2200
variable {s : ℕ} {M : Fin s → Fin s → ℝ} {z : E s} {γ K c C δ : ℝ}

def pR (x : X s) : Par s := (fun i => (x.1 i).re, fun i => (x.2 i).re)
def pI (x : X s) : Par s := (fun i => (x.1 i).im, fun i => (x.2 i).im)
def base (M : Fin s → Fin s → ℝ) (x : X s) : X s :=
  (fun i => x.1 i + ∑ j, (cen M i j : ℂ) * x.2 j,
   fun j => x.2 j + ∑ i, (cen M i j : ℂ) * x.1 i)

theorem reales (x : X s) : pR (base M x) = Escala.J M (pR x) := by
  apply Prod.ext <;> funext i <;> simp [pR,base,Escala.J,Complex.re_sum]

theorem imaginarias (x : X s) : pI (base M x) = Escala.J M (pI x) := by
  apply Prod.ext <;> funext i <;> simp [pI,base,Escala.J,Complex.im_sum]

theorem separa (x : X s) : ‖x‖ ≤ ‖pR x‖ + ‖pI x‖ := by
  apply (caja _ (by positivity)).mpr
  exact ⟨fun i => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add ((Escala.coords (pR x)).1 i) ((Escala.coords (pI x)).1 i)),
    fun i => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add ((Escala.coords (pR x)).2 i) ((Escala.coords (pI x)).2 i))⟩

theorem doble (hs : 0 < s) (w : Fin s → Fin s → ℝ) (hf : ∀ j, ∑ i, w i j = 1)
    (a b : Fin s → ℂ) :
    media (fun i => a i + (∑ j, (cen w i j : ℂ) * b j) + media a) = 2 * media a := by
  have hj (j) : (∑ i, (cen w i j : ℂ)) = 0 := by
    simp only [cen,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,
      sum_sub_distrib,← Complex.ofReal_sum,hf,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    rw [mul_inv_cancel₀ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0),Complex.ofReal_one,sub_self]
  have ht : (∑ i, ∑ j, (cen w i j : ℂ) * b j) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul,hj,zero_mul,sum_const_zero]
  unfold media
  rw [sum_add_distrib,sum_add_distrib,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  ring

theorem cortaMedia (hs : 0 < s) (a : Fin s → ℂ) {B : ℝ} (h : ∀ i, ‖a i‖ ≤ B) :
    ‖media a‖ ≤ B := by
  unfold media
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => h i)) (by positivity)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem proyeccion (hs : 0 < s) (hf : ∀ i, ∑ j, M i j = 1) (hg : ∀ j, ∑ i, M i j = 1)
    (x : X s) : ‖base M x‖ ≤ 2 * ‖J M x‖ := by
  have ha : media (J M x).1 = 2 * media x.1 := doble hs M hg _ _
  have hb : media (J M x).2 = 2 * media x.2 :=
    doble hs (fun j i => M i j) hf _ _
  have h₁ := cortaMedia hs _ (coords (J M x)).1
  have h₂ := cortaMedia hs _ (coords (J M x)).2
  rw [ha,norm_mul,Complex.norm_ofNat] at h₁
  rw [hb,norm_mul,Complex.norm_ofNat] at h₂
  apply (caja _ (by positivity)).mpr
  constructor
  · intro i
    rw [show (base M x).1 i = (J M x).1 i - media x.1 from (add_sub_cancel_right _ _).symm]
    exact (norm_sub_le _ _).trans (by linarith [(coords (J M x)).1 i,norm_nonneg (media x.1)])
  intro i
  rw [show (base M x).2 i = (J M x).2 i - media x.2 from (add_sub_cancel_right _ _).symm]
  exact (norm_sub_le _ _).trans (by linarith [(coords (J M x)).2 i,norm_nonneg (media x.2)])

theorem inversor (hs : 0 < s) (hf : ∀ i, ∑ j, M i j = 1) (hg : ∀ j, ∑ i, M i j = 1)
    (hgap : segunda M γ) (hγ : 0 < γ) (h1 : γ ≤ 1) (hC : 1 ≤ C)
    (hm : ∀ i j, |cen M i j| ≤ C/s) (x : X s) :
    ‖x‖ ≤ 4 * coste C γ * ‖J M x‖ := by
  have hp : 0 ≤ coste C γ := by unfold coste; have := zero_lt_one.trans_le hC; positivity
  have hf' := Escala.jacobiano hs hf hgap hγ h1 hC hm
  have hR : ‖pR (base M x)‖ ≤ ‖base M x‖ :=
    (Escala.parLe (norm_nonneg _)).mpr
      ⟨fun i => (Complex.abs_re_le_norm _).trans ((coords (base M x)).1 i),
       fun i => (Complex.abs_re_le_norm _).trans ((coords (base M x)).2 i)⟩
  have hI : ‖pI (base M x)‖ ≤ ‖base M x‖ :=
    (Escala.parLe (norm_nonneg _)).mpr
      ⟨fun i => (Complex.abs_im_le_norm _).trans ((coords (base M x)).1 i),
       fun i => (Complex.abs_im_le_norm _).trans ((coords (base M x)).2 i)⟩
  rw [reales] at hR
  rw [imaginarias] at hI
  refine (separa x).trans ((add_le_add (hf' _) (hf' _)).trans ?_)
  rw [←mul_add, mul_comm 4, mul_assoc (coste C γ)]
  exact mul_le_mul_of_nonneg_left (by linarith [proyeccion hs hf hg x]) hp

structure Datos (M : Fin s → Fin s → ℝ) (C γ : ℝ) : Prop where
  pos : 0 < s
  filas : ∀ i, ∑ j, M i j = 1
  columnas : ∀ j, ∑ i, M i j = 1
  entrada : ∀ i j, 0 ≤ M i j ∧ M i j ≤ C/s
  capacidad : 1 ≤ C
  gap : segunda M γ
  g0 : 0 < γ
  g1 : γ ≤ 1

structure Radios (C γ c δ : ℝ) : Prop where
  c0 : 0 < c
  c1 : c ≤ 1
  d0 : 0 < δ
  d1 : 4*δ ≤ 1
  mueve : 4*coste C γ*(c*(C+1)) ≤ δ/4
  contrae : 4*coste C γ*(24*δ+8*C*c) ≤ 1/2

theorem radios (hC : 1 ≤ C) (hg : 0 < γ) : ∃ c δ, Radios C γ c δ := by
  have h₁ := zero_lt_one.trans_le hC
  let K := 4*coste C γ
  have hk : 0 < K := by unfold K coste; positivity
  let d := min (1/4) (1/(96*K))
  have hp : 0 < d := by unfold d; positivity
  let c := min 1 (min (d/(4*K*(C+1))) (1/(32*K*C)))
  have hc : 0 < c := by unfold c; positivity
  have hd : d * (96*K) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ha : c * (4*K*(C+1)) ≤ d :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hb : c * (32*K*C) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c,d,hc,min_le_left _ _,hp,?_,?_,?_⟩
  · linarith [show d ≤ 1/4 from min_le_left _ _]
  · change K * _ ≤ _
    linarith
  change K * _ ≤ _
  linarith

theorem rama (h : Datos M C γ) (hr : Radios C γ c δ) :
    ∃ f : E s → X s, AnalyticOnNhd ℂ f (ball 0 (c*s)) ∧
      ∀ z ∈ ball (0:E s) (c*s), ‖f z‖ < δ ∧ J M (f z) = R M (z,f z) ∧
        ∀ y, ‖y‖ ≤ δ → J M y = R M (z,y) → y = f z := by
  let K := 4*coste C γ
  have hγ := h.g0
  have hC := zero_lt_one.trans_le h.capacidad
  have hs := h.pos
  have hδ := hr.d0
  have hk : 0 < K := by unfold K coste; positivity
  have hcen (i j) : |cen M i j| ≤ C/s := by
    have hh : (s:ℝ)⁻¹ ≤ C/s := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right h.capacidad (by positivity)
    rw [cen,abs_le]
    constructor <;> linarith [(h.entrada i j).1,(h.entrada i j).2,inv_nonneg.mpr (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have he : ∀ x, ‖x‖ ≤ K * ‖J M x‖ :=
    inversor hs h.filas h.columnas h.gap hγ h.g1 h.capacidad hcen
  have inj : Function.Injective (J M) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hl := he x
    rw [hx,norm_zero,mul_zero] at hl
    exact norm_le_zero_iff.mp hl
  let e := (LinearEquiv.ofBijective (J M)
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hinv (u) : ‖e.symm u‖ ≤ K*‖u‖ := by
    have hl := he (e.symm u)
    change ‖e.symm u‖ ≤ K*‖e (e.symm u)‖ at hl
    rwa [e.apply_symm_apply] at hl
  let G := fun p : E s × X s => e.symm (R M p)
  have hn (i j) : ‖(M i j:ℂ)‖ = M i j := by
    rw [Complex.norm_real,Real.norm_of_nonneg (h.entrada i j).1]
  have hm (i j) := (hn i j).le.trans (h.entrada i j).2
  have hf (i) : ∑ j, ‖(M i j:ℂ)‖ = 1 := by simp only [hn,h.filas]
  have hg (j) : ∑ i, ‖(M i j:ℂ)‖ = 1 := by simp only [hn,h.columnas]
  have h0 (z : E s) (hz : z ∈ ball 0 (c*s)) : ‖G (z,0)‖ ≤ δ/4 :=
    (hinv _).trans ((mul_le_mul_of_nonneg_left (origen hs hr.c0.le hC.le hm
      (mem_ball_zero_iff.mp hz).le) hk.le).trans hr.mueve)
  have hcut (z : E s) (hz : z ∈ ball 0 (c*s)) : Implicita.Corta G z δ := by
    intro x y hx hy
    unfold G
    rw [← map_sub]
    refine (hinv _).trans ((mul_le_mul_of_nonneg_left (lipschitz hs hr.c0.le hC.le
      hr.d1 hm hf hg (mem_ball_zero_iff.mp hz).le x y hx hy) hk.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr.contrae (norm_nonneg _)
  obtain ⟨f,hf',hf''⟩ := Implicita.seleccion (G:=G) isOpen_ball hδ
    (fun z _ x _ => (e.symm.toContinuousLinearMap.analyticAt _).comp (regular M (z,x))) h0 hcut
  refine ⟨f,hf',fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := hf'' z hz
  refine ⟨h₁,?_,?_⟩
  · exact ((e.symm_apply_eq).mp h₂).symm
  intro y hy hj
  exact Implicita.unico (hcut z hz) hy h₁.le (e.symm_apply_eq.mpr hj.symm) h₂

end
end ReinasFisica.Newton




/-! En las prescripciones físicas, la unicidad asegura realidad. La
doble suma obliga a que los dos desplazamientos de calibre se cancelen. -/
namespace ReinasFisica.Fisico
open ReinasFisica.Coordenadas ReinasFisica.Newton
open ReinasExtraccion Finset Metric
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2200
variable {s : ℕ} {M : Fin s → Fin s → ℝ} {U : Finset (Sit s)}
    {x : X s} {γ C c δ : ℝ}

def conjuga (x : X s) : X s := (fun i => conj (x.1 i), fun i => conj (x.2 i))

theorem conjugacion (U : Finset (Sit s))
    (hx : J M x = R M (borra U,x)) : J M (conjuga x) = R M (borra U,conjuga x) := by
  have hv (e : Sit s) : conj (borra U e) = borra U e := by
    have h : borra U e = ∑ w ∈ U, if e = w then (1:ℂ) else 0 :=
      map_sum (PiLp.proj (𝕜:=ℂ) 1 (fun _ : Sit s => ℂ) e) atomo U
    simp [h,apply_ite conj]
  apply Prod.ext
  · funext i
    have h := congrArg (fun v : X s => conj (v.1 i)) hx
    simpa [conjuga,J,R,r,media,hv,← Complex.exp_conj] using h
  funext i
  have h := congrArg (fun v : X s => conj (v.2 i)) hx
  simpa [conjuga,J,R,r,media,hv,← Complex.exp_conj] using h

theorem real (U : Finset (Sit s)) (hd : 0 < δ) (h : ‖x‖ < δ)
    (hx : J M x = R M (borra U,x))
    (hu : ∀ y, ‖y‖ ≤ δ → J M y = R M (borra U,y) → y = x) :
    (∀ i, ((x.1 i).re:ℂ) = x.1 i) ∧ (∀ j, ((x.2 j).re:ℂ) = x.2 j) := by
  have hc : ‖conjuga x‖ ≤ δ := by
    apply (caja _ hd.le).mpr
    simpa [conjuga] using (caja _ hd.le).mp h.le
  have he := hu _ hc (conjugacion U hx)
  have aux (z : ℂ) (hh : conj z = z) : (z.re:ℂ) = z := by
    have hi := congrArg Complex.im hh
    rw [Complex.conj_im] at hi
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  exact ⟨fun i => aux _ (congrArg (fun y : X s => y.1 i) he),
         fun i => aux _ (congrArg (fun y : X s => y.2 i) he)⟩

def k (U : Finset (Sit s)) := s-(U.image Prod.fst).card
def V (M : Fin s → Fin s → ℝ) (x : X s) (h : ejesLibres U) (i j : Fin (k U)) :=
  (M (izq U i) (der h j):ℂ) * Complex.exp (x.1 (izq U i) + x.2 (der h j))

theorem suma (hs : 0 < s) (h : ejesLibres U) (φ : Sit s → Fin s) (ι : Fin (k U) → Fin s)
    (hx : ∀ a : Fin s → ℂ, (∑ i, a (ι i)) = (∑ i, a i) - ∑ e, borra U e * a (φ e))
    (w : Fin s → ℝ) (hw : ∑ i, w i = 1) (u : ℂ) (v : Fin s → ℂ) (m : ℂ)
    (he : u + (∑ i, ((w i - (s:ℝ)⁻¹:ℝ):ℂ) * v i) + m =
      r φ w (borra U) (fun i => u + v i)) :
    (∑ i, (w (ι i):ℂ) * Complex.exp (u + v (ι i))) = (k U:ℂ)/s + (media v - m) := by
  have h1 : (∑ i, (w i:ℂ)) = 1 := by rw [← Complex.ofReal_sum,hw,Complex.ofReal_one]
  have ht : (k U:ℂ)/s = 1 - (U.card:ℂ) * (s:ℂ)⁻¹ := by
    have hu : U.card ≤ s := by
      have := card_le_univ (U.image Prod.fst)
      rw [card_image_of_injOn h.1] at this
      simpa using this
    unfold k
    rw [vivos h,Nat.cast_sub hu]
    have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  rw [hx (fun i => (w i:ℂ)*Complex.exp (u+v i)), ht]
  have hb : (∑ e : Sit s, borra U e) = U.card := masa_borra U
  simp only [r,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,sub_mul,mul_sub,mul_add,
    mul_one,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,hb,h1] at he
  unfold media
  linear_combination he

theorem margenes (hM : Datos M C γ) (h : ejesLibres U) (hu : U.card < s)
    (he : J M x = R M (borra U,x)) :
    (∀ i, ∑ j, V M x h i j = (k U:ℂ)/s) ∧ (∀ j, ∑ i, V M x h i j = (k U:ℂ)/s) := by
  have hf (i) : ∑ j, V M x h i j = (k U:ℂ)/s + (media x.2 - media x.1) :=
    suma hM.pos h Prod.snd (der h) (margenDer h) (M (izq U i)) (hM.filas _) (x.1 (izq U i))
      x.2 (media x.1) (congrArg (fun v : X s => v.1 (izq U i)) he)
  have hg (j) : ∑ i, V M x h i j = (k U:ℂ)/s + (media x.1 - media x.2) := by
    have hc := congrArg (fun v : X s => v.2 (der h j)) he
    change _ = r Prod.fst (fun i => M i (der h j)) (borra U) (fun i => x.1 i + x.2 (der h j)) at hc
    have ha : (fun i => x.1 i + x.2 (der h j)) = (fun i => x.2 (der h j) + x.1 i) := by
      funext i; rw [add_comm]
    rw [ha] at hc
    simpa only [V,add_comm (x.2 (der h j)) (x.1 _)] using
      suma hM.pos h Prod.fst (izq U) (margen h) (fun i => M i (der h j)) (hM.columnas _)
        (x.2 (der h j)) x.1 (media x.2) hc
  have hk : (k U:ℂ) ≠ 0 := by
    exact_mod_cast (show k U ≠ 0 by unfold k; rw [vivos h]; omega)
  have hab : (∑ i, ∑ j, V M x h i j) = ∑ j, ∑ i, V M x h i j := sum_comm
  simp only [hf,hg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hab
  have hx := mul_left_cancel₀ hk hab
  have hm : media x.1 = media x.2 := by linear_combination (-1/2:ℂ)*hx
  simp only [hf,hg,hm,sub_self,add_zero,and_self,implies_true]

def A (f : E s → X s) : Campo s := fun i z => (f z).1 i
def D (f : E s → X s) : Campo s := fun j z => (f z).2 j

structure Equilibrado (M : Fin s → Fin s → ℝ) (a b : Campo s) (c δ : ℝ) : Prop where
  ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 (c*s))
  ca : ∀ i, ∀ z ∈ ball (0:E s) (c*s), ‖a i z‖ ≤ δ
  hb : ∀ j, AnalyticOnNhd ℂ (b j) (ball 0 (c*s))
  cb : ∀ j, ∀ z ∈ ball (0:E s) (c*s), ‖b j z‖ ≤ δ
  balance : ∀ U : Finset (Sit s), ∀ h : ejesLibres U, (U.card:ℝ) < c*s →
    (∀ i, ∑ j, Vivos.matriz M a b h i j = 1) ∧
      (∀ j, ∑ i, Vivos.matriz M a b h i j = 1)

theorem construccion (hM : Datos M C γ) (hr : Radios C γ c δ) :
    ∃ a b : Campo s, Equilibrado M a b c δ := by
  obtain ⟨f,ha,hf⟩ := rama hM hr
  refine ⟨A f,D f,?_,?_,?_,?_,?_⟩
  · intro i z hz
    have ht : AnalyticAt ℂ (fun y => (f y).1) z :=
      ((ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt (f z)).comp (ha z hz)
    exact analyticAt_pi_iff.mp ht i
  · exact fun i z hz => ((coords (f z)).1 i).trans (hf z hz).1.le
  · intro j z hz
    have ht : AnalyticAt ℂ (fun y => (f y).2) z :=
      ((ContinuousLinearMap.snd ℂ (Fin s → ℂ) (Fin s → ℂ)).analyticAt (f z)).comp (ha z hz)
    exact analyticAt_pi_iff.mp ht j
  · exact fun j z hz => ((coords (f z)).2 j).trans (hf z hz).1.le
  intro U h hU
  obtain ⟨hu,hz⟩ := Vivos.corto hr.c1 le_rfl hU
  obtain ⟨hn,he,hu'⟩ := hf (borra U) hz
  obtain ⟨hr',hi'⟩ := real U hr.d0 hn he hu'
  obtain ⟨hl,hc⟩ := margenes hM h hu he
  have hm (i j : Fin (k U)) : (Vivos.matriz M (A f) (D f) h i j:ℂ) =
      (s:ℂ)/(k U:ℂ) * V M (f (borra U)) h i j := by
    simp only [Vivos.matriz,Vivos.ejeA,Vivos.ejeB,A,D,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add,hr',hi',V,k,
      neg_add,neg_neg]
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast hM.pos.ne'
  have hk : (k U:ℂ) ≠ 0 := by
    exact_mod_cast (show k U ≠ 0 by unfold k; rw [vivos h]; omega)
  have hk' : (s:ℂ)/(k U:ℂ) * ((k U:ℂ)/s) = 1 := by field_simp
  constructor
  · intro i
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp only [hm,←mul_sum]
    exact (congrArg (fun z : ℂ => (s:ℂ)/(k U:ℂ) * z) (hl i)).trans hk'
  intro j
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [hm,←mul_sum]
  exact (congrArg (fun z : ℂ => (s:ℂ)/(k U:ℂ) * z) (hc j)).trans hk'

open ReinasDiscos.Ancla (Clase axial)
open ReinasComponentes.Llegada (centrada)
open scoped Matrix Matrix.L2OpNorm
theorem deClase {σ : ℝ} {T : Finset (Sit s)} {u v : Fin s → ℝ}
    (he : ReinasNexos.Escala.Equilibrio T C σ M u v) (hσ : σ < 1) : Datos M C (1-σ) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast he.1.tam
  have ht := he.1.operador
  have hn := (norm_nonneg _).trans ht
  refine ⟨he.1.tam, he.2.1, he.2.2.1, fun i j => ⟨(he.1.entrada i j).1,?_⟩,
    he.1.uno,?_,by linarith,by linarith⟩
  · rw [le_div_iff₀ hp,mul_comm]
    exact (he.1.entrada i j).2
  intro y hy
  let z := (EuclideanSpace.equiv (Fin s) ℂ).symm (fun j => (y j:ℂ))
  rw [Matrix.l2_opNorm_def] at ht
  have hz := ContinuousLinearMap.le_of_opNorm_le _ ht z
  change ‖(EuclideanSpace.equiv (Fin s) ℂ).symm (axial M *ᵥ z)‖ ≤ σ*‖z‖ at hz
  have hq := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at hq
  change (∑ i, ‖(axial M *ᵥ z) i‖^2) ≤ σ^2 * ∑ i, ‖(y i:ℂ)‖^2 at hq
  have hv (i) : (axial M *ᵥ z) i = ((∑ j, M i j * y j : ℝ):ℂ) := by
    change (∑ j, (centrada M (i,j):ℂ) * (y j:ℂ)) = _
    rw [← show ((∑ j, centrada M (i,j)* y j : ℝ):ℂ) = ((∑ j, M i j*y j : ℝ):ℂ) by
      simp only [centrada,sub_mul,sum_sub_distrib,←mul_sum,hy,mul_zero,sub_zero]]
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
  rw [sub_sub_cancel]
  simpa only [hv,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hq

end
end ReinasFisica.Fisico

