import ReinasNudos.Disco

/-! Bloque antes de propagar, en las etiquetas originales de la máscara. -/
namespace ReinasNudos.Centro
open ReinasFisica ReinasFisica.Newton ReinasFisica.Fisico ReinasFisica.Coordenadas
open ReinasCatalogo ReinasCatalogo.Masa ReinasComponentes.Llegada ReinasExtraccion
open ReinasEtiquetas ReinasNudos.Disco Finset Metric
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 1450
variable {s : ℕ} {M : Fin s → Fin s → ℝ} {γ C c δ ρ : ℝ}
  {u v : Campo s} {x : E s} {U : Finset (Sit s)}

structure Campos (M : Fin s → Fin s → ℝ) (u v : Campo s) (c δ : ℝ) : Prop
    extends Equilibrado M u v c δ where
  ini : (∀ i, u i 0 = 0) ∧ (∀ j, v j 0 = 0)
  realU : ∀ U : Finset (Sit s), (U.card:ℝ) < c*s →
    (∀ i, ((u i (borra U)).re:ℂ) = u i (borra U)) ∧
    (∀ j, ((v j (borra U)).re:ℂ) = v j (borra U))

theorem elige (hM : Newton.Datos M C γ) (hr : Radios C γ c δ) :
    ∃ u v : Campo s, Campos M u v c δ := by
  obtain ⟨f,ha,hf⟩ := Newton.rama hM hr
  have hs0 := hM.pos
  have hc0 := hr.c0
  have hz0 : (0:E s) ∈ ball (0:E s) (c*s) := mem_ball_self (by positivity)
  have h0 : f 0 = 0 := by
    symm
    apply (hf 0 hz0).2.2 0
    · simpa using hr.d0.le
    · rw [map_zero]
      apply Prod.ext <;> funext i <;> simp [Newton.R, Newton.r]
  have hrU (U : Finset (Sit s)) (hU : (U.card:ℝ) < c*s) :
      (∀ i, (((f (borra U)).1 i).re:ℂ) = (f (borra U)).1 i) ∧
      (∀ i, (((f (borra U)).2 i).re:ℂ) = (f (borra U)).2 i) := by
    obtain ⟨hn,he,hu'⟩ := hf (borra U) (Vivos.corto hr.c1 le_rfl hU).2
    exact Fisico.real U hr.d0 hn he hu'
  refine ⟨A f,D f,⟨?_,?_,?_,?_,?_⟩,by simp [A,D,h0],hrU⟩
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
  obtain ⟨hr',hi'⟩ := hrU U hU
  obtain ⟨hl,hc⟩ := margenes hM h hu (hf (borra U) hz).2.1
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

def valor (M : Fin s → Fin s → ℝ) (u v : Campo s) (x : E s) (i j : Fin s) : ℂ :=
  (s:ℂ) / Integral.tam x * ((M i j:ℂ) * Complex.exp (u i x + v j x)) - (Integral.tam x)⁻¹

def bloque (M : Fin s → Fin s → ℝ) (u v : Campo s) (x : E s) : Mat s :=
  Matrix.of fun i j => match i,j with
  | .inl r,.inr l => valor M u v x r l
  | .inr l,.inl r => valor M u v x r l
  | _,_ => 0

theorem inicio (hs : 0 < s) (h : Campos M u v c δ) :
    bloque M u v 0 = Canonico.axial M := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  apply Matrix.ext
  rintro (i|i) (j|j) <;>
    simp [bloque,Canonico.axial,valor,h.ini.1,h.ini.2,Integral.tamCero,centrada,hs']

theorem menor (h : Campos M u v c δ) (hu : ejesLibres U) (hU : (U.card:ℝ) < c*s)
    (i j : Lado (s-(U.image Prod.fst).card)) :
    bloque M u v (borra U) (Bloque.vivo hu i) (Bloque.vivo hu j) =
      Canonico.axial (Vivos.matriz M u v hu) i j := by
  obtain ⟨hr,ht⟩ := h.realU U hU
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [bloque,Bloque.vivo,Sum.map_inl,Sum.map_inr,Matrix.of_apply,Canonico.axial,valor,
      Integral.tamBorra hu,centrada,Vivos.matriz,Vivos.ejeA,Vivos.ejeB,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add,hr,ht,neg_add,neg_neg]

theorem mitad (hc : c ≤ 1/2) (hx : x ∈ ball (0:E s) (c*s)) :
    (s:ℝ)/2 < ‖Integral.tam x‖ := by
  have h1 := (Integral.tamCerca x).trans_lt (mem_ball_zero_iff.mp hx)
  have h2 := norm_sub_norm_le (s:ℂ) (Integral.tam x)
  rw [norm_sub_rev,Complex.norm_natCast] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) s)]

def coste (C : ℝ) := 2*(C*Real.exp 1+1)

theorem cota (hM : Newton.Datos M C γ) (hr : Radios C γ c δ) (hc : c ≤ 1/2)
    (h : Campos M u v c δ) (hx : x ∈ ball (0:E s) (c*s)) (i j : Fin s) :
    ‖valor M u v x i j‖ ≤ coste C / s := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast hM.pos
  have ht := mitad hc hx
  have ht' : 0 < ‖Integral.tam x‖ := by linarith only [hs,ht]
  have hC := zero_lt_one.trans_le hM.capacidad
  have hk : ‖(s:ℂ) / Integral.tam x‖ ≤ 2 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ ht']
    linarith only [ht]
  have hi : ‖(Integral.tam x)⁻¹‖ ≤ 2/(s:ℝ) := by
    rw [norm_inv,←one_div,div_le_div_iff₀ ht' hs]
    linarith only [ht]
  have he : ‖Complex.exp (u i x + v j x)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hv := (Complex.re_le_norm _).trans (norm_add_le (u i x) (v j x))
    linarith only [hv,h.ca i x hx,h.cb j x hx,hr.d1]
  have hm : ‖(M i j:ℂ)‖ ≤ C/s := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hM.entrada i j).1]
    exact (hM.entrada i j).2
  unfold valor
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_trans (add_le_add
    (mul_le_mul hk (mul_le_mul hm he (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)) hi)
  unfold coste
  field_simp
  exact le_of_eq (by ring)

def paquete (hM : Newton.Datos M C γ) (hr : Radios C γ c δ) (hc : c ≤ 1/2)
    (h : Campos M u v c δ)
    (hs : ∀ x ∈ ball (0:E s) (c*s), ‖Disco.sim x (bloque M u v x)‖ ≤ ρ) :
    Disco.BloqueBase s c (coste C) ρ where
  A := bloque M u v
  nula := by intro x _ i;cases i <;> rfl
  regular := by
    intro i j x hx
    have hn : Integral.tam x ≠ 0 := norm_pos_iff.mp ((by positivity : (0:ℝ) ≤ s/2).trans_lt (mitad hc hx))
    have a (l r : Fin s) : AnalyticAt ℂ (fun z => valor M u v z l r) x := by
      have he : AnalyticAt ℂ (fun z => Complex.exp (u l z + v r z)) x :=
        analyticAt_cexp.comp ((h.ha l x hx).fun_add (h.hb r x hx))
      unfold valor
      exact ((analyticAt_const.fun_div (Integral.tamAnalitico x) hn).fun_mul
        (analyticAt_const.fun_mul he)).fun_sub ((Integral.tamAnalitico x).fun_inv hn)
    rcases i with i|i <;> rcases j with j|j
    · exact analyticAt_const
    · exact a i j
    · exact a j i
    · exact analyticAt_const
  tam := by
    intro x hx i j
    have hp := zero_lt_one.trans_le hM.capacidad
    have hz : ‖(0:ℂ)‖ ≤ coste C / s := by rw [norm_zero];unfold coste;positivity
    rcases i with i|i <;> rcases j with j|j
    · exact hz
    · exact cota hM hr hc h hx i j
    · exact cota hM hr hc h hx j i
    · exact hz
  operador := hs

end
end ReinasNudos.Centro
