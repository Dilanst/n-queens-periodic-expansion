import PuenteK
import Elemental3
import ReinasTercero.PerfilRegularB

/-! # De `TercerCoeficiente` al enunciado elemental del tercer coeficiente -/
namespace Puente
open Set ReinasTaylor ReinasGanancia ReinasEstabilidad ReinasTercero MeasureTheory
noncomputable section

theorem desarrolloSerie (c : ℕ → ℤ → ℝ) : Elemental.Desarrollo c ↔ RevisionMallas.EsSerie c := mismaSerie c

/-- La integral de intervalo de una función continua es su `Area`. -/
theorem areaDe {l r : ℝ} {f : ℝ → ℝ} (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r)) :
    Area l r f (∫ y in l..r, f y) := by
  obtain ⟨G,hG,e⟩ := ReinasMalla.ga_tramo (a := 0) (b := 0) (u := fun _ => l) (v := fun _ => r) (F := fun _ => f)
    (fun _ _ => hlr) fun _ _ => hf
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl,le_rfl⟩
  rw [← e 0 h0]
  exact primitivaArea (hG 0 h0) (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)

theorem ceroDe {a b : ℝ} {f : ℝ → ℝ} (h : ∃ L, LipschitzOnWith L f (Icc a b)) : ∃ B, Cero a b B f := by
  obtain ⟨L,hL⟩ := h
  have hl (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) : |f y - f x| ≤ L*|y-x| := by
    have := hL.dist_le_mul y hy x hx
    rwa [Real.dist_eq,Real.dist_eq] at this
  refine ⟨|f a| + L*|b-a| + L,by positivity,fun x hx => ?_,fun x hx y hy => (hl x hx y hy).trans ?_⟩
  · have ha : a ∈ Icc a b := ⟨le_rfl,hx.1.trans hx.2⟩
    have h1 := hl a ha x hx
    have h2 : |x-a| ≤ |b-a| := by
      rw [abs_of_nonneg (by linarith [hx.1]),abs_of_nonneg (by linarith [hx.1,hx.2])]; linarith [hx.2]
    have h3 : (L:ℝ)*|x-a| ≤ L*|b-a| := mul_le_mul_of_nonneg_left h2 L.2
    have h4 := abs_sub_abs_le_abs_sub (f x) (f a)
    have h5 : (0:ℝ) ≤ L := L.2
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : (0:ℝ) ≤ L*|b-a| := mul_nonneg L.2 (abs_nonneg _)
    linarith [abs_nonneg (f a)]

theorem ceroLip {a b B : ℝ} {f : ℝ → ℝ} (h : Cero a b B f) : ∃ L, LipschitzOnWith L f (Icc a b) :=
  ⟨B.toNNReal,LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ h.1]; exact h.2.2 y hy x hx⟩

/-- Una ecuación f x (I + σ) = 1 con I la integral. -/
theorem ecuacionDe {L R : ℤ} {σ : ℝ} {f u v : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (huv : ∀ x ∈ Icc (L:ℝ) R, u x ≤ v x) (hF : ∀ x ∈ Icc (L:ℝ) R, ContinuousOn (F x) (Icc (u x) (v x)))
    (hp : ∀ x ∈ Icc (L:ℝ) R, 0 < f x) (h : ∀ x ∈ Icc (L:ℝ) R, f x * ((∫ y in u x..v x, F x y) + σ) = 1) :
    Ecuacion L R σ f u v F := fun x hx => by
  have h1 := h x hx
  have h2 := hp x hx
  refine ⟨_,areaDe (huv x hx) (hF x hx),?_,?_⟩
  · by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos h2.le (not_lt.mp k)
    linarith
  · exact eq_inv_of_mul_eq_one_left h1

section
variable {f d s : ℝ → ℝ}

/-- Un perfil continuo elemental es un perfil físico normal del proyecto. -/
theorem fisicoDe (h : Elemental.PerfilContinuo f d s) :
    Fisico ⟨f,f,d,s⟩ ∧ Normal ⟨f,f,d,s⟩ := by
  have cf : ContinuousOn f (Icc 0 1) := h.lisoF.choose_spec.continuousOn
  have cd : ContinuousOn d (Icc (-1) 1) := h.lisoD.choose_spec.continuousOn
  have cs : ContinuousOn s (Icc 0 2) := h.lisoS.choose_spec.continuousOn
  refine ⟨⟨ceroDe h.lisoF,ceroDe h.lisoF,ceroDe h.lisoD,ceroDe h.lisoS,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
  · refine ecuacionDe (fun _ _ => zero_le_one) (fun x hx => ?_) (fun x hx => h.positivoF x (by simpa using hx))
      fun x hx => ?_
    · have hx : x ∈ Icc (0:ℝ) 1 := by simpa using hx
      refine (cf.mul (cd.comp (by fun_prop) fun y hy => ?_)).mul (cs.comp (by fun_prop) fun y hy => ?_)
      all_goals constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · have hx : x ∈ Icc (0:ℝ) 1 := by simpa using hx
      refine Eq.trans ?_ (h.filas x hx)
      rw [add_zero,← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Elemental.densidad]; ring
  · refine ecuacionDe (fun _ _ => zero_le_one) (fun x hx => ?_) (fun x hx => h.positivoF x (by simpa using hx))
      fun x hx => ?_
    · have hx : x ∈ Icc (0:ℝ) 1 := by simpa using hx
      refine (cf.mul (cd.comp (by fun_prop) fun y hy => ?_)).mul (cs.comp (by fun_prop) fun y hy => ?_)
      all_goals constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · have hx : x ∈ Icc (0:ℝ) 1 := by simpa using hx
      refine Eq.trans ?_ (h.columnas x hx)
      rw [add_zero,← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Elemental.densidad]; ring
  · refine ecuacionDe (fun x hx => ?_) (fun x hx => ?_) (fun x hx => h.positivoD x (by simpa using hx))
      fun x hx => ?_
    · have hx : x ∈ Icc (-1:ℝ) 1 := by simpa using hx
      apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
    · have hx : x ∈ Icc (-1:ℝ) 1 := by simpa using hx
      refine ((cf.comp (by fun_prop) fun y hy => ?_).mul (cf.mono fun y hy => ?_)).mul
        (cs.comp (by fun_prop) fun y hy => ?_)
      all_goals
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
        constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]
    · have hx : x ∈ Icc (-1:ℝ) 1 := by simpa using hx
      have k := h.diferencias x hx
      have e : (∫ c in (max 0 (-x))..(min 1 (1-x)), Elemental.densidad f d s (x+c) c) =
          d x * ∫ y in (max 0 (-x))..(min 1 (1-x)), f (x+y) * f y * s (x+2*y) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [Elemental.densidad]
        rw [show x+y-y = x by ring,show x+y+y = x+2*y by ring]; ring
      rw [e] at k
      dsimp only
      rw [mul_add,k]; ring
  · refine ecuacionDe (fun x hx => ?_) (fun x hx => ?_) (fun x hx => h.positivoS x (by simpa using hx))
      fun x hx => ?_
    · have hx : x ∈ Icc (0:ℝ) 2 := by simpa using hx
      apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
    · have hx : x ∈ Icc (0:ℝ) 2 := by simpa using hx
      refine ((cf.comp (by fun_prop) fun y hy => ?_).mul (cf.mono fun y hy => ?_)).mul
        (cd.comp (by fun_prop) fun y hy => ?_)
      all_goals
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
        constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]
    · have hx : x ∈ Icc (0:ℝ) 2 := by simpa using hx
      have k := h.sumas x hx
      have e : (∫ c in (max 0 (x-1))..(min 1 x), Elemental.densidad f d s (x-c) c) =
          s x * ∫ y in (max 0 (x-1))..(min 1 x), f (x-y) * f y * d (x-2*y) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [Elemental.densidad]
        rw [show x-y-y = x-2*y by ring,show x-y+y = x by ring]; ring
      rw [e] at k
      dsimp only
      rw [mul_add,k]; ring

end

theorem positivoDe {L R : ℤ} {σ : ℝ} {f u v : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (h : Ecuacion L R σ f u v F) {x : ℝ}
    (hx : x ∈ Icc (L:ℝ) R) : 0 < f x := by
  obtain ⟨I,_,h1,h2⟩ := h x hx
  rw [h2]; exact inv_pos.mpr h1

theorem margenDe {L R : ℤ} {σ : ℝ} {f u v : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (h : Ecuacion L R σ f u v F) {x : ℝ}
    (hx : x ∈ Icc (L:ℝ) R) (huv : u x ≤ v x) (hF : ContinuousOn (F x) (Icc (u x) (v x))) {g : ℝ → ℝ}
    (hg : ∀ y ∈ Icc (u x) (v x), g y = f x * F x y) : (∫ y in u x..v x, g y) = 1 - σ * f x := by
  obtain ⟨I,a,h1,h2⟩ := h x hx
  have e : (∫ y in u x..v x, g y) = f x * I := by
    rw [pr_area huv hF a,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy => hg y (by rwa [uIcc_of_le huv] at hy)
  have h3 : f x * (I+σ) = 1 := by rw [h2]; exact inv_mul_cancel₀ h1.ne'
  rw [e]; linarith

/-- Y al revés: un perfil físico normal da un perfil continuo elemental. -/
theorem continuoDe {P : Perfil} (hp : Fisico P) (hn : Normal P) :
    Elemental.PerfilContinuo P.fila P.resta P.suma := by
  have cf : ContinuousOn P.fila (Icc 0 1) := pr_ceroCont hp.r.choose_spec
  have cc : ContinuousOn P.columna (Icc 0 1) := pr_ceroCont hp.c.choose_spec
  have cd : ContinuousOn P.resta (Icc (-1) 1) := pr_ceroCont hp.d.choose_spec
  have cs : ContinuousOn P.suma (Icc 0 2) := pr_ceroCont hp.s.choose_spec
  have r1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : x ∈ Icc ((0:ℤ):ℝ) ((1:ℤ):ℝ) := by simpa using hx
  have r2 {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : x ∈ Icc ((-1:ℤ):ℝ) ((1:ℤ):ℝ) := by simpa using hx
  have r3 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 2) : x ∈ Icc ((0:ℤ):ℝ) ((2:ℤ):ℝ) := by simpa using hx
  refine ⟨ceroLip hp.r.choose_spec,ceroLip hp.d.choose_spec,ceroLip hp.s.choose_spec,
    fun t ht => positivoDe hp.fila (r1 ht),fun t ht => positivoDe hp.resta (r2 ht),
    fun t ht => positivoDe hp.suma (r3 ht),fun x hx => ?_,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · refine (margenDe hp.fila (r1 hx) zero_le_one ?_ fun y hy => ?_).trans (by ring)
    · refine (cc.mul (cd.comp (by fun_prop) fun y hy => ?_)).mul (cs.comp (by fun_prop) fun y hy => ?_)
      all_goals constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · simp only [Elemental.densidad]; rw [← hn y hy]; ring
  · refine (margenDe hp.columna (r1 hx) zero_le_one ?_ fun y hy => ?_).trans (by ring)
    · refine (cf.mul (cd.comp (by fun_prop) fun y hy => ?_)).mul (cs.comp (by fun_prop) fun y hy => ?_)
      all_goals constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    · simp only [Elemental.densidad]; rw [← hn x hx]; ring
  · refine (margenDe hp.resta (r2 hx) ?_ ?_ fun y hy => ?_).trans (by ring)
    · apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
    · refine ((cf.comp (by fun_prop) fun y hy => ?_).mul (cc.mono fun y hy => ?_)).mul
        (cs.comp (by fun_prop) fun y hy => ?_)
      all_goals
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
        constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]
    · have hy' : y ∈ Icc (0:ℝ) 1 := by
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy; exact ⟨hy.1.1,hy.2.1⟩
      simp only [Elemental.densidad]
      rw [← hn y hy',show x+y-y = x by ring,show x+y+y = x+2*y by ring]; ring
  · refine (margenDe hp.suma (r3 hx) ?_ ?_ fun y hy => ?_).trans (by ring)
    · apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
    · refine ((cf.comp (by fun_prop) fun y hy => ?_).mul (cc.mono fun y hy => ?_)).mul
        (cd.comp (by fun_prop) fun y hy => ?_)
      all_goals
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
        constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]
    · have hy' : y ∈ Icc (0:ℝ) 1 := by
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy; exact ⟨hy.1.1,hy.2.1⟩
      simp only [Elemental.densidad]
      rw [← hn y hy',show x-y-y = x-2*y by ring,show x-y+y = x by ring]; ring

theorem densidadPerfil (f d s : ℝ → ℝ) (r c : ℝ) : pP ⟨f,f,d,s⟩ r c = Elemental.densidad f d s r c := by
  simp only [pP,Elemental.densidad]; ring

theorem b3Perfil (f d s : ℝ → ℝ) : b3 ⟨f,f,d,s⟩ = Elemental.b3 f d s := by
  simp only [b3,Elemental.b3,JR,Elemental.JR,JD,Elemental.JD,densidadPerfil]

/-- El enunciado elemental sale del objetivo del proyecto. -/
theorem terceroElemental (h : TercerCoeficiente) : Elemental.EnunciadoTercero := by
  obtain ⟨⟨P,hP,hN⟩,⟨c,hc,hu⟩,h⟩ := h
  refine ⟨⟨_,_,_,continuoDe hP hN⟩,c,(desarrolloSerie c).mpr hc,fun c' h' => hu c' ((desarrolloSerie c').mp h'),
    fun f d s hf => ?_⟩
  obtain ⟨a,b⟩ := fisicoDe hf
  obtain ⟨h1,K,B,h2⟩ := h _ a b
  rw [b3Perfil] at h1 h2
  exact ⟨h1,K,B,fun z => h2 c hc z⟩

end
end Puente
#print axioms Puente.terceroElemental
