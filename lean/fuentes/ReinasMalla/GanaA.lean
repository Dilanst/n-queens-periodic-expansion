import ReinasMalla.Potencias
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Las cuatro integrales del perfil ganan un orden, para un perfil cualquiera. Demostrado.

Primera parte de `LeyGana`. No se pide que el perfil resuelva el sistema: la primitiva que necesita
`partirTres` sale de la continuidad de los factores en la hoja entera, y ésta, de que los tramos vecinos
comparten su nodo. -/
namespace ReinasMalla
open Set ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

theorem ga_contReg {a b : ℝ} {p : ℕ} {f : ℝ → ℝ} (h : Reg a b p f) : ContinuousOn f (Icc a b) := by
  obtain ⟨B,hB⟩ := h
  have h0 := baseSuave hB
  refine (LipschitzOnWith.of_dist_le_mul (K := B.toNNReal) fun x hx y hy => ?_).continuousOn
  rw [Real.coe_toNNReal _ h0.1,Real.dist_eq,Real.dist_eq]
  exact h0.2.2 y hy x hx

/-- Dos tramos vecinos comparten su nodo, así que hay continuidad en la hoja entera. -/
theorem ga_continua {m p : ℕ} (hm : 0 < m) {L R : ℤ} {f : ℝ → ℝ} (h : Campo m p L R f) :
    ContinuousOn f (Icc (L:ℝ) R) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rcases lt_or_ge R L with hlt | hle
  · rw [Icc_eq_empty (by simpa using hlt)]; exact continuousOn_empty f
  have paso : ∀ k : ℕ, (k:ℤ) ≤ (R-L)*m → ContinuousOn f (Icc (L:ℝ) (L+(k:ℝ)/m)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk
      have e1 : (L:ℝ)+(k:ℝ)/m = ((L*m+k:ℤ):ℝ)/m := by push_cast; field_simp
      have e2 : (L:ℝ)+((k+1:ℕ):ℝ)/m = (((L*m+k:ℤ):ℝ)+1)/m := by push_cast; field_simp; ring
      have h1 : (L:ℝ) ≤ L+(k:ℝ)/m := le_add_of_nonneg_right (by positivity)
      have h2 : (L:ℝ)+(k:ℝ)/m ≤ L+((k+1:ℕ):ℝ)/m := by
        have : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
        gcongr
      have h3 : (L:ℝ)+((k+1:ℕ):ℝ)/m ≤ R := by
        have : ((k:ℝ)+1) ≤ (R-L)*m := by exact_mod_cast hk
        have : ((k+1:ℕ):ℝ)/m ≤ R-L := by rw [div_le_iff₀ hm']; push_cast; exact this
        linarith
      have hl : Limpio m ((L:ℝ)+(k:ℝ)/m) (L+((k+1:ℕ):ℝ)/m) := by
        rw [e1,e2]; exact limpioTramo m hm _
      rw [← Icc_union_Icc_eq_Icc h1 h2]
      exact ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc (ih (by omega))
        (ga_contReg (h _ _ h1 h2 h3 hl))
  have hN : 0 ≤ (R-L)*m := mul_nonneg (by omega) (by omega)
  have := paso ((R-L)*m).toNat (by rw [Int.toNat_of_nonneg hN])
  have e : (L:ℝ)+((((R-L)*m).toNat:ℕ):ℝ)/m = R := by
    have : ((((R-L)*m).toNat:ℕ):ℝ) = (R-L)*m := by
      have := Int.toNat_of_nonneg hN
      exact_mod_cast this
    rw [this,mul_div_cancel_right₀ _ hm'.ne']; ring
  rwa [e] at this

/-- Primitiva transversal de un integrando continuo en cada sección. -/
theorem ga_tramo {a b : ℝ} {u v : ℝ → ℝ} {F : Peso} (huv : Antes a b u v)
    (hF : ∀ x ∈ Icc a b, ContinuousOn (F x) (Icc (u x) (v x))) :
    ∃ G, Tramo a b u v F G ∧ ∀ x ∈ Icc a b, valor G u v x = ∫ y in u x..v x, F x y := by
  refine ⟨fun x y => ∫ t in u x..y, F x t,fun x hx y hy => ?_,fun x hx => ?_⟩
  · have hc : Continuous (IccExtend (huv x hx) ((Icc (u x) (v x)).restrict (F x))) :=
      (continuousOn_iff_continuous_restrict.mp (hF x hx)).Icc_extend'
    have he : ∀ t ∈ Icc (u x) (v x), IccExtend (huv x hx) ((Icc (u x) (v x)).restrict (F x)) t = F x t :=
      fun t ht => by rw [IccExtend_of_mem _ _ ht]; rfl
    have hi : ∀ z ∈ Icc (u x) (v x), ∫ t in u x..z, F x t =
        ∫ t in u x..z, IccExtend (huv x hx) ((Icc (u x) (v x)).restrict (F x)) t := by
      intro z hz
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hz.1] at ht
      exact (he t ⟨ht.1,ht.2.trans hz.2⟩).symm
    have hd : HasDerivAt (fun z => ∫ t in u x..z, IccExtend (huv x hx) ((Icc (u x) (v x)).restrict (F x)) t)
        (F x y) y := by
      rw [← he y hy]
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    intro ε hε
    rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hd
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hd hε)
    refine ⟨δ/2,by positivity,fun z hz hzy => ?_⟩
    have := hb z (by rw [Metric.mem_ball,Real.dist_eq]; linarith)
    simp only [Real.norm_eq_abs,smul_eq_mul] at this
    dsimp only
    rw [hi z hz,hi y hy,mul_comm (F x y)]
    exact this
  · simp only [valor,intervalIntegral.integral_same,sub_zero]

/-! ## Las cuatro integrales -/

def ga_intFila (P : Perfil) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, P.columna y * P.resta (x-y) * P.suma (x+y)
def ga_intColumna (P : Perfil) (y : ℝ) : ℝ := ∫ x in (0:ℝ)..1, P.fila x * P.resta (x-y) * P.suma (x+y)
def ga_intResta (P : Perfil) (d : ℝ) : ℝ :=
  ∫ y in max 0 (-d)..min 1 (1-d), P.fila (d+y) * P.columna y * P.suma (d+2*y)
def ga_intSuma (P : Perfil) (q : ℝ) : ℝ :=
  ∫ y in max 0 (q-1)..min 1 q, P.fila (q-y) * P.columna y * P.resta (q-2*y)

variable {m p : ℕ} {P : Perfil}

theorem ga_fila (hm : 0 < m) (hc : Campo m p 0 1 P.columna) (hd : Campo m p (-1) 1 P.resta)
    (hs : Campo m p 0 2 P.suma) : Campo (12*m) (p+1) 0 1 (ga_intFila P) := by
  intro a b ha hab hb hl
  have hpar := ejePar m a b
  have cc := ga_continua hm hc
  have cd := ga_continua hm hd
  have cs := ga_continua hm hs
  norm_num only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat] at ha hb cc cd cs
  obtain ⟨G,hg,he⟩ := ga_tramo (F := fun x y => P.columna y * P.resta (x-y) * P.suma (x+y)) hpar.le (by
    intro x hx
    refine (cc.mul (cd.comp (by fun_prop) ?_)).mul (cs.comp (by fun_prop) ?_)
    all_goals
      intro y hy
      constructor <;> dsimp only <;> linarith [hx.1,hx.2,hy.1,hy.2])
  refine regIgual (partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraY hm) hc ?_
    (by decide : (-1:ℤ) < 1) (fronteraMenos hm) hd ?_
    (by decide : (0:ℤ) < 2) (fronteraMas hm) hs ?_ hg (cartaFila p P)) fun x hx => (he x hx).symm
  all_goals
    intro x hx y hy
    simp only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,mem_Icc] at hx hy ⊢
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem ga_columna (hm : 0 < m) (hr : Campo m p 0 1 P.fila) (hd : Campo m p (-1) 1 P.resta)
    (hs : Campo m p 0 2 P.suma) : Campo (12*m) (p+1) 0 1 (ga_intColumna P) := by
  intro a b ha hab hb hl
  have hpar := ejePar m a b
  have cr := ga_continua hm hr
  have cd := ga_continua hm hd
  have cs := ga_continua hm hs
  norm_num only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat] at ha hb cr cd cs
  obtain ⟨G,hg,he⟩ := ga_tramo (F := fun y x => P.fila x * P.resta (x-y) * P.suma (x+y)) hpar.le (by
    intro x hx
    refine (cr.mul (cd.comp (by fun_prop) ?_)).mul (cs.comp (by fun_prop) ?_)
    all_goals
      intro y hy
      constructor <;> dsimp only <;> linarith [hx.1,hx.2,hy.1,hy.2])
  refine regIgual (partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraY hm) hr ?_
    (by decide : (-1:ℤ) < 1) (fronteraResta hm) hd ?_
    (by decide : (0:ℤ) < 2) (fronteraCambio hm) hs ?_ hg (cartaColumna p P)) fun x hx => (he x hx).symm
  all_goals
    intro x hx y hy
    simp only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,mem_Icc] at hx hy ⊢
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem ga_resta (hm : 0 < m) (hr : Campo m p 0 1 P.fila) (hc : Campo m p 0 1 P.columna)
    (hs : Campo m p 0 2 P.suma) : Campo (12*m) (p+1) (-1) 1 (ga_intResta P) := by
  intro a b ha hab hb hl
  have h0 := (ejePar m a b).ini
  have h1 := (ejePar m a b).fin
  have hr' : Rayo m (fun x => -x) := by
    simpa using rayoUnidad (m := m) (-1) 0 (by decide) (by decide)
  have hs' : Rayo m (fun x => 1-x) := by
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg,add_comm] using
      rayoUnidad (m := m) (-1) 1 (by decide) (by decide)
  obtain ⟨u,hu,eu⟩ := rayoMax hm hl h0 hr'
  obtain ⟨v,hv,ev⟩ := rayoMin hm hl h1 hs'
  have cr := ga_continua hm hr
  have cc := ga_continua hm hc
  have cs := ga_continua hm hs
  norm_num only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat] at ha hb cr cc cs
  have hpar : Par m a b u v := by
    refine ⟨hu,hv,?_⟩
    intro x hx
    rw [eu x hx,ev x hx]
    apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
  obtain ⟨G,hg,he⟩ := ga_tramo (F := fun d y => P.fila (d+y) * P.columna y * P.suma (d+2*y)) hpar.le (by
    intro x hx
    rw [eu x hx,ev x hx]
    refine ((cr.comp (by fun_prop) ?_).mul (cc.mono ?_)).mul (cs.comp (by fun_prop) ?_)
    all_goals
      intro y hy
      simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
      constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2])
  refine regIgual (partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraMas hm) hr ?_
    (by decide : (0:ℤ) < 1) (fronteraY hm) hc ?_
    (by decide : (0:ℤ) < 2) (fronteraDoble hm) hs ?_ hg (cartaResta p P)) fun x hx => by
      rw [he x hx,eu x hx,ev x hx]; rfl
  all_goals
    intro x hx y hy
    rw [eu x hx,ev x hx] at hy
    simp only [mem_Icc,max_le_iff,le_min_iff,Int.cast_zero,Int.cast_one,Int.cast_ofNat] at hy ⊢
    constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]

theorem ga_suma (hm : 0 < m) (hr : Campo m p 0 1 P.fila) (hc : Campo m p 0 1 P.columna)
    (hd : Campo m p (-1) 1 P.resta) : Campo (12*m) (p+1) 0 2 (ga_intSuma P) := by
  intro a b ha hab hb hl
  have h0 := (ejePar m a b).ini
  have h1 := (ejePar m a b).fin
  have hr' : Rayo m (fun x => x-1) := by
    simpa [sub_eq_add_neg] using rayoUnidad (m := m) 1 (-1) (by decide) (by decide)
  have hs' : Rayo m (fun x => x) := by
    simpa using rayoUnidad (m := m) 1 0 (by decide) (by decide)
  obtain ⟨u,hu,eu⟩ := rayoMax hm hl h0 hr'
  obtain ⟨v,hv,ev⟩ := rayoMin hm hl h1 hs'
  have cr := ga_continua hm hr
  have cc := ga_continua hm hc
  have cd := ga_continua hm hd
  norm_num only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat] at ha hb cr cc cd
  have hpar : Par m a b u v := by
    refine ⟨hu,hv,?_⟩
    intro x hx
    rw [eu x hx,ev x hx]
    apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
  obtain ⟨G,hg,he⟩ := ga_tramo (F := fun q y => P.fila (q-y) * P.columna y * P.resta (q-2*y)) hpar.le (by
    intro x hx
    rw [eu x hx,ev x hx]
    refine ((cr.comp (by fun_prop) ?_).mul (cc.mono ?_)).mul (cd.comp (by fun_prop) ?_)
    all_goals
      intro y hy
      simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
      constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2])
  refine regIgual (partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraMenos hm) hr ?_
    (by decide : (0:ℤ) < 1) (fronteraY hm) hc ?_
    (by decide : (-1:ℤ) < 1) (fronteraInversa hm) hd ?_ hg (cartaSuma p P)) fun x hx => by
      rw [he x hx,eu x hx,ev x hx]; rfl
  all_goals
    intro x hx y hy
    rw [eu x hx,ev x hx] at hy
    simp only [mem_Icc,max_le_iff,le_min_iff,Int.cast_zero,Int.cast_one,Int.cast_neg] at hy ⊢
    constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]

end
end ReinasMalla
#print axioms ReinasMalla.ga_fila
#print axioms ReinasMalla.ga_columna
#print axioms ReinasMalla.ga_resta
#print axioms ReinasMalla.ga_suma
