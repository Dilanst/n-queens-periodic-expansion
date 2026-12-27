import ReinasRefina.MarcosFisicos
import Mathlib.Data.Finsupp.Order

namespace ReinasRefina.Marcos
open Finset MeasureTheory ReinasDoble.Borde ReinasDiscos.Ancla ReinasComponentes.Llegada
open MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {Ω : Type*}
  {u : Ω → Fin s → ℂ} {A B : Marco D}

abbrev Eje (s : ℕ) := Fin s ⊕ Fin s
abbrev Pol (s : ℕ) := MvPolynomial (Eje s) ℂ

def lectura (D : Fin s → Fin s → ℝ) (u : Ω → Fin s → ℂ) (p : Pol s) : Prueba s Ω :=
  fun x θ => eval (Sum.elim (amplitud D u x θ) (amplitud D (inversa u) x θ)) p

def rengl (A : Marco D) (v : ℂ) (i : Fin s) : Pol s :=
  1 + ∑ k : Fin s, C (v * A.U i k) * X (Sum.inl k)

def col (B : Marco D) (v : ℂ) (j : Fin s) : Pol s :=
  1 + ∑ k : Fin s, C (v * B.U j k) * X (Sum.inr k)

def rect (A B : Marco D) (v : ℂ) (S T : Finset (Fin s)) : Pol s :=
  (∏ i ∈ S, rengl A v i) * ∏ j ∈ T, col B v j

theorem recuperaBloque (A B : Marco D) (u : Ω → Fin s → ℂ) (v : ℂ)
    (S T : Finset (Fin s)) : lectura D u (rect A B v S T) = bloque A B u v S T := by
  funext x θ
  simp only [lectura,rect,bloque,rengl,col,campo,map_mul,map_prod,map_add,map_one,
    map_sum,eval_C,eval_X,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]

theorem recuperaInserta (D : Fin s → Fin s → ℝ) (u : Ω → Fin s → ℂ)
    (p : Pol s) (k : Fin s) :
    lectura D u (X (Sum.inl k)*p) = inserta D u k (lectura D u p) := by
  funext x θ
  simp only [lectura,inserta,map_mul,eval_X,Sum.elim_inl]

theorem derivadaProd (p : Fin s → Pol s) (T : Finset (Fin s)) (k : Fin s) :
    pderiv (Sum.inr k) (∏ j ∈ T, p j) =
      ∑ j ∈ T, pderiv (Sum.inr k) (p j) * ∏ i ∈ T.erase j, p i := by
  induction T using Finset.induction_on with
  | empty => rw [prod_empty,pderiv_one,sum_empty]
  | @insert j T hj ih =>
    rw [prod_insert hj,pderiv_mul,ih,sum_insert hj,erase_insert hj,mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    have hj' : j ∉ T.erase i := fun h => hj (mem_erase.mp h).2
    rw [erase_insert_of_ne hji,prod_insert hj']
    ring

theorem derivadaRenglon (A : Marco D) (v : ℂ) (i k : Fin s) :
    pderiv (Sum.inr k) (rengl A v i) = 0 := by
  rw [rengl,map_add,pderiv_one,map_sum,zero_add]
  refine sum_eq_zero fun j _ => ?_
  have h : (Sum.inl j : Eje s) ≠ Sum.inr k := by simp
  rw [pderiv_C_mul,pderiv_X_of_ne h,mul_zero]

theorem derivadaCol (B : Marco D) (v : ℂ) (j k : Fin s) :
    pderiv (Sum.inr k) (col B v j) = C (v * B.U j k) := by
  rw [col,map_add,pderiv_one,map_sum,zero_add,sum_eq_single_of_mem k (mem_univ _)]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro i _ hi
    have h : (Sum.inr i : Eje s) ≠ Sum.inr k := by simpa using hi
    rw [pderiv_C_mul,pderiv_X_of_ne h,mul_zero]

theorem derivadaRect (A B : Marco D) (v : ℂ) (S T : Finset (Fin s)) (k : Fin s) :
    pderiv (Sum.inr k) (rect A B v S T) =
      ∑ j ∈ T, C (v * B.U j k) * rect A B v S (T.erase j) := by
  unfold rect
  rw [pderiv_mul,derivadaProd,derivadaProd]
  simp only [derivadaRenglon,derivadaCol,zero_mul,sum_const_zero,zero_add,mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

def momento (D : Fin s → Fin s → ℝ) (μ : Measure Ω) (u : Ω → Fin s → ℂ) (p : Pol s) :=
  media μ (lectura D u p)

/-- Sólo quedan momentos de los radios y las fases. No aparecen filas,
    columnas, marcos, máscaras ni parámetros de deformación. -/
def Momentos (D : Fin s → Fin s → ℝ) (μ : Measure Ω) (u : Ω → Fin s → ℂ) : Prop :=
  ∀ (d : Eje s →₀ ℕ) (c : ℂ), regular μ (lectura D u (monomial d c)) ∧
    ∀ k : Fin s,
      momento D μ u (monomial (Finsupp.single (Sum.inl k) 1 + d) c) =
        (sigma D k:ℂ) * momento D μ u
          (monomial (d - Finsupp.single (Sum.inr k) 1) (c * d (Sum.inr k)))

theorem exteriorSuma {p q : Pol s}
    (hp : regular μ (lectura D u p)) (hq : regular μ (lectura D u q)) :
    exterior μ (lectura D u (p+q)) = fun x =>
      exterior μ (lectura D u p) x + exterior μ (lectura D u q) x := by
  funext x
  have he : lectura D u (p+q) x = fun θ => lectura D u p x θ + lectura D u q x θ := by
    funext θ
    simp only [lectura,map_add]
  unfold exterior
  rw [he,integral_add (hp.1 x) (hq.1 x),mul_add]

theorem regularPol (h : Momentos D μ u) (p : Pol s) : regular μ (lectura D u p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c => exact (h d c).1
  | add p q hp hq =>
    constructor
    · intro x
      have he : lectura D u (p+q) x = fun θ => lectura D u p x θ + lectura D u q x θ := by
        funext θ
        simp only [lectura,map_add]
      rw [he]
      exact (hp.1 x).add (hq.1 x)
    · rw [exteriorSuma hp hq]
      exact hp.2.add hq.2

theorem momentoSuma (h : Momentos D μ u) (p q : Pol s) :
    momento D μ u (p+q) = momento D μ u p + momento D μ u q := by
  have hp := regularPol h p
  have hq := regularPol h q
  unfold momento media
  rw [exteriorSuma hp hq,integral_add hp.2 hq.2]

theorem momentoEscalar (D : Fin s → Fin s → ℝ) (μ : Measure Ω)
    (u : Ω → Fin s → ℂ) (c : ℂ) (p : Pol s) :
    momento D μ u (C c * p) = c * momento D μ u p := by
  unfold momento media exterior
  conv_rhs => rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [lectura,map_mul,eval_C,integral_const_mul]
  ring

theorem momentoFinito (h : Momentos D μ u) (T : Finset (Fin s)) (p : Fin s → Pol s) :
    momento D μ u (∑ j ∈ T, p j) = ∑ j ∈ T, momento D μ u (p j) := by
  induction T using Finset.induction_on with
  | empty => simp [momento,media,exterior,lectura]
  | @insert j T hj ih => rw [sum_insert hj,sum_insert hj,momentoSuma h,ih]

theorem derivaMomento (h : Momentos D μ u) (p : Pol s) (k : Fin s) :
    momento D μ u (X (Sum.inl k) * p) =
      (sigma D k:ℂ) * momento D μ u (pderiv (Sum.inr k) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X,monomial_mul,one_mul,pderiv_monomial]
    exact (h d c).2 k
  | add p q hp hq =>
    rw [mul_add,momentoSuma h,hp,hq,map_add,momentoSuma h,mul_add]

theorem porPartes (h : Momentos D μ u) (A B : Marco D) : PorPartes μ A B u := by
  intro v S T
  have he := recuperaBloque A B u v S T
  refine ⟨by rw [← he]; exact regularPol h _,fun k => ⟨?_,?_⟩⟩
  · rw [← he,← recuperaInserta]
    exact regularPol h _
  · have hw := derivaMomento h (rect A B v S T) k
    rw [derivadaRect,momentoFinito h] at hw
    simp_rw [momentoEscalar] at hw
    simp only [momento,recuperaInserta,recuperaBloque] at hw
    exact hw

theorem camposDeMomentos [IsProbabilityMeasure μ] (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hu : ∀ θ j, ‖u θ j‖ = 1)
    (h : Momentos D μ u) (h' : Momentos D μ (inversa u)) : Nonempty (Campos D μ) :=
  camposFisicos hf hc hu (fun A B => ⟨porPartes h A B,porPartes h' B A⟩)

/-- En una coordenada la fase mata los exponentes distintos. Cuando
    coinciden, el radio cuadrático aporta el factorial. -/
def diagonalModo (a : ℝ) (m n : ℕ) :=
  if m = n then (a:ℂ)^m * (m.factorial:ℂ) else 0

def diagonal (D : Fin s → Fin s → ℝ) (d : Eje s →₀ ℕ) : ℂ :=
  ∏ j, diagonalModo (sigma D j) (d (Sum.inl j)) (d (Sum.inr j))

theorem desplazaModo (a : ℝ) (m n : ℕ) :
    diagonalModo a (m+1) n = (a:ℂ) * (n:ℂ) * diagonalModo a m (n-1) := by
  cases n with
  | zero => simp [diagonalModo]
  | succ n =>
    by_cases h : m = n
    · subst n
      simp only [diagonalModo,if_true,Nat.succ_sub_one,Nat.factorial_succ,pow_succ,
        Nat.cast_mul]
      ring
    · simp [diagonalModo,h]

theorem desplaza (D : Fin s → Fin s → ℝ) (d : Eje s →₀ ℕ) (k : Fin s) :
    diagonal D (Finsupp.single (Sum.inl k) 1 + d) =
      (sigma D k:ℂ) * (d (Sum.inr k):ℂ) *
        diagonal D (d - Finsupp.single (Sum.inr k) 1) := by
  let f (n : Eje s →₀ ℕ) (j : Fin s) :=
    diagonalModo (sigma D j) (n (Sum.inl j)) (n (Sum.inr j))
  let p := Finsupp.single (Sum.inl k) 1 + d
  let q := d - Finsupp.single (Sum.inr k) 1
  have hk : f p k = (sigma D k:ℂ) * (d (Sum.inr k):ℂ) * f q k := by
    simpa [f,p,q,Finsupp.single_apply,Finsupp.tsub_apply,Nat.add_comm] using
      desplazaModo (sigma D k) (d (Sum.inl k)) (d (Sum.inr k))
  have ht : ∏ j ∈ univ.erase k, f p j = ∏ j ∈ univ.erase k, f q j := by
    refine prod_congr rfl fun j hj => ?_
    have hjk : k ≠ j := (mem_erase.mp hj).1.symm
    simp [f,p,q,Finsupp.single_apply,Finsupp.tsub_apply,hjk]
  change (∏ j, f p j) = _ * (∏ j, f q j)
  rw [← mul_prod_erase univ (f p) (mem_univ k),← mul_prod_erase univ (f q) (mem_univ k),
    hk,ht,mul_assoc]

def LeyRadial (D : Fin s → Fin s → ℝ) (μ : Measure Ω) (u : Ω → Fin s → ℂ) : Prop :=
  ∀ (d : Eje s →₀ ℕ) (c : ℂ), regular μ (lectura D u (monomial d c)) ∧
    momento D μ u (monomial d c) = c * diagonal D d

theorem momentosDeLey (h : LeyRadial D μ u) : Momentos D μ u := by
  intro d c
  refine ⟨(h d c).1,fun k => ?_⟩
  rw [(h _ _).2,(h _ _).2,desplaza]
  ring

theorem crecimientoFisico [IsProbabilityMeasure μ] {L ρ R : ℝ}
    (hd : Clase D L ρ) (hr : 0 ≤ R) (hg : R*ρ < 1)
    (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hu : ∀ θ j, ‖u θ j‖ = 1)
    (h : LeyRadial D μ u) (h' : LeyRadial D μ (inversa u))
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    (∫ t : ℝ in Set.Ioi 0, ‖integrando D z t‖) ≤ Real.exp (coste L ρ R * Real.sqrt s) := by
  obtain ⟨f⟩ := camposDeMomentos hf hc hu (momentosDeLey h) (momentosDeLey h')
  exact crecimientoGamma hd hr hg f z hz

end
end ReinasRefina.Marcos
