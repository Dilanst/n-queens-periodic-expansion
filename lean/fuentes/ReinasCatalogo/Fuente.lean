import ReinasCatalogo.Piernas

/-! Una ley compleja de supervivencia por etiqueta original. -/
namespace ReinasCatalogo.Masa
open ReinasFisica.Coordenadas ReinasEtiquetas Finset Metric
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

abbrev Lado (s : ℕ) := Fin s ⊕ Fin s

variable {s : ℕ} {c : ℝ}

def viva (x : E s) : Lado s → ℂ :=
  Sum.elim (fun i => 1-eje Prod.fst x i) (fun i => 1-eje Prod.snd x i)

theorem sumaEje (x : E s) (f : Sit s → Fin s) :
    (∑ i, (1-eje f x i)) = Integral.tam x := by
  rw [sum_sub_distrib,igual,Integral.tam]
  simp

theorem masaTotal (x : E s) : ∑ i, viva x i = 2 * Integral.tam x := by
  rw [Fintype.sum_sum_type, two_mul]
  exact congrArg₂ (· + ·) (sumaEje x Prod.fst) (sumaEje x Prod.snd)

theorem masaEje (x : E s) (f : Sit s → Fin s) :
    (∑ i, ‖1-eje f x i‖) ≤ s + ‖x‖ := by
  calc
    _ ≤ ∑ i, (‖(1:ℂ)‖ + ‖eje f x i‖) := sum_le_sum fun _ _ => norm_sub_le _ _
    _ ≤ _ := by
      simp only [sum_add_distrib,norm_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (variacion f x)

theorem mayorante (hc : c ≤ 1/2) (x : E s) (hx : x ∈ ball (0:E s) (c*s)) :
    ∑ i, ‖viva x i‖ ≤ 3*s := by
  rw [Fintype.sum_sum_type]
  apply (add_le_add (masaEje x Prod.fst) (masaEje x Prod.snd)).trans
  rw [mem_ball_zero_iff] at hx
  nlinarith [Nat.cast_nonneg (α:=ℝ) s]

theorem coordenadaEje (f : Sit s → Fin s) (i : Fin s) (x : E s) :
    AnalyticAt ℂ (fun z => 1-eje f z i) x := by
  apply analyticAt_const.fun_sub
  unfold eje
  apply Finset.analyticAt_sum
  intro e _
  by_cases h : f e = i
  · simp only [if_pos h]; exact coordenada x e
  · simp only [if_neg h]; exact analyticAt_const

theorem regular (i : Lado s) (x : E s) :
    AnalyticAt ℂ (fun z => viva z i) x := by
  cases i with
  | inl i => exact coordenadaEje Prod.fst i x
  | inr i => exact coordenadaEje Prod.snd i x

theorem valor (f : Sit s → Fin s) (U : Finset (Sit s)) (h : Set.InjOn f (U : Set (Sit s))) (i : Fin s) :
    1-eje f (borra U) i = if i ∈ U.image f then (0:ℂ) else 1 := by
  have h₁ : eje f (borra U) i = ∑ j ∈ U.image f, if j = i then (1:ℂ) else 0 := by
    rw [sum_image h,← extraccion U (fun e => if f e = i then 1 else 0)]
    unfold eje
    simp [mul_ite]
  rw [h₁]
  by_cases hi : i ∈ U.image f <;> simp [hi]

end
end ReinasCatalogo.Masa

namespace ReinasCatalogo.Piernas
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2200

variable {R R' ι : Type} [CommRing R] [Algebra ℂ R]
    [CommRing R'] [Algebra ℂ R'] [Fintype ι] {d : ℕ}

theorem mapaWick (g : R →ₐ[ℂ] R') (F : Fin d → Fin d → R) (p : ℕ)
    (u : Finset (Fin d)) :
    g (wick F p u) = wick (fun i j => g (F i j)) p u := by
  induction p generalizing u with
  | zero => simp [wick]
  | succ p ih =>
    rw [wick,wick]
    split
    · simp only [map_sum,map_mul,ih]
    · exact map_zero g

theorem mapaS (g : R →ₐ[ℂ] R') (w : ι → R) (K : ι → ι → R) (D : R) (q : ℕ) :
    g (S w K D q) = S (fun i => g (w i)) (fun i j => g (K i j)) (g D) q := by
  simp only [S,V,junta,vertice,map_mul,map_add,map_one,map_sum,map_prod,g.commutes,mapaWick]

end
end ReinasCatalogo.Piernas

namespace ReinasCatalogo.Piernas
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400

variable {X R ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedCommRing R] [NormedAlgebra ℂ R] [Fintype ι] {d : ℕ} {x : X}

theorem regularWick (F : X → Fin d → Fin d → R)
    (h : ∀ i j, AnalyticAt ℂ (fun z => F z i j) x)
    (p : ℕ) (u : Finset (Fin d)) :
    AnalyticAt ℂ (fun z => wick (F z) p u) x := by
  induction p generalizing u with
  | zero => simpa only [wick] using (analyticAt_const (𝕜:=ℂ) (v:=(1:R)) (x:=x))
  | succ p ih =>
    by_cases hu : u.Nonempty
    · simp only [wick,dif_pos hu]
      apply Finset.analyticAt_sum
      intro j _
      exact (h _ _).mul (ih _)
    · simp only [wick,dif_neg hu]
      exact analyticAt_const

theorem regularS {w : X → ι → R} {K : X → ι → ι → R} {D : X → R}
    (hw : ∀ i, AnalyticAt ℂ (fun z => w z i) x)
    (hK : ∀ i j, AnalyticAt ℂ (fun z => K z i j) x)
    (hD : AnalyticAt ℂ D x) (q : ℕ) :
    AnalyticAt ℂ (fun z => S (w z) (K z) (D z) q) x := by
  unfold S
  apply AnalyticAt.fun_mul hD
  apply AnalyticAt.fun_add analyticAt_const
  apply Finset.analyticAt_sum
  intro i _
  apply Finset.analyticAt_sum
  intro j _
  unfold V
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_sum
  intro c _
  unfold junta
  apply Finset.analyticAt_sum
  intro f _
  apply AnalyticAt.fun_mul
  · unfold vertice
    apply Finset.analyticAt_prod
    intro a _
    exact (hw _).mul analyticAt_const
  · apply regularWick
    exact fun _ _ => hK _ _

end
end ReinasCatalogo.Piernas

namespace ReinasCatalogo.Fuente
open ReinasFisica.Coordenadas ReinasEtiquetas ReinasEtiquetas.Integral
open ReinasCatalogo.Masa Metric
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2200

variable {s q : ℕ} {b a c L C R : ℝ}

/-- Datos de entradas del resolvente y del determinante. No incluyen
sumas de emparejamientos ni cotas por número de vértices o por exceso. -/
structure Datos (s : ℕ) (b a c L C R : ℝ) where
  det : E s → ℂ → ℂ
  K : E s → ℂ → Lado s → Lado s → ℂ
  W : E s → ℂ
  DB : E s → Banda b a
  KB : E s → Lado s → Lado s → Banda b a
  det1 : ∀ x ∈ ball (0:E s) (c*s), det x 1 = Complex.exp (W x)
  limite : ∀ x ∈ ball (0:E s) (c*s), ‖W x‖ ≤ L
  logDet : AnalyticOnNhd ℂ W (ball 0 (c*s))
  evaluacionD : ∀ x ∈ ball (0:E s) (c*s), ∀ y : ↥(Set.Icc b a), DB x y = det x y.val
  evaluacionK : ∀ x ∈ ball (0:E s) (c*s), ∀ i j, ∀ y : ↥(Set.Icc b a), KB x i j y = K x y.val i j
  reglaD : AnalyticOnNhd ℂ DB (ball 0 (c*s))
  reglaK : ∀ i j, AnalyticOnNhd ℂ (fun x => KB x i j) (ball 0 (c*s))
  enD : ∀ x ∈ ball (0:E s) (c*s), AnalyticOnNhd ℂ (det x) (closedBall 0 R)
  enK : ∀ x ∈ ball (0:E s) (c*s), ∀ i j,
    AnalyticOnNhd ℂ (fun z => K x z i j) (closedBall 0 R)
  precioD : ∀ x ∈ ball (0:E s) (c*s), ∀ y ∈ closedBall (0:ℂ) R, ‖det x y‖ ≤ Real.exp L
  precioK : ∀ x ∈ ball (0:E s) (c*s), ∀ y ∈ closedBall (0:ℂ) R,
    ∀ i j, ‖K x y i j‖ ≤ C/s

variable (P : Datos s b a c L C R)

def pol (q : ℕ) (x : E s) (y : ℂ) :=
  Piernas.S (viva x) (P.K x y) (P.det x y) q

def banda (q : ℕ) (x : E s) : Banda b a :=
  Piernas.S (fun i => algebraMap ℂ (Banda b a) (viva x i)) (P.KB x) (P.DB x) q

theorem evalua (q : ℕ) {x : E s} (hx : x ∈ ball (0:E s) (c*s)) (y : ↥(Set.Icc b a)) :
    banda P q x y = pol P q x y.val := by
  let g := ContinuousMap.evalAlgHom ℂ ℂ y
  have h₁ : (fun i => g (algebraMap ℂ (Banda b a) (viva x i))) = viva x := by
    funext i; rfl
  have h₂ : (fun i j => g (P.KB x i j)) = P.K x y.val := by
    funext i j; exact P.evaluacionK x hx i j y
  change g (banda P q x) = _
  unfold banda pol
  rw [Piernas.mapaS,h₁,h₂, show g (P.DB x) = P.det x y.val from P.evaluacionD x hx y]

theorem tabla (hc : c ≤ 1/2) (hC : 0 ≤ C) (hR : 1 < R) (q : ℕ) :
    Comun.Tabla s q b a c L (24*C) R (pol P q) P.W (banda P q) := by
  refine ⟨?_, fun _ hx => evalua P q hx, P.logDet,P.limite,?_,?_,?_⟩
  · intro x hx
    unfold banda
    apply Piernas.regularS
    · intro i
      simp only [Algebra.algebraMap_eq_smul_one]
      exact (regular i x).fun_smul analyticAt_const
    · exact fun i j => P.reglaK i j x hx
    · exact P.reglaD x hx
  · intro x hx y hy
    exact (Piernas.regularS (w:=fun _ => viva x) (K:=P.K x)
      (fun _ => analyticAt_const) (fun i j => P.enK x hx i j y hy)
      (P.enD x hx y hy) q).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [← P.det1 x hx,show 24*C = 8*3*C by ring]
    exact Piernas.acopla _ _ _ _ _ (by norm_num) hC (mayorante hc x hx)
      (P.precioK x hx 1 (by simpa using hR.le))
  · intro x hx y hy
    have h : y ∈ closedBall (0:ℂ) R := by simpa using hy.le
    refine ⟨P.det x y,P.precioD x hx y h,?_⟩
    rw [show 24*C = 8*3*C by ring]
    exact Piernas.acopla _ _ _ _ _ (by norm_num) hC (mayorante hc x hx) (P.precioK x hx y h)

theorem carta (h : Comun.Datos s q b a c L (24*C) R) (hC : 0 ≤ C) :
    ReinasFisica.Gamma.Carta (Comun.H b a (pol P q)) P.W (c*s) L :=
  Comun.construye h (tabla P h.cin hC (h.der.trans h.radio) q)

end
end ReinasCatalogo.Fuente



/-! La cola de exceso al variar el corte. Las patas de un mismo nudo
usan una entrada diagonal cuyo orden de anulación es al menos dos. -/
namespace ReinasCatalogo.Corte
open ReinasInserta ReinasCatalogo.Piernas Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2200

variable {F G : ℂ → ℂ} {j k : ℕ}

theorem constante (z : ℂ) : DivisibleOrigen 0 (fun _ => z) :=
  ⟨_, differentiableAt_const z, Eventually.of_forall fun _ => by simp⟩

theorem nulo (j : ℕ) : DivisibleOrigen j (fun _ => 0) :=
  ⟨_, differentiableAt_const (0:ℂ), Eventually.of_forall fun _ => by simp⟩

theorem baja (h : j ≤ k) (f : DivisibleOrigen k F) : DivisibleOrigen j F := by
  obtain ⟨a,ha,hf⟩ := f
  refine ⟨fun z => z^(k-j)*a z, (differentiableAt_id.pow _).mul ha, ?_⟩
  filter_upwards [hf] with z hz
  rw [hz,←mul_assoc,←pow_add,Nat.add_sub_of_le h]

theorem producto (f : DivisibleOrigen j F) (g : DivisibleOrigen k G) :
    DivisibleOrigen (j+k) (fun z => F z * G z) := by
  obtain ⟨a,ha,hf⟩ := f
  obtain ⟨b,hb,hg⟩ := g
  refine ⟨fun z => a z * b z, ha.mul hb, ?_⟩
  filter_upwards [hf,hg] with z hz ht
  rw [hz,ht,pow_add];ring

theorem suma (f : DivisibleOrigen j F) (g : DivisibleOrigen j G) :
    DivisibleOrigen j (fun z => F z + G z) := by
  obtain ⟨a,ha,hf⟩ := f
  obtain ⟨b,hb,hg⟩ := g
  refine ⟨fun z => a z + b z, ha.add hb, ?_⟩
  filter_upwards [hf,hg] with z hz ht
  rw [hz,ht,mul_add]

theorem agrega {α : Type} {f : α → ℂ → ℂ} (s : Finset α)
    (h : ∀ i ∈ s, DivisibleOrigen j (f i)) :
    DivisibleOrigen j (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact nulo _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact suma (h i (mem_insert_self _ _)) (ih fun a ha => h a (mem_insert_of_mem ha))

theorem porConstante (c : ℂ) (h : DivisibleOrigen j F) :
    DivisibleOrigen j (fun z => c * F z) := by
  simpa only [zero_add] using producto (constante c) h

theorem porPatas {d : ℕ} (M : ℂ → Fin d → Fin d → ℂ)
    (h : ∀ i l, DivisibleOrigen j (fun z => M z i l))
    (p : ℕ) (u : Finset (Fin d)) :
    DivisibleOrigen (p*j) (fun z => wick (M z) p u) := by
  induction p generalizing u with
  | zero => simp only [Nat.zero_mul,wick]; exact constante 1
  | succ p ih =>
    by_cases hu : u.Nonempty
    · simp only [wick,dif_pos hu,Nat.succ_mul]
      rw [Nat.add_comm]
      apply agrega
      intro l _
      exact producto (h _ _) (ih _)
    · simp only [wick,dif_neg hu]
      exact nulo _

variable {ι : Type} [Fintype ι] {K : ℂ → ι → ι → ℂ} {D : ℂ → ℂ}

theorem exceso (w : ι → ℂ) (hK : ∀ i j, DivisibleOrigen 1 (fun z => K z i j))
    (hL : ∀ i, DivisibleOrigen 2 (fun z => K z i i)) {v : ℕ} (hv : 1 ≤ v) (l : ℕ) :
    DivisibleOrigen (l+2) (fun z => V w (K z) l v) := by
  unfold V
  apply porConstante
  apply agrega
  intro c hc
  unfold junta
  apply agrega
  intro f _
  apply porConstante
  by_cases h : v = 1
  · have hh := (mem_filter.mp hc).2.1
    apply baja (show l+2 ≤ (v+l)*2 by omega)
    apply porPatas
    intro i t
    have he : c.index t = c.index i := by
      apply Fin.ext
      have h1 := (c.index t).isLt
      have h2 := (c.index i).isLt
      omega
    rw [he]
    exact hL _
  · apply baja (show l+2 ≤ (v+l)*1 by omega)
    apply porPatas
    exact fun _ _ => hK _ _

theorem paso (w : ι → ℂ) (hK : ∀ i j, DivisibleOrigen 1 (fun z => K z i j))
    (hL : ∀ i, DivisibleOrigen 2 (fun z => K z i i)) (hD : DifferentiableAt ℂ D 0)
    (q : ℕ) : DivisibleOrigen (q+3) (fun z => S w (K z) (D z) (q+1) - S w (K z) (D z) q) := by
  have h : DivisibleOrigen 0 D := ⟨D,hD,Eventually.of_forall fun z => by simp⟩
  have he (z : ℂ) : S w (K z) (D z) (q+1) - S w (K z) (D z) q =
      D z * ∑ v ∈ range (2*(q+1)), V w (K z) (q+1) (v+1) := by
    unfold S
    rw [sum_range_succ]
    ring
  simp_rw [he]
  have h' : DivisibleOrigen (q+3) (fun z =>
      ∑ v ∈ range (2*(q+1)), V w (K z) (q+1) (v+1)) := by
    apply agrega
    intro v _
    exact exceso w hK hL (by omega : 1 ≤ v+1) (q+1)
  simpa only [zero_add] using producto h h'

theorem cola (w : ι → ℂ) (hK : ∀ i j, DivisibleOrigen 1 (fun z => K z i j))
    (hL : ∀ i, DivisibleOrigen 2 (fun z => K z i i)) (hD : DifferentiableAt ℂ D 0)
    {q r : ℕ} (hr : q ≤ r) :
    DivisibleOrigen (q+3) (fun z => S w (K z) (D z) r - S w (K z) (D z) q) := by
  induction r,hr using Nat.le_induction with
  | base => simp only [sub_self];exact nulo _
  | succ r hr ih =>
    have h := suma (baja (Nat.add_le_add_right hr 3) (paso w hK hL hD r)) ih
    simpa only [sub_add_sub_cancel] using h

/-- El control por exceso se usa después de la identidad de coeficientes
a un corte más largo. Para pasar al corte común no se estima un cociente. -/
theorem transfiere (w : ι → ℂ) (hK : ∀ i j, DivisibleOrigen 1 (fun z => K z i j))
    (hL : ∀ i, DivisibleOrigen 2 (fun z => K z i i)) (hD : DifferentiableAt ℂ D 0)
    {q r : ℕ} (hr : q ≤ r)
    (h : DivisibleOrigen q (fun z => F z - S w (K z) (D z) r)) :
    DivisibleOrigen q (fun z => F z - S w (K z) (D z) q) := by
  have he := suma h (baja (show q ≤ q+3 by omega) (cola w hK hL hD hr))
  simpa only [sub_add_sub_cancel] using he

end
end ReinasCatalogo.Corte

