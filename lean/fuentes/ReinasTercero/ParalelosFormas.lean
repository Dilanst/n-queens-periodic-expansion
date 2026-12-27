import ReinasTercero.Regular

/-!
# Desplazamientos paralelos, 1: formas enteras cercanas

Independencia de una familia finita de formas por un menor no nulo, dependencia de una forma respecto de otras
dos, y dos hechos: un paso paralelo a dos formas cercanas lo es a las que dependen de ellas si n es grande, y
los puntos de una caja con r formas cercanas independientes son O(n^(d-r)).
-/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-! ## 1. Independencia y dependencia -/

/-- Las direcciones de las r formas tienen un menor no nulo. -/
def pa_Indep {r : ℕ} (F : Fin r → Cara V) : Prop :=
  ∃ v : Fin r → V, (Matrix.of fun i j => (F i).c (v j)).det ≠ 0

/-- La dirección de H es combinación racional de las de F y G. -/
def pa_Dep (F G H : Cara V) : Prop :=
  ∃ α β m : ℤ, m ≠ 0 ∧ ∀ v, α*F.c v + β*G.c v + m*H.c v = 0

theorem pa_indepUna {F : Cara V} (h : F.c ≠ 0) : pa_Indep ![F] := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h
  exact ⟨fun _ => v,by simpa [Matrix.det_unique] using hv⟩

theorem pa_indepDos {F G : Cara V} (h : Libres F G) : pa_Indep ![F,G] := by
  obtain ⟨v,w,h⟩ := h
  refine ⟨![v,w],?_⟩
  rw [Matrix.det_fin_two]
  simpa [sub_ne_zero] using h

/-- Sin menores de orden dos, una forma no nula da la dirección de la otra. -/
theorem pa_depUna {F H : Cara V} (h0 : F.c ≠ 0) (h : ¬ Libres F H) : pa_Dep F F H := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h0
  refine ⟨-H.c v,0,F.c v,hv,fun w => ?_⟩
  have : F.c v * H.c w = F.c w * H.c v := by
    by_contra h'; exact h ⟨v,w,h'⟩
  linarith

/-- Sin menores de orden tres, dos formas libres dan la dirección de la tercera. -/
theorem pa_depDos {F G H : Cara V} (h0 : Libres F G) (h : ¬ pa_Indep ![F,G,H]) : pa_Dep F G H := by
  obtain ⟨v,w,hm⟩ := h0
  refine ⟨G.c v*H.c w - G.c w*H.c v,-(F.c v*H.c w - F.c w*H.c v),F.c v*G.c w - F.c w*G.c v,
    sub_ne_zero.mpr hm,fun u => ?_⟩
  have : (Matrix.of fun i j => (![F,G,H] i).c (![v,w,u] j)).det = 0 := by
    by_contra h'; exact h ⟨_,h'⟩
  rw [Matrix.det_fin_three] at this
  simp at this
  linear_combination this

/-! ## 2. Consecuencias de la dependencia -/

theorem pa_enMas (F : Cara V) (n i : ℕ) (x s : V → ℤ) :
    F.en (n+i) (fun v => x v + s v) = F.en n x + ∑ v, F.c v*s v + F.a*i := by
  unfold Cara.en afin
  simp only [mul_add,sum_add_distrib]
  push_cast; ring

/-- Al dar un paso, la forma cambia en `sube`. -/
theorem pa_enPaso (F : Cara V) (n : ℕ) (x s : V → ℤ) :
    F.en (n+2) (fun v => x v + s v) = F.en n x + F.sube s := by
  rw [pa_enMas]; unfold Cara.sube; push_cast; ring

theorem pa_combina {F G H : Cara V} {α β m : ℤ} (h : ∀ v, α*F.c v + β*G.c v + m*H.c v = 0) (n : ℕ)
    (x : V → ℤ) : α*F.en n x + β*G.en n x + m*H.en n x =
      (α*F.a + β*G.a + m*H.a)*n + (α*F.b + β*G.b + m*H.b) := by
  have : ∑ v, (α*F.c v + β*G.c v + m*H.c v)*x v = 0 := sum_eq_zero fun v _ => by rw [h v,zero_mul]
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at this
  unfold Cara.en afin
  linear_combination this

theorem pa_combinaSube {F G H : Cara V} {α β m : ℤ} (h : ∀ v, α*F.c v + β*G.c v + m*H.c v = 0)
    (s : V → ℤ) : α*F.sube s + β*G.sube s + m*H.sube s = 2*(α*F.a + β*G.a + m*H.a) := by
  have : ∑ v, (α*F.c v + β*G.c v + m*H.c v)*s v = 0 := sum_eq_zero fun v _ => by rw [h v,zero_mul]
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at this
  unfold Cara.sube
  linear_combination this

/-- En un mismo tablero, el valor de H sólo depende de los de F y G. -/
theorem pa_depValor {F G H : Cara V} (h : pa_Dep F G H) {n : ℕ} {x y : V → ℤ} (hF : F.en n x = F.en n y)
    (hG : G.en n x = G.en n y) : H.en n x = H.en n y := by
  obtain ⟨α,β,m,hm,h⟩ := h
  have h1 := pa_combina h n x
  have h2 := pa_combina h n y
  rw [hF,hG] at h1
  exact mul_left_cancel₀ hm (by linarith)

/-- Si las tres formas están cerca y n es grande, un paso paralelo a F y a G lo es a H. -/
theorem pa_depSube {F G H : Cara V} (h : pa_Dep F G H) (C₀ : ℤ) : ∀ᶠ n : ℕ in Filter.atTop, ∀ x,
    |F.en n x| ≤ C₀ → |G.en n x| ≤ C₀ → |H.en n x| ≤ C₀ →
      ∀ s, F.sube s = 0 → G.sube s = 0 → H.sube s = 0 := by
  obtain ⟨α,β,m,hm,h⟩ := h
  let a := α*F.a + β*G.a + m*H.a
  let b := α*F.b + β*G.b + m*H.b
  let Q := (|α|+|β|+|m|)*C₀ + |b|
  filter_upwards [Filter.eventually_gt_atTop Q.toNat] with n hn x hF hG hH s sF sG
  have hn' : Q < n := by omega
  have h1 : a*n + b = α*F.en n x + β*G.en n x + m*H.en n x := (pa_combina h n x).symm
  have h2 : |a*n + b| ≤ (|α|+|β|+|m|)*C₀ := by
    rw [h1]
    calc _ ≤ |α*F.en n x| + |β*G.en n x| + |m*H.en n x| := abs_add_three _ _ _
      _ ≤ |α| * C₀ + |β| * C₀ + |m| * C₀ := by
          rw [abs_mul,abs_mul,abs_mul]
          gcongr
      _ = _ := by ring
  have ha : a = 0 := by
    by_contra ha
    have h3 : (n:ℤ) ≤ |a*n| := by
      rw [abs_mul,Nat.abs_cast]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs ha)
    have h4 := abs_sub_abs_le_abs_sub (a*n) (-b)
    rw [abs_neg,sub_neg_eq_add] at h4
    simp only [Q] at hn'
    linarith
  have h5 := pa_combinaSube h s
  rw [sF,sG,mul_zero,mul_zero,zero_add,zero_add,show α*F.a + β*G.a + m*H.a = 0 from ha,mul_zero] at h5
  exact (mul_eq_zero.mp h5).resolve_left hm

/-- Lo mismo para todas las formas de una lista a la vez. -/
theorem pa_depLista (L : List (Cara V)) (C₀ : ℤ) : ∃ N : ℕ, ∀ n ≥ N, ∀ F ∈ L, ∀ G ∈ L, ∀ H ∈ L, pa_Dep F G H →
    ∀ x, |F.en n x| ≤ C₀ → |G.en n x| ≤ C₀ → |H.en n x| ≤ C₀ →
      ∀ s, F.sube s = 0 → G.sube s = 0 → H.sube s = 0 := by
  rw [← Filter.eventually_atTop]
  refine (Filter.eventually_all_finite L.finite_toSet).mpr fun F _ => ?_
  refine (Filter.eventually_all_finite L.finite_toSet).mpr fun G _ => ?_
  refine (Filter.eventually_all_finite L.finite_toSet).mpr fun H _ => ?_
  by_cases h : pa_Dep F G H
  · filter_upwards [pa_depSube h C₀] with n hn _ using hn
  · exact Filter.Eventually.of_forall fun n h' => absurd h' h

/-! ## 3. Recuento -/

/-- Con r formas independientes fijas, un punto de la caja lo dan sus otras d - r coordenadas. -/
theorem pa_fibra {r : ℕ} {F : Fin r → Cara V} (hF : pa_Indep F) (K n : ℕ) (u : Fin r → ℤ) :
    r ≤ Fintype.card V ∧
      #{x ∈ cajaT V K n | ∀ i, (F i).en n x = u i} ≤ (2*K*n+1)^(Fintype.card V - r) := by
  obtain ⟨v,hdet⟩ := hF
  have hv : Function.Injective v := fun i j hij => by
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun k => by simp [hij])
  refine ⟨by simpa using Fintype.card_le_of_injective v hv,?_⟩
  let I : Finset V := univ.image v
  have hI : #I = r := by rw [card_image_of_injective _ hv,card_univ,Fintype.card_fin]
  let caja : Finset (V → ℤ) := Fintype.piFinset fun w => if w ∈ I then {0} else Icc (-((K:ℤ)*n)) ((K:ℤ)*n)
  have hc : #caja = (2*K*n+1)^(Fintype.card V - r) := by
    rw [Fintype.card_piFinset]
    have e (w : V) : #(if w ∈ I then {0} else Icc (-((K:ℤ)*n)) ((K:ℤ)*n)) = if w ∈ I then 1 else 2*K*n+1 := by
      split_ifs
      · simp
      · rw [Int.card_Icc]
        have : (K:ℤ)*n + 1 - -((K:ℤ)*n) = ((2*K*n+1:ℕ):ℤ) := by push_cast; ring
        rw [this,Int.toNat_natCast]
    rw [prod_congr rfl fun w _ => e w,prod_ite,prod_const_one,one_mul,prod_const]
    congr 1
    rw [filter_not,card_sdiff (filter_subset _ _),card_univ,filter_mem_eq_inter,univ_inter,hI]
  rw [← hc]
  refine card_le_card_of_injOn (fun x w => if w ∈ I then 0 else x w) (fun x hx => ?_) fun x hx y hy hxy => ?_
  · refine Fintype.mem_piFinset.mpr fun w => ?_
    have := enCajaT.mp (mem_filter.mp (mem_coe.mp hx)).1 w
    dsimp only
    split_ifs
    · simp
    · exact this
  · have hx' := (mem_filter.mp (mem_coe.mp hx)).2
    have hy' := (mem_filter.mp (mem_coe.mp hy)).2
    have fuera (w : V) (hw : w ∉ I) : x w = y w := by
      have := congrFun hxy w
      simpa [hw] using this
    have hz : (fun j => x (v j) - y (v j)) = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun i => ?_)
      have h1 : ∑ w, (F i).c w*(x w - y w) = 0 := by
        have := (hx' i).trans (hy' i).symm
        unfold Cara.en afin at this
        simp only [mul_sub,sum_sub_distrib]
        linarith
      rw [Pi.zero_apply,← h1]
      refine Fintype.sum_of_injective v hv _ _ (fun w hw => ?_) fun j => rfl
      rw [fuera w fun h => hw (by simpa [I] using h),sub_self,mul_zero]
    funext w
    by_cases hw : w ∈ I
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hw
      exact sub_eq_zero.mp (congrFun hz j)
    · exact fuera w hw

/-- En (n, x) hay r formas independientes de la lista a distancia C₀ o menos. -/
def pa_T (r : ℕ) (L : List (Cara V)) (C₀ : ℤ) (n : ℕ) (x : V → ℤ) : Prop :=
  ∃ F : Fin r → Cara V, (∀ i, F i ∈ L) ∧ pa_Indep F ∧ ∀ i, |(F i).en n x| ≤ C₀

theorem pa_recuento (r : ℕ) (L : List (Cara V)) (C₀ : ℤ) (K : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n →
    (#{x ∈ cajaT V K n | pa_T r L C₀ n x} : ℝ) ≤ c*((n:ℝ)^Fintype.card V/(n:ℝ)^r) := by
  let S : Finset ((Fin r → Cara V) × (Fin r → ℤ)) :=
    ((Fintype.piFinset fun _ => L.toFinset).filter pa_Indep) ×ˢ Fintype.piFinset fun _ => Icc (-C₀) C₀
  refine ⟨#S*(2*K+1)^(Fintype.card V - r),by positivity,fun n hn => ?_⟩
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : #{x ∈ cajaT V K n | pa_T r L C₀ n x} ≤ #S*(2*K*n+1)^(Fintype.card V - r) := by
    refine (card_le_card (t := S.biUnion fun p => {x ∈ cajaT V K n | ∀ i, (p.1 i).en n x = p.2 i})
      fun x hx => ?_).trans (card_biUnion_le_card_mul _ _ _ fun p hp => ?_)
    · obtain ⟨hx,F,hF,hi,hc⟩ := mem_filter.mp hx
      refine mem_biUnion.mpr ⟨(F,fun i => (F i).en n x),mem_product.mpr ⟨mem_filter.mpr ⟨?_,hi⟩,?_⟩,
        mem_filter.mpr ⟨hx,fun _ => rfl⟩⟩
      · exact Fintype.mem_piFinset.mpr fun i => List.mem_toFinset.mpr (hF i)
      · exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (hc i))
    · exact (pa_fibra (mem_filter.mp (mem_product.mp hp).1).2 K n p.2).2
  rcases S.eq_empty_or_nonempty with hS | ⟨p,hp⟩
  · rw [hS,card_empty,zero_mul] at h1
    rw [Nat.le_zero.mp h1]; push_cast; positivity
  · have hr := (pa_fibra (mem_filter.mp (mem_product.mp hp).1).2 K n p.2).1
    have h2 : (n:ℝ)^Fintype.card V/(n:ℝ)^r = (n:ℝ)^(Fintype.card V - r) := by
      rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hr]
    rw [h2]
    calc _ ≤ ((#S*(2*K*n+1)^(Fintype.card V - r) : ℕ):ℝ) := by exact_mod_cast h1
      _ = #S*(2*K*n+1)^(Fintype.card V - r) := by push_cast; ring
      _ ≤ #S*((2*K+1)*n)^(Fintype.card V - r) := by gcongr; linarith
      _ = _ := by rw [mul_pow]; ring

end
end ReinasTercero
