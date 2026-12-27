import ReinasCierreDos.Centrado
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Complex.ExponentialBounds

/-! Cálculo finito de fuentes auxiliares. Cada marca se usa una sola vez,
de modo que la regla del producto distribuye el conjunto de marcas. -/
namespace ReinasCierreDos.Centrado
open Finset ReinasUnion.Gas ReinasUnion.Norma
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

variable {s : ℕ} {κ ι α : Type}
  (A : Finset κ) (r : κ → Fin s) (d : ℕ)

abbrev Fuente (α κ : Type) := Finset α → Finset κ → ℝ

def convol (F G : Fuente α κ) : Fuente α κ := fun S Y =>
  ∑ U ∈ S.powerset, F U Y * G (S \ U) Y

local infixl:70 " ◇ₘ " => convol

def esc (c : Finset κ → ℝ) : Fuente α κ := fun S Y => if S = ∅ then c Y else 0

def neutro : Fuente α κ := esc (fun _ => 1)

def serie (x : α → Finset κ → ℝ) : Fuente α κ := fun S Y => ∏ i ∈ S, x i Y

variable (F G H : Fuente α κ)

theorem vac (Y : Finset κ) : (F ◇ₘ G) ∅ Y = F ∅ Y * G ∅ Y := by
  simp [convol]

theorem intercambia : F ◇ₘ G = G ◇ₘ F := by
  funext S Y
  apply sum_bij' (fun U _ => S \ U) (fun U _ => S \ U)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun U hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU)
  · exact fun U hU => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU)
  intro U hU
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU),mul_comm]

theorem escala (c : Finset κ → ℝ) (S : Finset α) (Y : Finset κ) :
    (esc c ◇ₘ F) S Y = c Y * F S Y := by
  simp [esc,convol,ite_mul]

theorem identidad : neutro ◇ₘ F = F := by
  funext S Y
  rw [neutro,escala,one_mul]

theorem dist : (F + G) ◇ₘ H = F ◇ₘ H + G ◇ₘ H := by
  funext S Y
  simp [convol,add_mul,sum_add_distrib]

theorem distR : F ◇ₘ (G + H) = F ◇ₘ G + F ◇ₘ H := by
  funext S Y
  simp [convol,mul_add,sum_add_distrib]

theorem series (x y : α → Finset κ → ℝ) :
    serie x ◇ₘ serie y = serie (x+y) := by
  funext S Y
  exact (Finset.prod_add (fun i => x i Y) (fun i => y i Y) S).symm

def marca (a : α) (F : Fuente α κ) : Fuente α κ := fun S => F (insert a S)

theorem deriva {a : α} {S : Finset α} (h : a ∉ S) (Y : Finset κ) :
    (F ◇ₘ G) (insert a S) Y = (F ◇ₘ marca a G) S Y + (marca a F ◇ₘ G) S Y := by
  unfold convol marca
  rw [sum_powerset_insert h]
  congr 1
  · exact sum_congr rfl fun U hU => by
      rw [insert_sdiff_of_not_mem _ (fun e => h (mem_powerset.mp hU e))]
  exact sum_congr rfl fun U _ => by rw [insert_sdiff_insert,sdiff_insert_of_not_mem h]

theorem asocia : F ◇ₘ G ◇ₘ H = F ◇ₘ (G ◇ₘ H) := by
  funext S Y
  induction S using Finset.induction_on generalizing F G H with
  | empty => simp only [vac,mul_assoc]
  | @insert a S h ih =>
    have eq (P Q R : Fuente α κ) : (marca a (P ◇ₘ Q) ◇ₘ R) S Y =
        (P ◇ₘ marca a Q ◇ₘ R) S Y + (marca a P ◇ₘ Q ◇ₘ R) S Y := by
      simp only [convol,← sum_add_distrib]
      refine sum_congr rfl fun U hU => ?_
      rw [← add_mul]
      exact congrArg (· * R (S \ U) Y) (deriva P Q (fun e => h (mem_powerset.mp hU e)) Y)
    rw [deriva _ _ h,deriva F _ h,eq,intercambia F (marca a (G ◇ₘ H)),eq G H F,
      intercambia (G ◇ₘ marca _ H) F,intercambia (marca _ G ◇ₘ H) F,ih,ih F (marca _ _),ih (marca _ _)]
    ring

theorem simple (a : α) (Y : Finset κ) :
    (F ◇ₘ G) {a} Y = F ∅ Y * G {a} Y + F {a} Y * G ∅ Y := by
  simpa only [vac,marca,insert_empty_eq] using deriva F G (not_mem_empty a) Y

variable [Fintype α]

/-- El cociente se obtiene resolviendo un sistema triangular.
No se necesita un control del inverso del gas completo. -/
theorem inversa (h : ∀ Y, F ∅ Y ≠ 0) : ∃ V, F ◇ₘ V = neutro := by
  have aux (n : ℕ) : ∃ V : Fuente α κ, ∀ S : Finset α, S.card < n →
      ∀ Y, (F ◇ₘ V) S Y = neutro S Y := by
    induction n with
    | zero => exact ⟨neutro,fun S hs => (Nat.not_lt_zero _ hs).elim⟩
    | succ n ih =>
      obtain ⟨V,hV⟩ := ih
      let R : Fuente α κ := fun S Y => (neutro S Y - (F ◇ₘ V) S Y) / F ∅ Y
      refine ⟨V+R,?_⟩
      intro S hs Y
      have hr : (F ◇ₘ R) S Y = F ∅ Y * R S Y := by
        unfold convol
        rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset S))]
        · rw [sdiff_empty]
        intro U hU hu
        have hlt := card_lt_card (sdiff_ssubset (mem_powerset.mp hU) (nonempty_iff_ne_empty.mpr hu))
        simp only [R,hV _ (show (S \ U).card < n by omega) Y,sub_self,zero_div,mul_zero]
      rw [distR,Pi.add_apply,Pi.add_apply,hr]
      dsimp only [R]
      rw [mul_div_cancel₀ _ (h Y)]
      ring
  obtain ⟨V,hV⟩ := aux (Fintype.card α + 1)
  exact ⟨V,funext fun S => funext (hV S (Nat.lt_succ_of_le (card_le_univ S)))⟩

variable (u : ℝ)

def cuenta (F : Fuente α κ) := ∑ S : Finset α, u^S.card * precio A r d (F S)

theorem cte (c : ℝ) : precio A r d (fun _ => c) = |c| := by
  simpa [precio,ReinasUnion.Arbol.zeta,ReinasRealiza.Sitios.vacio] using
    ReinasUnion.Arbol.precioZeta r d (empty_subset A) c

omit [Fintype α] in
theorem escAp (c : Finset κ → ℝ) (S : Finset α) :
    esc c S = if S = ∅ then c else 0 := by
  funext Y
  by_cases h : S = ∅ <;> simp [esc,h]

theorem precioNulo : precio A r d 0 = 0 := by
  simp [precio,ReinasInserta.diferenciaActiva]

theorem cuentaEsc (c : Finset κ → ℝ) :
    cuenta (α:=α) A r d u (esc c) = precio A r d c := by
  rw [cuenta,sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [escAp]
  intro S _ hn
  simp [escAp,hn,precioNulo]

theorem cuentaUno : cuenta (α:=α) A r d u neutro = 1 := by
  rw [neutro,cuentaEsc,cte,abs_one]

theorem pega (f g : Finset κ → ℝ) :
    precio A r d (fun Y => f Y + g Y) ≤ precio A r d f + precio A r d g := by
  simpa using triangular A r d f g 1

theorem lineal (I : Finset ι) (f : ι → Finset κ → ℝ) :
    precio A r d (fun Y => ∑ i ∈ I, f i Y) ≤ ∑ i ∈ I, precio A r d (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [cte]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (pega A r d (f i) (fun Y => ∑ j ∈ I, f j Y)).trans (add_le_add le_rfl ih)

variable {u}

theorem noNeg (hu : 0 ≤ u) : 0 ≤ cuenta A r d u F :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hu _) (pago _ _ _ _)

theorem extrae (hu : 0 ≤ u) :
    precio A r d (F ∅) ≤ cuenta A r d u F := by
  have he := single_le_sum (f:=fun S : Finset α => u^S.card * precio A r d (F S))
    (fun S _ => mul_nonneg (pow_nonneg hu _) (pago _ _ _ _)) (mem_univ ∅)
  simpa [cuenta] using he

theorem sumaCuenta (hu : 0 ≤ u) :
    cuenta A r d u (F+G) ≤ cuenta A r d u F + cuenta A r d u G := by
  rw [cuenta,cuenta,cuenta,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pega A r d (F S) (G S)) (pow_nonneg hu _)

theorem separa (f g : Finset α → ℝ) (hf : ∀ S, 0 ≤ f S) (hg : ∀ S, 0 ≤ g S) :
    (∑ S : Finset α, ∑ U ∈ S.powerset, f U * g (S \ U)) ≤ (∑ U, f U) * ∑ V, g V := by
  let I := (univ : Finset (Finset α)).sigma fun S => S.powerset
  let p := fun q : (Σ _ : Finset α, Finset α) => (q.2,q.1 \ q.2)
  let w := fun q : Finset α × Finset α => f q.1 * g q.2
  have hinj : Set.InjOn p I := by
    intro x hx y hy he
    obtain ⟨X,U⟩ := x
    obtain ⟨Y,V⟩ := y
    have hx' := mem_powerset.mp (mem_sigma.mp hx).2
    have hy' := mem_powerset.mp (mem_sigma.mp hy).2
    change (U,X \ U) = (V,Y \ V) at he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    have hxy : X = Y := by
      simpa only [sdiff_union_of_subset hx',sdiff_union_of_subset hy'] using
        congrArg (fun R : Finset α => R ∪ U) h
    subst Y
    rfl
  calc
    _ = ∑ q ∈ I.image p, w q := by
      rw [sum_image hinj]
      exact (sum_sigma' (σ:=fun _ : Finset α => Finset α) univ (fun S : Finset α => S.powerset)
        (fun S U => f U * g (S \ U)))
    _ ≤ ∑ q ∈ univ ×ˢ univ, w q :=
      sum_le_sum_of_subset_of_nonneg (fun q _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
        (fun q _ _ => mul_nonneg (hf _) (hg _))
    _ = _ := by rw [sum_product]; simp only [w,sum_mul,mul_sum]; rw [sum_comm]

theorem submul (hu : 0 ≤ u) :
    cuenta A r d u (F ◇ₘ G) ≤ cuenta A r d u F * cuenta A r d u G := by
  let f := fun S : Finset α => u^S.card * precio A r d (F S)
  let g := fun S : Finset α => u^S.card * precio A r d (G S)
  refine le_trans ?_ (separa f g
    (fun S => mul_nonneg (pow_nonneg hu _) (pago _ _ _ _))
    (fun S => mul_nonneg (pow_nonneg hu _) (pago _ _ _ _)))
  refine sum_le_sum fun S _ => ?_
  refine (mul_le_mul_of_nonneg_left (lineal A r d S.powerset
    (fun U Y => F U Y * G (S \ U) Y)) (pow_nonneg hu S.card)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U hU => ?_
  refine (mul_le_mul_of_nonneg_left (producto A r d (F U) (G (S \ U))) (pow_nonneg hu _)).trans_eq ?_
  dsimp only [f,g]
  rw [← card_sdiff_add_card_eq_card (mem_powerset.mp hU),pow_add]
  ring

theorem cotaSerie (x : α → Finset κ → ℝ) (hu : 0 ≤ u) :
    cuenta A r d u (serie x) ≤ Real.exp (∑ i, u * precio A r d (x i)) := by
  have h (S : Finset α) : precio A r d (serie x S) ≤ ∏ i ∈ S, precio A r d (x i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show serie x ∅ = fun _ => 1 by funext Y; simp [serie],cte]
      simp
    | @insert i S hi ih =>
      rw [show serie x (insert i S) = fun Y => x i Y * serie x S Y by
        funext Y; simp [serie,hi],prod_insert hi]
      exact (producto A r d (x i) (serie x S)).trans
        (mul_le_mul_of_nonneg_left ih (pago _ _ _ _))
  calc
    _ ≤ ∏ i, (u * precio A r d (x i) + 1) := by
      rw [Finset.prod_add (fun i => u * precio A r d (x i)) (fun _ => 1),powerset_univ]
      refine sum_le_sum fun S _ => ?_
      rw [prod_const_one,mul_one,prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_left (h S) (pow_nonneg hu _)
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun i _ => add_nonneg (mul_nonneg hu (pago _ _ _ _)) zero_le_one)
        (fun i _ => Real.add_one_le_exp _)

theorem gradoUnoCuenta (hu : 0 ≤ u) :
    (∑ a : α, u * precio A r d (F {a})) ≤ cuenta A r d u F := by
  let w := fun S : Finset α => u^S.card * precio A r d (F S)
  calc
    _ = ∑ S ∈ univ.image (fun i : α => ({i} : Finset α)), w S := by
      rw [sum_image (fun i _ j _ e => singleton_inj.mp e)]
      simp only [w,card_singleton,pow_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (pow_nonneg hu _) (pago _ _ _ _))


variable {A r d} {b t : ℝ}

/-- Los factores de inserción admiten los mismos cocientes con las
fuentes presentes que en el cubo inicial. -/
theorem rato {U V : Fuente α κ} (hv : (neutro + U) ◇ₘ V = neutro)
    (hu : 0 ≤ u) (hb : cuenta A r d u U ≤ b) (hb' : b ≤ 1/2) :
    cuenta A r d u V ≤ 2 ∧ cuenta A r d u V ≤ Real.exp (2*b) := by
  have he : V = neutro + (fun S Y => -(U ◇ₘ V) S Y) := by
    rw [dist,identidad] at hv
    rw [← hv]
    funext S Y
    simp
  have ht := sumaCuenta A r d (neutro : Fuente α κ) (fun S Y => -(U ◇ₘ V) S Y) hu
  have hn (f : Finset κ → ℝ) : precio A r d (fun Y => -f Y) = precio A r d f := by
    simp [precio,ReinasInserta.diferenciaActiva,mul_neg,sum_neg_distrib]
  rw [← he,cuentaUno] at ht
  have heq : cuenta A r d u (fun S Y => -(U ◇ₘ V) S Y) = cuenta A r d u (U ◇ₘ V) :=
    sum_congr rfl fun S _ => congrArg _ (hn _)
  rw [heq] at ht
  have hv0 := noNeg A r d V hu
  have h₁ := (submul A r d U V hu).trans (mul_le_mul_of_nonneg_right hb hv0)
  have h₂ : cuenta A r d u V ≤ 2 := by
    linarith only [ht,h₁,mul_le_mul_of_nonneg_right hb' hv0]
  exact ⟨h₂, le_trans (by
    linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ ((noNeg A r d U hu).trans hb)])
    (Real.add_one_le_exp _)⟩

variable (A r d)

def normal (F : Fuente α κ) : Fuente α κ := esc (fun Y => (F ∅ Y)⁻¹) ◇ₘ F

def pulso (F : Fuente α κ) (i : α) (Y : Finset κ) := -normal F {i} Y

def centro (F : Fuente α κ) : Fuente α κ := normal F ◇ₘ serie (pulso F)

omit [Fintype α] in
theorem normalAp (S : Finset α) (Y : Finset κ) : normal F S Y = F S Y / F ∅ Y := by
  rw [normal,escala,div_eq_inv_mul]

omit [Fintype α] in
theorem centradoVacio (hf : ∀ Y, F ∅ Y ≠ 0) (Y : Finset κ) :
    centro F ∅ Y = 1 := by
  rw [centro,vac,normalAp,div_self (hf Y)]
  simp [serie]

omit [Fintype α] in
theorem centradoSimple (hf : ∀ Y, F ∅ Y ≠ 0) (i : α) (Y : Finset κ) :
    centro F {i} Y = 0 := by
  have he : normal F ∅ Y = 1 := by rw [normalAp,div_self (hf Y)]
  rw [centro,simple,he]
  simp [serie,pulso]

omit [Fintype α] in
theorem pulsoMul (hf : ∀ Y, F ∅ Y ≠ 0) (hg : ∀ Y, G ∅ Y ≠ 0) :
    pulso (F ◇ₘ G) = pulso F + pulso G := by
  funext i Y
  simp only [Pi.add_apply,pulso,normalAp,simple,vac]
  have h₁ := hf Y
  have h₂ := hg Y
  field_simp
  ring

omit [Fintype α] in
theorem centradoMul (hf : ∀ Y, F ∅ Y ≠ 0) (hg : ∀ Y, G ∅ Y ≠ 0) :
    centro (F ◇ₘ G) = centro F ◇ₘ centro G := by
  have he : normal (F ◇ₘ G) = normal F ◇ₘ normal G := by
    funext S Y
    rw [normalAp,vac,convol,convol,sum_div]
    refine sum_congr rfl fun U _ => ?_
    rw [normalAp,normalAp,div_mul_div_comm]
  have hp := pulsoMul F G hf hg
  rw [centro,he,hp,← series,centro,centro,asocia,asocia,
    ← asocia (normal G),intercambia (normal G) (serie _),asocia]

omit [Fintype α] in
theorem centradoUno : centro (neutro : Fuente α κ) = neutro := by
  have he : normal (neutro : Fuente α κ) = neutro := by
    funext S Y
    rw [normalAp]
    simp [neutro,esc]
  rw [centro,he,identidad]
  funext S Y
  by_cases h : S = ∅
  · simp [h,serie,neutro,esc]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  rw [serie,prod_eq_zero hi]
  · simp [neutro,esc,h]
  rw [pulso,he]
  simp [neutro,esc]

theorem pulsoCuenta (hu : 0 ≤ u) :
    (∑ a, u * precio A r d (pulso F a)) ≤ cuenta A r d u (normal F - neutro) := by
  refine le_trans (le_of_eq ?_) (gradoUnoCuenta A r d (normal F - neutro) hu)
  refine sum_congr rfl fun i _ => ?_
  simp [pulso,neutro,esc,precio,ReinasInserta.diferenciaActiva,mul_neg,sum_neg_distrib]

theorem parteFactor (U V : Fuente α κ)
    (hv : (neutro + U) ◇ₘ V = neutro)
    (hu : 0 ≤ u) (hb : cuenta A r d u U ≤ b) (hb' : b ≤ 1/2) :
    cuenta A r d u (normal (neutro + U) - neutro) ≤ 2*b := by
  let P := neutro + U
  have h₀ (Y) : P ∅ Y * V ∅ Y = 1 := by
    have e := congrFun (congrFun hv ∅) Y
    rw [vac] at e
    exact e
  have h₁ : normal P - neutro = esc (V ∅) ◇ₘ (U - esc (U ∅)) := by
    funext S Y
    have h := h₀ Y
    have hi : (P ∅ Y)⁻¹ = V ∅ Y := inv_eq_of_mul_eq_one_right h
    rw [Pi.sub_apply,Pi.sub_apply,normalAp,div_eq_inv_mul,hi,escala]
    by_cases e : S = ∅
    · subst S
      rw [mul_comm,h]
      simp [neutro,esc]
    simp [P,neutro,esc,e]
  have h₂ : cuenta A r d u (U - esc (U ∅)) ≤ b := by
    refine le_trans (sum_le_sum fun S _ => ?_) hb
    by_cases h : S = ∅
    · subst S
      simpa [escAp,precioNulo] using pago A r d (U ∅)
    simp [escAp,h]
  have h₃ : cuenta A r d u (normal P - neutro) ≤ 2*b := by
    rw [h₁]
    refine (submul _ _ _ _ _ hu).trans ?_
    have hh : cuenta (α:=α) A r d u (esc (V ∅)) ≤ 2 := by
      rw [cuentaEsc]
      exact (extrae A r d V hu).trans (rato hv hu hb hb').1
    exact mul_le_mul hh h₂ (noNeg _ _ _ _ hu) (by norm_num)
  exact h₃

theorem factor (U V : Fuente α κ)
    (hv : (neutro + U) ◇ₘ V = neutro)
    (hu : 0 ≤ u) (hb : cuenta A r d u U ≤ b) (hb' : b ≤ 1/2) :
    cuenta A r d u (centro (neutro + U)) ≤ Real.exp (4*b) := by
  let P := neutro + U
  have h₃ := parteFactor A r d U V hv hu hb hb'
  have h₄ : cuenta A r d u (normal P) ≤ Real.exp (2*b) := by
    have h := sumaCuenta A r d (normal P - neutro) neutro hu
    rw [sub_add_cancel,cuentaUno] at h
    exact h.trans ((add_le_add h₃ le_rfl).trans (Real.add_one_le_exp _))
  have h₅ := (cotaSerie A r d (pulso P) hu).trans
    (Real.exp_le_exp.mpr ((pulsoCuenta A r d P hu).trans h₃))
  refine (submul A r d (normal P) (serie (pulso P)) hu).trans
    ((mul_le_mul h₄ h₅ (noNeg _ _ _ _ hu) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

theorem contrae (hf : ∀ Y, F ∅ Y ≠ 0) (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : cuenta A r d u (centro F) ≤ Real.exp (4*b)) (hb' : b ≤ 1/2)
    (hb₀ : 0 ≤ b) :
    cuenta A r d (t*u) (centro F) ≤ Real.exp (4 * Real.exp 2 * b * t^2) := by
  have hc : precio A r d (centro F ∅) = 1 := by
    rw [funext (centradoVacio F hf),cte,abs_one]
  let a := fun S : Finset α => if S = ∅ then 1-t^2 else 0
  have h (S : Finset α) : (t*u)^S.card * precio A r d (centro F S) ≤
      a S + t^2 * (u^S.card * precio A r d (centro F S)) := by
    by_cases hS : S = ∅
    · simp [a,hS,hc]
    by_cases h₁ : S.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h₁
      rw [funext (centradoSimple F hf i),cte]
      simp [a]
    have h₂ : 2 ≤ S.card := by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
      omega
    rw [mul_pow,mul_assoc,show a S = 0 from if_neg hS,zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' h₂)
      (mul_nonneg (pow_nonneg hu _) (pago _ _ _ _))
  have he := sum_le_sum (s:=univ) fun S _ => h S
  rw [sum_add_distrib,← mul_sum,show (∑ S, a S) = 1-t^2 by simp [a]] at he
  have hl : Real.exp (4*b) ≤ 1 + 4*b * Real.exp 2 := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(4*b))) (Real.exp_pos (4*b)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : 4*b ≤ 2))
      (show 0 ≤ 4*b by positivity)
    linarith only [h₁,h₂]
  refine he.trans (le_trans ?_ (Real.add_one_le_exp _))
  change 1 - t^2 + t^2 * cuenta A r d u (centro F) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hb.trans hl) (sq_nonneg t)]



variable (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι)
  (X : ι → α → ℝ)

/-- Restricción al cubo también en el argumento de la partición,
para tener denominadores no nulos en todas las evaluaciones. -/
def bruto : Fuente α κ := fun S Y =>
  ∑ V ∈ familias D L, (∏ i ∈ V, W i (Y ∩ A)) * ∏ a ∈ S, ∑ i ∈ V, X i a

def pieza (i : ι) : Fuente α κ :=
  esc (fun Y => W i (Y ∩ A)) ◇ₘ serie (fun a _ => X i a)

omit [Fintype α] in
theorem sinMarcas (Y : Finset κ) : bruto A D W L X ∅ Y = Z D W L (Y ∩ A) := by
  simp only [bruto,prod_empty,mul_one,familiasZ]

omit [Fintype α] in
theorem sinPiezas : bruto A D W ∅ X = neutro := by
  funext S Y
  by_cases h : S = ∅
  · rw [h,sinMarcas,vacio]; rfl
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr h
  simp [bruto,familias,Finset.filter_singleton,neutro,esc,h,prod_eq_zero ha (f:=fun _ => (0:ℝ)) rfl]

theorem libre {V : Finset ι} : V ∈ familias D L ↔ V ⊆ L ∧
    ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ¬ D i j := by
  simp [familias]

omit [Fintype α] in
theorem conPieza (i : ι) (S : Finset α) (Y : Finset κ) :
    (pieza A W X i ◇ₘ bruto A D W L X) S Y =
      ∑ V ∈ familias D L, (W i (Y ∩ A) * ∏ j ∈ V, W j (Y ∩ A)) *
        ∏ a ∈ S, (X i a + ∑ j ∈ V, X j a) := by
  rw [convol]
  simp only [bruto,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun V _ => ?_
  rw [Finset.prod_add (fun a => X i a) (fun a => ∑ j ∈ V, X j a),mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [pieza,escala,serie]
  ring

variable {D}
omit [Fintype α] in
theorem pasa {i : ι} (hd : Symmetric D) (hi : i ∉ L) :
    bruto A D W (insert i L) X = bruto A D W L X +
      pieza A W X i ◇ₘ bruto A D W (L.filter fun j => ¬ D i j) X := by
  let R := L.filter fun j => ¬ D i j
  let B := familias D (insert i L)
  have ausente (V : Finset ι) (hv : V ∈ familias D R) : i ∉ V :=
    fun h => hi (mem_filter.mp (((libre D R).mp hv).1 h)).1
  have e : B.filter (fun V => i ∉ V) = familias D L := by
    ext V
    simp only [B,mem_filter,libre]
    constructor
    · rintro ⟨⟨hs,hl⟩,hn⟩
      exact ⟨fun j hj => (mem_insert.mp (hs hj)).resolve_left (fun h => hn (h ▸ hj)),hl⟩
    rintro ⟨hs,hl⟩
    exact ⟨⟨hs.trans (subset_insert _ _),hl⟩,fun h => hi (hs h)⟩
  have entra (V) (hv : V ∈ familias D R) : insert i V ∈ B.filter (fun V => i ∈ V) := by
    obtain ⟨hs,hl⟩ := (libre D R).mp hv
    refine mem_filter.mpr ⟨(libre D _).mpr ⟨insert_subset_insert i
      (hs.trans (filter_subset _ _)),?_⟩,mem_insert_self _ _⟩
    intro j hj k hk hne
    rcases mem_insert.mp hj with rfl|hjV
    · have hk' := (mem_insert.mp hk).resolve_left (Ne.symm hne)
      exact (mem_filter.mp (hs hk')).2
    rcases mem_insert.mp hk with rfl|hkV
    · exact fun h => (mem_filter.mp (hs hjV)).2 (hd h)
    exact hl j hjV k hkV hne
  have sale (V) (hv : V ∈ B.filter (fun V => i ∈ V)) : V.erase i ∈ familias D R := by
    obtain ⟨hv,hin⟩ := mem_filter.mp hv
    obtain ⟨hs,hl⟩ := (libre D _).mp hv
    refine (libre D R).mpr ⟨?_,fun j hj k hk => hl j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)⟩
    intro j hj
    obtain ⟨hn,hj'⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨(mem_insert.mp (hs hj')).resolve_left hn,hl _ hin _ hj' (Ne.symm hn)⟩
  funext S Y
  rw [Pi.add_apply,Pi.add_apply,conPieza,bruto]
  rw [← sum_filter_add_sum_filter_not B (fun V => i ∈ V),e,add_comm]
  congr 1
  symm
  refine sum_bij' (fun V _ => insert i V) (fun V _ => V.erase i) entra sale
    (fun V h => erase_insert (ausente V h)) (fun V h => insert_erase (mem_filter.mp h).2) ?_
  intro V hv
  simp only [prod_insert (ausente V hv),sum_insert (ausente V hv)]

variable {A r d W L X}
variable {b₁ : ι → ℝ}

/-- Reserva con una sola carga exponencial por pieza. -/
def Carga (A : Finset κ) (r : κ → Fin s) (d : ℕ) (D : ι → ι → Prop)
    (W : ι → Finset κ → ℝ) (L : Finset ι) (b₁ : ι → ℝ) (u : ℝ) (X : ι → α → ℝ) : Prop :=
  ∀ i ∈ L, 0 ≤ b₁ i ∧ b₁ i ≤ 1/2 ∧
    Real.exp (∑ j ∈ L with D i j, 2*b₁ j) *
      (precio A r d (W i) * Real.exp (∑ a, u*|X i a|)) ≤ b₁ i

theorem cotaPieza (A : Finset κ) (r : κ → Fin s) (d : ℕ) (W : ι → Finset κ → ℝ)
    (X : ι → α → ℝ) (hu : 0 ≤ u) (i : ι) :
    cuenta A r d u (pieza A W X i) ≤ precio A r d (W i) * Real.exp (∑ a, u*|X i a|) := by
  refine (submul A r d _ _ hu).trans ?_
  rw [cuentaEsc,coincide A r d _ (W i) (fun Y hy => by rw [inter_eq_left.mpr hy])]
  refine mul_le_mul_of_nonneg_left ?_ (pago _ _ _ _)
  simpa only [cte] using cotaSerie A r d (fun a _ => X i a) hu

theorem noNulo (hd : Symmetric D) (hu : 0 ≤ u) (h : Carga A r d D W L b₁ u X)
    (P : Finset ι) (hp : P ⊆ L) (Y) : bruto A D W P X ∅ Y ≠ 0 := by
  have hr : ReinasUnion.Cociente.Reserva A r d D W L b₁ := by
    intro i hi
    obtain ⟨h₀,h₁,h₂⟩ := h i hi
    refine ⟨h₀,h₁,le_trans ?_ h₂⟩
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pago _ _ _ _)
      (Real.one_le_exp (sum_nonneg fun a _ => mul_nonneg hu (abs_nonneg _)))) (Real.exp_pos _).le
  rw [sinMarcas]
  exact ((ReinasUnion.Cociente.suprime hd hr P hp).1 _ inter_subset_right).ne'

def Control (A : Finset κ) (r : κ → Fin s) (d : ℕ) (D : ι → ι → Prop)
    (W : ι → Finset κ → ℝ) (b₁ : ι → ℝ) (u t : ℝ) (X : ι → α → ℝ) (P : Finset ι) : Prop :=
  cuenta A r d (t*u) (centro (bruto A D W P X)) ≤
      Real.exp (4 * Real.exp 2 * (∑ i ∈ P, b₁ i) * t^2) ∧
  ∀ R ⊆ P, ∃ Q, bruto A D W R X = bruto A D W P X ◇ₘ Q ∧
    cuenta A r d u Q ≤ Real.exp (∑ i ∈ P \ R, 2*b₁ i)

theorem coloca (hd : Symmetric D) (hu : 0 ≤ u) (h : Carga A r d D W L b₁ u X)
    {P : Finset ι} (hp : P ⊆ L) {i : ι} (hi : i ∈ L) (hn : i ∉ P)
    (hc : Control A r d D W b₁ u t X P) :
    ∃ U, bruto A D W (insert i P) X = bruto A D W P X ◇ₘ (neutro + U) ∧
      cuenta A r d u U ≤ b₁ i := by
  let R := P.filter fun j => ¬ D i j
  obtain ⟨Q,hQ,hb⟩ := hc.2 R (filter_subset _ _)
  refine ⟨Q ◇ₘ pieza A W X i,?_,?_⟩
  · rw [pasa _ _ _ _ hd hn,distR,intercambia _ neutro,identidad,← asocia,← hQ,intercambia]
  have ha : P \ R ⊆ L.filter (D i) := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact mem_filter.mpr ⟨hp hj,Classical.byContradiction fun e => hj' (mem_filter.mpr ⟨hj,e⟩)⟩
  have hm := sum_le_sum_of_subset_of_nonneg (f:=fun j => 2*b₁ j) ha
    (fun j hj _ => mul_nonneg (by norm_num) (h j (mem_filter.mp hj).1).1)
  exact (submul A r d _ _ hu).trans ((mul_le_mul (hb.trans (Real.exp_le_exp.mpr hm))
    (cotaPieza A r d W X hu i) (noNeg _ _ _ _ hu) (Real.exp_pos _).le).trans (h i hi).2.2)

theorem elimina (hd : Symmetric D) (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : Carga A r d D W L b₁ u X) (P : Finset ι) (hp : P ⊆ L) :
    Control A r d D W b₁ u t X P := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    have baja (i) (hi : i ∈ P) : Control A r d D W b₁ u t X (P.erase i) :=
      ih _ (erase_ssubset hi) ((erase_subset _ _).trans hp)
    have paso' (i) (hi : i ∈ P) :
        ∃ U V : Fuente α κ, bruto A D W P X = bruto A D W (P.erase i) X ◇ₘ (neutro + U) ∧
        cuenta A r d u U ≤ b₁ i ∧ (∀ Y, ((neutro : Fuente α κ) + U) ∅ Y ≠ 0) ∧
        (neutro + U) ◇ₘ V = neutro := by
      obtain ⟨U,he,hU⟩ := coloca hd hu h ((erase_subset i P).trans hp) (hp hi)
        (not_mem_erase i P) (baja i hi)
      rw [insert_erase hi] at he
      have hn (Y) : ((neutro : Fuente α κ) + U) ∅ Y ≠ 0 := by
        have hn' := noNulo hd hu h P hp Y
        rw [he,vac] at hn'
        exact right_ne_zero_of_mul hn'
      obtain ⟨V,hV⟩ := inversa _ hn
      exact ⟨U,V,he,hU,hn,hV⟩
    constructor
    · rcases P.eq_empty_or_nonempty with he|⟨i,hi⟩
      · subst P
        simp only [sinPiezas,centradoUno,cuentaUno,sum_empty,mul_zero,zero_mul,Real.exp_zero,le_refl]
      obtain ⟨U,V,he,hU,hn,hV⟩ := paso' i hi
      obtain ⟨hb₀,hb₁,_⟩ := h i (hp hi)
      have hn' := noNulo hd hu h (P.erase i) ((erase_subset _ _).trans hp)
      have h₁ := contrae A r d _ hn hu ht ht' (factor A r d U V hV hu hU hb₁) hb₁ hb₀
      rw [he,centradoMul _ _ hn' hn]
      refine (submul A r d _ _ (mul_nonneg ht hu)).trans
        ((mul_le_mul (baja i hi).1 h₁ (noNeg _ _ _ _ (mul_nonneg ht hu)) (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add,← sum_erase_add _ b₁ hi]
      congr 1
      ring
    intro R hr
    by_cases hsub : P ⊆ R
    · have e := Subset.antisymm hsub hr
      subst R
      exact ⟨neutro,by rw [intercambia,identidad],by simp [cuentaUno]⟩
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hsub
    have hs : R ⊆ P.erase i := fun j hj =>
      mem_erase.mpr ⟨fun e => hi' (e ▸ hj),hr hj⟩
    obtain ⟨Q,hQ,hb⟩ := (baja i hi).2 R hs
    obtain ⟨U,V,he,hU,_,hV⟩ := paso' i hi
    refine ⟨V ◇ₘ Q,?_,?_⟩
    · rw [he,asocia,← asocia (neutro + U),hV,identidad,hQ]
    have ha : P \ R = insert i (P.erase i \ R) := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      by_cases hh : j = i
      · subst j; simp [hi,hi']
      simp [hh]
    have hh : i ∉ P.erase i \ R := fun h0 => (mem_erase.mp (mem_sdiff.mp h0).1).1 rfl
    refine (submul A r d V Q hu).trans
      ((mul_le_mul (rato hV hu hU (h i (hp hi)).2.1).2 hb
        (noNeg _ _ _ _ hu) (Real.exp_pos _).le).trans_eq ?_)
    rw [ha,sum_insert hh,Real.exp_add]



omit [Fintype α] in
theorem aplica (A : Finset κ) (D : ι → ι → Prop) (W : ι → Finset κ → ℝ)
    (L : Finset ι) (X : ι → α → ℝ) (S : Finset α) (Y : Finset κ) (hy : Y ⊆ A) :
    centro (bruto A D W L X) S Y =
      (∑ U ∈ familias D L, (∏ i ∈ U, W i Y) * ∏ a ∈ S, desvio D W L X U a Y) / Z D W L Y := by
  have hp (a) : pulso (bruto A D W L X) a Y = -media D W L X a Y := by
    rw [pulso,normalAp,sinMarcas,bruto,inter_eq_left.mpr hy]
    simp only [prod_singleton,media]
  rw [centro,convol]
  simp only [normalAp,sinMarcas,bruto,inter_eq_left.mpr hy,serie,hp,prod_empty,mul_one,familiasZ,div_mul_eq_mul_div,sum_mul,
    ← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun U _ => ?_
  simp only [desvio,sub_eq_add_neg]
  rw [Finset.prod_add (fun a => ∑ i ∈ U, X i a) (fun a => -media D W L X a Y),mul_sum]
  exact sum_congr rfl fun V _ => mul_assoc _ _ _

variable {τ : Type} {l : ℕ}

def casillas (v : Fin l → τ) : Finset (Fin l × τ) := univ.image fun j => (j,v j)

theorem inyectiva : Function.Injective (casillas (l:=l) (τ:=τ)) := by
  intro v w h
  funext j
  have hv : (j,v j) ∈ casillas w := h ▸ mem_image.mpr ⟨j,mem_univ _,rfl⟩
  obtain ⟨k,_,hk⟩ := mem_image.mp hv
  obtain ⟨rfl,hk⟩ := Prod.mk.inj hk
  exact hk.symm

theorem longitud (v : Fin l → τ) : (casillas v).card = l := by
  rw [casillas,card_image_of_injective univ (fun _ _ h => (Prod.mk.inj h).1),
    card_univ,Fintype.card_fin]

variable [Fintype τ]

def replicas (l : ℕ) (T : ι → τ → ℝ) (i : ι) (p : Fin l × τ) := T i p.2

theorem proyecta (A : Finset κ) (r : κ → Fin s) (d : ℕ) (D : ι → ι → Prop)
    (W : ι → Finset κ → ℝ) (L : Finset ι) (T : ι → τ → ℝ) (l : ℕ)
    (hu : 0 ≤ u) :
    u^l * masa A r d D W L T l ≤ cuenta A r d u (centro (bruto A D W L (replicas l T))) := by
  let H := centro (bruto A D W L (replicas l T))
  let g := fun S : Finset (Fin l × τ) => u^S.card * precio A r d (H S)
  calc
    _ = ∑ S ∈ univ.image casillas, g S := by
      rw [sum_image inyectiva.injOn,masa,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      dsimp only [g]
      rw [longitud]
      refine congrArg _ (coincide A r d _ _ ?_)
      intro Y hy
      dsimp only [H]
      rw [aplica _ _ _ _ _ _ _ hy,momento]
      congr 1
      refine sum_congr rfl fun U _ => ?_
      rw [casillas,prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (pow_nonneg hu _) (pago _ _ _ _))

theorem cargaReplica (T : ι → τ → ℝ) (hl : 0 < l)
    (h : ReinasUnion.Cociente.Reserva A r d D
      (fun i Y => Real.exp (3 * ∑ a, |T i a|) * W i Y) L b₁) :
    Carga A r d D W L b₁ (3 / l) (replicas l T) := by
  intro i hi
  obtain ⟨h₀,h₁,h₂⟩ := h i hi
  have he : (∑ a, (3 / (l:ℝ))*|replicas l T i a|) = 3 * ∑ a, |T i a| := by
    rw [Fintype.sum_prod_type]
    simp only [replicas,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hl' : (l:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨h₀,h₁,?_⟩
  rw [he]
  apply le_trans _ h₂
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  let c := Real.exp (3 * ∑ a, |T i a|)
  have hd (U : Finset κ) : ReinasInserta.diferenciaActiva (fun Y => c * W i Y) U =
      c * ReinasInserta.diferenciaActiva (W i) U := by
    rw [ReinasInserta.diferenciaActiva,ReinasInserta.diferenciaActiva,mul_sum]
    exact sum_congr rfl fun V _ => mul_left_comm _ _ _
  change precio A r d (W i) * c ≤ precio A r d (fun Y => c * W i Y)
  rw [precio,precio,sum_mul]
  refine le_of_eq (sum_congr rfl fun U _ => ?_)
  rw [hd,abs_mul,abs_of_nonneg (show 0 ≤ c from (Real.exp_pos _).le)]
  ring

theorem factorial (hl : 0 < l) (ht : 0 < t) :
    (t * (3 / l))⁻¹ ^ l ≤ (l.factorial:ℝ) * t⁻¹ ^ l := by
  have he : (l:ℝ)^l / l.factorial ≤ 3^l := by
    refine (Real.pow_div_factorial_le_exp l (Nat.cast_nonneg l) l).trans ?_
    rw [← mul_one (l:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  rw [div_le_iff₀ (by positivity)] at he
  rw [mul_inv_rev,inv_div,mul_pow,div_pow]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  rwa [mul_comm]

/-- Control conjunto del tensor de orden l con todas sus direcciones.
Cada actividad paga la reserva local con tres veces la masa de su
desplazamiento en el exponente, independientemente de l. -/
theorem momentos (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : ReinasUnion.Cociente.Reserva A r d D
      (fun i Y => Real.exp (3 * ∑ a, |T i a|) * W i Y) L b₁)
    (hl : 0 < l) (ht : 0 < t) (ht' : t ≤ 1) :
    masa A r d D W L T l ≤ (l.factorial:ℝ) * t⁻¹ ^ l *
      Real.exp (4 * Real.exp 2 * (∑ i ∈ L, b₁ i) * t^2) := by
  have hu : 0 < (3:ℝ) / l := by positivity
  have hb := (elimina hd hu.le ht.le ht' (cargaReplica T hl h) L (Subset.refl _)).1
  have hc := (proyecta A r d D W L T l (mul_pos ht hu).le).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factorial hl ht) (Real.exp_pos _).le)
  rw [inv_pow,le_inv_mul_iff₀ (pow_pos (mul_pos ht hu) l)]
  exact hc


/-- La parte lineal de cada paso de inserción cuesta como máximo
dos veces su reserva, antes de centrar. -/
theorem mediaGas (hd : Symmetric D) (hu : 0 ≤ u)
    (h : Carga A r d D W L b₁ u X) (P : Finset ι) (hp : P ⊆ L) :
    (∑ a, u * precio A r d (pulso (bruto A D W P X) a)) ≤ 2 * ∑ i ∈ P, b₁ i := by
  induction P using Finset.induction_on with
  | empty =>
    have hp₀ (a : α) : pulso (neutro : Fuente α κ) a = fun _ => 0 := by
      funext Y
      simp [pulso,normalAp,neutro,esc]
    simp [sinPiezas,hp₀,cte]
  | @insert i P hi ih =>
    have hs : P ⊆ L := (subset_insert i P).trans hp
    have hi' := hp (mem_insert_self _ _)
    have hc := elimina hd hu zero_le_one (le_refl 1) h P hs
    obtain ⟨U,he,hU⟩ := coloca hd hu h hs hi' hi hc
    have hn (Y) : ((neutro : Fuente α κ) + U) ∅ Y ≠ 0 := by
      have hn' := noNulo hd hu h (insert i P) hp Y
      rw [he,vac] at hn'
      exact right_ne_zero_of_mul hn'
    obtain ⟨V,hV⟩ := inversa _ hn
    have h₂ := (pulsoCuenta A r d (neutro + U) hu).trans
      (parteFactor A r d U V hV hu hU (h i hi').2.1)
    rw [he,pulsoMul _ _ (noNulo hd hu h P hs) hn,sum_insert hi,add_comm (b₁ i),mul_add]
    refine le_trans ?_ (add_le_add (ih hs) h₂)
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (pega A r d (pulso (bruto A D W P X) a) (pulso (neutro + U) a)) hu

theorem cotaMedia (T : ι → τ → ℝ) (hd : Symmetric D)
    (h : ReinasUnion.Cociente.Reserva A r d D
      (fun i Y => Real.exp (3 * ∑ a, |T i a|) * W i Y) L b₁) :
    (∑ a, precio A r d (media D W L T a)) ≤ 2 * ∑ i ∈ L, b₁ i := by
  have hr : Carga A r d D W L b₁ 3 T := by
    intro i hi
    have hi' := cargaReplica T (l:=1) (by decide) h i hi
    simpa only [Fintype.sum_prod_type,Fin.sum_univ_one,Nat.cast_one,div_one,replicas] using hi'
  refine le_trans ?_ (mediaGas hd (by norm_num : (0:ℝ) ≤ 3) hr L (Subset.refl _))
  refine sum_le_sum fun a _ => ?_
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (pago _ _ _ _) (by norm_num : (1:ℝ) ≤ 3))
  have he := coincide A r d (pulso (bruto A D W L T) a) (fun Y => -media D W L T a Y) (by
    intro Y hy
    rw [pulso,normalAp,sinMarcas,bruto,inter_eq_left.mpr hy]
    simp only [prod_singleton,media])
  rw [he]
  simp [precio,ReinasInserta.diferenciaActiva,mul_neg,sum_neg_distrib]

end
end ReinasCierreDos.Centrado

