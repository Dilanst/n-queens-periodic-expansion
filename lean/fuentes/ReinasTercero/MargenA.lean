import ReinasTercero.Regular

/-! # Sumas en una etiqueta interior. Piezas de una variable

La etiqueta interior q es `none` y las exteriores son `some v`. Aquí están las formas enteras vistas desde q, el
cruce de dos formas, las diferencias con paso interior, su suma en q, su cota por los puntos de la órbita y el
recuento de los puntos que quedan cerca de alguna forma. -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E]

/-! ## 1. Formas a lo largo de una órbita -/

theorem mg_enPaso (F : Cara V) (n : ℕ) (x s : V → ℤ) :
    F.en (n+2) (fun v => x v + s v) = F.en n x + F.sube s := by
  simp only [Cara.en,Cara.sube,afin,mul_add,sum_add_distrib]; push_cast; ring

/-- Coeficientes de una forma, contados con su valor absoluto. -/
def mg_talla (F : Cara V) : ℤ := ∑ v, |F.c v| + 2*|F.a| + |F.b|

/-- Talla de una lista de formas. -/
def mg_giro (L : List (Cara V)) : ℤ := (L.map mg_talla).sum

theorem mg_tallaPos (F : Cara V) : 0 ≤ mg_talla F := by unfold mg_talla; positivity

theorem mg_tallaGiro {L : List (Cara V)} {F : Cara V} (h : F ∈ L) : mg_talla F ≤ mg_giro L :=
  List.single_le_sum (by
    intro x hx
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp hx
    exact mg_tallaPos U) _ (List.mem_map.mpr ⟨F,h,rfl⟩)

theorem mg_giroPos (L : List (Cara V)) : 0 ≤ mg_giro L := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp hx
  exact mg_tallaPos U

theorem mg_coef (F : Cara V) (v : V) : |F.c v| ≤ mg_talla F := by
  have := single_le_sum (f := fun v => |F.c v|) (fun _ _ => abs_nonneg _) (mem_univ v)
  have h1 := abs_nonneg F.a
  have h2 := abs_nonneg F.b
  simp only [mg_talla] at *
  linarith

theorem mg_fijo (F : Cara V) : |F.b| ≤ mg_talla F := by
  have : 0 ≤ ∑ v, |F.c v| := by positivity
  have h1 := abs_nonneg F.a
  unfold mg_talla
  linarith

/-- En una órbita de radio T una forma de la lista cambia a lo sumo la talla por T. -/
theorem mg_deriva {L : List (Cara V)} {F : Cara V} (h : F ∈ L) {n j : ℕ} {x y : V → ℤ} {T : ℤ} (hj : (j:ℤ) ≤ T)
    (hs : ∀ v, |y v - x v| ≤ T) : |F.en (n+2*j) y - F.en n x| ≤ mg_giro L * T := by
  have hT : 0 ≤ T := (Int.natCast_nonneg j).trans hj
  have e : F.en (n+2*j) y - F.en n x = ∑ v, F.c v * (y v - x v) + 2*F.a*j := by
    simp only [Cara.en,afin,mul_sub,sum_sub_distrib]; push_cast; ring
  rw [e]
  calc _ ≤ ∑ v, |F.c v| * T + 2*|F.a| * T := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun v _ => ?_)) ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs v) (abs_nonneg _)
        · rw [abs_mul,abs_mul,abs_two,Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (∑ v, |F.c v| + 2*|F.a|) * T := by rw [add_mul,sum_mul]
    _ ≤ mg_giro L * T := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (mg_tallaGiro h)) hT
        unfold mg_talla
        linarith [abs_nonneg F.b]

/-! ## 2. La etiqueta interior -/

/-- Una forma, sin su término en la etiqueta interior. -/
def mg_res (F : Cara (Option V)) : Cara V := ⟨fun v => F.c (some v),F.a,F.b⟩

theorem mg_enPon (F : Cara (Option V)) (n : ℕ) (q : ℤ) (x : V → ℤ) :
    F.en n (pon q x) = F.c none * q + (mg_res F).en n x := by
  simp only [Cara.en,afin,Fintype.sum_option,mg_res,pon]; ring

theorem mg_subePon (F : Cara (Option V)) (p : ℤ) (s : V → ℤ) :
    F.sube (pon p s) = F.c none * p + (mg_res F).sube s := by
  simp only [Cara.sube,Fintype.sum_option,mg_res,pon]; ring

theorem mg_ponMas (q p : ℤ) (x s : V → ℤ) :
    (fun v => pon q x v + pon p s v) = pon (q+p) fun v => x v + s v := by
  funext v; cases v <;> rfl

theorem mg_ponQuieto (q p : ℤ) (x : V → ℤ) : (fun v => pon q x v + pon p (fun _ => 0) v) = pon (q+p) x := by
  funext v; cases v
  · rfl
  · exact add_zero _

/-- El cruce de dos formas: la combinación que elimina la etiqueta interior. -/
def mg_cruce (F G : Cara (Option V)) : Cara V :=
  ⟨fun v => G.c none * F.c (some v) - F.c none * G.c (some v),G.c none * F.a - F.c none * G.a,
    G.c none * F.b - F.c none * G.b⟩

theorem mg_cruceEn (F G : Cara (Option V)) (n : ℕ) (q : ℤ) (x : V → ℤ) :
    (mg_cruce F G).en n x = G.c none * F.en n (pon q x) - F.c none * G.en n (pon q x) := by
  rw [mg_enPon,mg_enPon]
  simp only [Cara.en,afin,mg_cruce,mg_res,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  ring

/-- Lejos de los cruces, dos formas que están cerca del mismo punto son paralelas a la vez. -/
theorem mg_separa {L : List (Cara (Option V))} {F G : Cara (Option V)} (hF : F ∈ L) (hG : G ∈ L)
    (hf : F.c none ≠ 0) {n : ℕ} {q : ℤ} {x : V → ℤ} {Q : ℤ}
    (h1 : |F.en n (pon q x)| ≤ Q) (h2 : |G.en n (pon q x)| ≤ Q)
    (hn : 2*(mg_giro L*mg_giro L) + 2*(mg_giro L*Q) < n)
    (hc : (mg_cruce F G).c ≠ 0 → 2*(mg_giro L*Q) < |(mg_cruce F G).en n x|) {p : ℤ}
    (hp : F.sube (pon p fun _ => 0) = 0) : G.sube (pon p fun _ => 0) = 0 := by
  set κ := mg_giro L
  have hκ : 0 ≤ κ := mg_giroPos L
  have hQ : 0 ≤ Q := (abs_nonneg _).trans h1
  have cF := (mg_coef F none).trans (mg_tallaGiro hF)
  have cG := (mg_coef G none).trans (mg_tallaGiro hG)
  have bF := (mg_fijo F).trans (mg_tallaGiro hF)
  have bG := (mg_fijo G).trans (mg_tallaGiro hG)
  have dos {a b c d Z : ℤ} (hc : |c| ≤ κ) (ha : |a| ≤ Z) (hd : |d| ≤ κ) (hb : |b| ≤ Z) :
      |c*a - d*b| ≤ 2*(κ*Z) := by
    calc _ ≤ |c| * |a| + |d| * |b| := by rw [← abs_mul,← abs_mul]; exact abs_sub _ _
      _ ≤ κ*Z + κ*Z := add_le_add (mul_le_mul hc ha (abs_nonneg _) hκ) (mul_le_mul hd hb (abs_nonneg _) hκ)
      _ = _ := by ring
  have e1 : |(mg_cruce F G).en n x| ≤ 2*(κ*Q) := by rw [mg_cruceEn F G n q x]; exact dos cG h1 cF h2
  have c0 : (mg_cruce F G).c = 0 := by
    by_contra h
    exact absurd (hc h) (not_lt.mpr e1)
  have e2 : (mg_cruce F G).en n x = (mg_cruce F G).a * n + (mg_cruce F G).b := by
    simp only [Cara.en,afin,c0,Pi.zero_apply,zero_mul,sum_const_zero,zero_add]
  have e3 : |(mg_cruce F G).b| ≤ 2*(κ*κ) := dos cG bF cF bG
  have a0 : (mg_cruce F G).a = 0 := by
    by_contra h
    have h3 : (n:ℤ) ≤ |(mg_cruce F G).a * n| := by
      rw [abs_mul,Nat.abs_cast]
      exact le_mul_of_one_le_left (Int.natCast_nonneg n) (Int.one_le_abs h)
    have h4 : (mg_cruce F G).a * n = (mg_cruce F G).en n x - (mg_cruce F G).b := by rw [e2]; ring
    have h5 := abs_sub ((mg_cruce F G).en n x) (mg_cruce F G).b
    rw [← h4] at h5
    linarith
  have a1 : G.c none * F.a = F.c none * G.a := sub_eq_zero.mp a0
  rw [mg_subePon] at hp ⊢
  have r (U : Cara (Option V)) : (mg_res U).sube (fun _ => 0) = 2*U.a := by simp [Cara.sube,mg_res]
  rw [r] at hp ⊢
  refine (mul_eq_zero.mp ?_).resolve_left hf
  linear_combination G.c none * hp - 2*a1

/-! ## 3. Diferencias con paso interior -/

/-- Un paso: del tablero i al siguiente, con la etiqueta interior movida en p. -/
def mg_salto (p : ℤ) (a : ℕ → ℤ → E) (i : ℕ) (q : ℤ) : E := a (i+1) (q+p) - a i q

/-- Los pasos de una lista. -/
def mg_saltos (L : List ℤ) (a : ℕ → ℤ → E) : ℕ → ℤ → E := L.foldr mg_salto a

theorem mg_conmuta (p p' : ℤ) (a : ℕ → ℤ → E) : mg_salto p (mg_salto p' a) = mg_salto p' (mg_salto p a) := by
  funext i q
  simp only [mg_salto]
  rw [add_right_comm q p p']; abel

theorem mg_orden {L L' : List ℤ} (h : L.Perm L') (a : ℕ → ℤ → E) : mg_saltos L a = mg_saltos L' a :=
  h.foldr_eq' (fun p _ p' _ z => mg_conmuta p' p z) a

theorem mg_junta (L L' : List ℤ) (a : ℕ → ℤ → E) : mg_saltos (L++L') a = mg_saltos L (mg_saltos L' a) :=
  List.foldr_append

/-- Cota de las diferencias por los puntos de la órbita. -/
theorem mg_orbita {P : ℤ} (hP : 0 ≤ P) {b : ℕ → ℤ → E} {A : ℝ} (L : List ℤ) (hL : ∀ p ∈ L, |p| ≤ P) {i : ℕ}
    {q : ℤ} (h : ∀ j ≤ L.length, ∀ q', |q'-q| ≤ P*L.length → ‖b (i+j) q'‖ ≤ A) :
    ‖mg_saltos L b i q‖ ≤ 2^L.length*A := by
  induction L generalizing i q with
  | nil => simpa [mg_saltos] using h 0 le_rfl q (by simp)
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hl : ((p::L).length : ℤ) = L.length+1 := by simp
    have hm : P*((p::L).length:ℤ) = P*L.length + P := by rw [hl]; ring
    have u := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) (i := i+1) (q := q+p) fun j hj q' hq => by
      rw [add_assoc]
      refine h (1+j) (by simp; omega) q' ?_
      rw [hm]
      rw [abs_le] at hp hq ⊢
      constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
    have w := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) (i := i) (q := q) fun j hj q' hq =>
      h j (by simp; omega) q' (by rw [hm]; linarith)
    calc _ ≤ 2^L.length*A + 2^L.length*A := (norm_sub_le _ _).trans (add_le_add u w)
      _ = _ := by rw [List.length_cons]; ring

/-- Lo mismo, dejando para el final una parte de los pasos. -/
theorem mg_parte {P : ℤ} (hP : 0 ≤ P) {a : ℕ → ℤ → E} {A : ℝ} (hA : 0 ≤ A) {L₀ L : List ℤ} (hs : L₀.Sublist L)
    (hL : ∀ p ∈ L, |p| ≤ P) {q : ℤ}
    (h : ∀ j, j + L₀.length ≤ L.length → ∀ q', |q'-q| ≤ P*L.length → ‖mg_saltos L₀ a j q'‖ ≤ A) :
    ‖mg_saltos L a 0 q‖ ≤ 2^L.length*A := by
  obtain ⟨L₁,hL₁⟩ := hs.exists_perm_append
  have hl : L.length = L₀.length + L₁.length := by rw [hL₁.length_eq,List.length_append]
  rw [mg_orden (hL₁.trans List.perm_append_comm),mg_junta]
  have hP₁ : ∀ p ∈ L₁, |p| ≤ P := fun p hp => hL p (hL₁.symm.subset (List.mem_append_right _ hp))
  refine (mg_orbita hP L₁ hP₁ fun j hj q' hq => ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hA)
  rw [Nat.zero_add]
  refine h j (by omega) q' (hq.trans (mul_le_mul_of_nonneg_left ?_ hP))
  exact_mod_cast (by omega : L₁.length ≤ L.length)

/-! ## 4. La suma en la etiqueta interior -/

/-- Al mover la etiqueta interior no cambia la suma. -/
theorem mg_corre {f f' : ℤ → E} (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite)
    (p : ℤ) : ∑ᶠ q, f' q - ∑ᶠ q, f q = ∑ᶠ q, (f' (q+p) - f q) := by
  have e : ∑ᶠ q, f' q = ∑ᶠ q, f' (q+p) := (finsum_comp_equiv (Equiv.addRight p)).symm
  rw [e,finsum_sub_distrib _ hf]
  exact (hf'.preimage (Equiv.addRight p).injective.injOn).subset fun q hq => hq

theorem mg_finita {f f' : ℤ → E} (hf : (Function.support f).Finite) (hf' : (Function.support f').Finite)
    (p : ℤ) : (Function.support fun q => f' (q+p) - f q).Finite := by
  refine ((hf'.preimage (Equiv.addRight p).injective.injOn).union hf).subset fun q hq => ?_
  by_contra h
  rw [Set.mem_union,not_or] at h
  have h1 : f' (q+p) = 0 := Function.nmem_support.mp h.1
  have h2 : f q = 0 := Function.nmem_support.mp h.2
  exact hq (by simp only [h1,h2,sub_zero])

theorem mg_sumaSaltos {a : ℕ → ℤ → E} (ha : ∀ i, (Function.support (a i)).Finite) (L : List ℤ) :
    ∀ i, (Function.support (mg_saltos L a i)).Finite ∧
      ∑ᶠ q, mg_saltos L a i q = dif1^[L.length] (fun i => ∑ᶠ q, a i q) i := by
  induction L with
  | nil => exact fun i => ⟨ha i,rfl⟩
  | cons p L ih =>
    refine fun i => ⟨mg_finita (ih i).1 (ih (i+1)).1 p,?_⟩
    rw [List.length_cons,Function.iterate_succ_apply',dif1,← (ih i).2,← (ih (i+1)).2]
    exact (mg_corre (ih i).1 (ih (i+1)).1 p).symm

/-! ## 5. Recuento -/

theorem mg_pocos {a : ℤ} (ha : a ≠ 0) (b : ℤ) (Q : ℕ) (J : Finset ℤ) :
    #{q ∈ J | |a*q+b| ≤ (Q:ℤ)} ≤ 2*Q+1 := by
  calc _ ≤ #(Icc (-(Q:ℤ)) Q) := card_le_card_of_injOn (fun q => a*q+b)
        (fun q hq => by
          have := (mem_filter.mp hq).2
          exact mem_Icc.mpr (abs_le.mp this))
        fun q _ q' _ h => mul_left_cancel₀ ha (add_right_cancel h)
    _ = _ := by rw [Int.card_Icc]; omega

theorem mg_cerca (L : List (Cara (Option V))) (hL : ∀ F ∈ L, F.c none ≠ 0) (n : ℕ) (x : V → ℤ) (Q : ℕ)
    (J : Finset ℤ) : #{q ∈ J | ∃ F ∈ L, |F.en n (pon q x)| ≤ (Q:ℤ)} ≤ L.length*(2*Q+1) := by
  induction L with
  | nil => simp
  | cons F L ih =>
    have h1 := ih fun G hG => hL G (List.mem_cons_of_mem _ hG)
    have h2 := mg_pocos (hL F List.mem_cons_self) ((mg_res F).en n x) Q J
    have h3 : ({q ∈ J | ∃ G ∈ F::L, |G.en n (pon q x)| ≤ (Q:ℤ)} : Finset ℤ) ⊆
        {q ∈ J | |F.c none * q + (mg_res F).en n x| ≤ (Q:ℤ)} ∪
          {q ∈ J | ∃ G ∈ L, |G.en n (pon q x)| ≤ (Q:ℤ)} := by
      intro q hq
      obtain ⟨hj,G,hG,hv⟩ := mem_filter.mp hq
      rcases List.mem_cons.mp hG with rfl | hG
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,by rwa [← mg_enPon]⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hj,G,hG,hv⟩)
    calc _ ≤ (2*Q+1) + L.length*(2*Q+1) :=
          (card_le_card h3).trans ((card_union_le _ _).trans (add_le_add h2 h1))
      _ = _ := by rw [List.length_cons]; ring

/-- Cota de una suma: A en cada punto lejano y B en los pocos que están cerca de alguna forma. -/
theorem mg_cuenta {f : ℤ → E} {K n D : ℕ} (hn : 0 < n) (hJ : ∀ q : ℤ, (K:ℤ)*n + D < |q| → f q = 0)
    {L : List (Cara (Option V))} (hL : ∀ F ∈ L, F.c none ≠ 0) {x : V → ℤ} {Q : ℕ} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h1 : ∀ q, (∀ F ∈ L, (Q:ℤ) < |F.en n (pon q x)|) → ‖f q‖ ≤ A) (h2 : ∀ q, ‖f q‖ ≤ B) :
    ‖∑ᶠ q, f q‖ ≤ (2*K+2*D+1)*n*A + L.length*(2*Q+1)*B := by
  let J : Finset ℤ := Icc (-((K:ℤ)*n + D)) ((K:ℤ)*n + D)
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s : Function.support f ⊆ J := fun q hq => by
    rw [mem_coe,mem_Icc,← abs_le]
    by_contra h
    exact hq (hJ q (not_le.mp h))
  have cJ : (#J:ℝ) ≤ (2*K+2*D+1)*n := by
    have : #J = 2*(K*n+D)+1 := by rw [Int.card_Icc]; omega
    rw [this]; push_cast
    nlinarith [(Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  rw [finsum_eq_sum_of_support_subset f s]
  have c1 := mg_cerca L hL n x Q J
  have c2 : (#{q ∈ J | ∃ F ∈ L, |F.en n (pon q x)| ≤ (Q:ℤ)} : ℝ) ≤ L.length*(2*Q+1) := by exact_mod_cast c1
  calc _ ≤ ∑ q ∈ J, (A + if ∃ F ∈ L, |F.en n (pon q x)| ≤ (Q:ℤ) then B else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
        split_ifs with h
        · exact (h2 q).trans (le_add_of_nonneg_left hA)
        · rw [add_zero]
          push_neg at h
          exact h1 q h
    _ = #J*A + #{q ∈ J | ∃ F ∈ L, |F.en n (pon q x)| ≤ (Q:ℤ)}*B := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right cJ hA) (mul_le_mul_of_nonneg_right c2 hB)

end
end ReinasTercero
