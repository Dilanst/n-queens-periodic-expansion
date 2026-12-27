import ReinasTercero.MargenC

/-! # Cotas de las diferencias de la suma en una etiqueta interior

U es la suma en q del peso, prolongado por cero. Un paso cuesta O(1), dos pasos O(1/n) y muchos pasos con las
etiquetas de fuera quietas O(1/n²). -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : Red (Option V)} {R' : Red V} {K : ℕ} {g : ℕ → (Option V → ℤ) → E} {k B : ℕ} {C : ℝ} {M : ℤ}
variable {N n : ℕ}

/-! ## 1. Preparación -/

theorem mg_deCara {F : Cara (Option V)} (h : F ∈ R.caras) : F ∈ mg_formas R :=
  List.mem_append_left _ (List.mem_append_left _ h)
theorem mg_deMuro {F : Cara (Option V)} (h : F ∈ R.muros) : F ∈ mg_formas R :=
  List.mem_append_left _ (List.mem_append_right _ h)
theorem mg_deMalla {F : Cara (Option V)} (h : F ∈ R.mallas) : F ∈ mg_formas R := List.mem_append_right _ h
theorem mg_deDos {F : Cara (Option V)} (h : F ∈ R.caras ++ R.muros) : F ∈ mg_formas R :=
  List.mem_append_left _ h

theorem mg_viva {F : Cara (Option V)} (h : F ∈ mg_formas R) (h0 : F.c none ≠ 0) : F ∈ mg_vivas R :=
  List.mem_filter.mpr ⟨h,by simpa using h0⟩

theorem mg_vivasNo : ∀ F ∈ mg_vivas R, F.c none ≠ 0 := fun F hF => by simpa using (List.mem_filter.mp hF).2

theorem mg_enMuerta {F : Cara (Option V)} (h0 : F.c none = 0) (n : ℕ) (q : ℤ) (x : V → ℤ) :
    F.en n (pon q x) = (mg_res F).en n x := by rw [mg_enPon,h0,zero_mul,zero_add]

theorem mg_caraQuieta (D : mg_Datos R R' K) {F : Cara (Option V)} (hF : F ∈ R.caras) (h0 : F.c none = 0) {n : ℕ}
    {x : V → ℤ} (hx : R'.dentro n x) (q : ℤ) : 0 ≤ F.en n (pon q x) := by
  rw [mg_enMuerta h0]; exact D.quietas F hF h0 n x hx

theorem mg_fuera (D : mg_Datos R R' K) (hp : 0 < n) {y : Option V → ℤ} (h : (K:ℤ)*n < |y none|) :
    mg_H R g n y = 0 := mg_H0 fun hd => absurd (D.caja n y hp hd) (not_le.mpr h)

theorem mg_finitaH (D : mg_Datos R R' K) :
    ∀ n, 0 < n → ∀ x, (Function.support fun q => mg_H R g n (pon q x)).Finite := by
  intro n hn x
  refine (Set.finite_Icc (-((K:ℤ)*n)) ((K:ℤ)*n)).subset fun q hq => ?_
  rw [Set.mem_Icc,← abs_le]
  by_contra h
  exact hq (mg_fuera D hn (not_le.mp h))

theorem mg_cotaH (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n) (y : Option V → ℤ) :
    ‖mg_H R g n y‖ ≤ C := by
  by_cases hd : R.dentro n y
  · rw [mg_H1 hd]; exact (h n hn hp y).1 hd
  · rw [mg_H0 hd,norm_zero]; exact hC

theorem mg_cotaPon {p : ℤ} {s : V → ℤ} {B : ℕ} (hp : |p| ≤ B) (hs : ∀ v, |s v| ≤ B) : ∀ v, |pon p s v| ≤ B
  | none => hp
  | some v => hs v

/-! ## 2. Tamaño y un paso -/

theorem mg_difCero (D : mg_Datos R R' K) (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n)
    (x : V → ℤ) : ‖mg_S (mg_H R g) n x‖ ≤ (2*K+1)*C*n := by
  have := mg_cuenta (D := 0) (Q := 0) hp (fun q hq => mg_fuera (g := g) D hp (y := pon q x) (by simpa using hq))
    (L := []) (by simp) (x := x) hC hC (fun q _ => mg_cotaH h hC hn hp _) fun q => mg_cotaH h hC hn hp _
  refine this.trans (le_of_eq ?_)
  simp; ring

theorem mg_difUno (D : mg_Datos R R' K) (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n)
    {T Q Z : ℕ} (hT : 2*B ≤ T) (hT' : 2 ≤ T) (hQ : mg_giro (mg_formas R) * T ≤ Q) (hZ : 4*K+2*B ≤ Z)
    {x s : V → ℤ} (hs : ∀ v, |s v| ≤ B) (hl : R'.licito s) (ha : R'.dentro n x)
    (hb : R'.dentro (n+2) fun v => x v + s v) :
    ‖avance s (mg_S (mg_H R g)) n x‖ ≤ (2*K+2*Z+1)*n*(C/n) + (mg_vivas R).length*(2*Q+1)*(2*C) := by
  have hs' : ∀ v, |pon 0 s v| ≤ B := mg_cotaPon (by simp) hs
  have hl' := D.licito s hl
  rw [(mg_avanceS (mg_finitaH D) 0 s n hp x).2]
  refine mg_cuenta hp (fun q hq => ?_) mg_vivasNo (x := x) (Q := Q) (by positivity) (by positivity)
    (fun q hq => ?_) fun q => ?_
  · have h1 : mg_H R g n (pon q x) = 0 := mg_fuera D hp (by show _ < |q|; omega)
    have h2 : mg_H R g (n+2) (fun v => pon q x v + pon 0 s v) = 0 := by
      refine mg_fuera D (by omega) ?_
      show _ < |q+0|
      rw [add_zero]; push_cast; rw [mul_add]; omega
    simp only [avance,h1,h2,sub_zero]
  · refine mg_pasoUno h hC hn hp hs' hl' (mg_dentroIff hl' fun F hF => ?_)
    by_cases h0 : F.c none = 0
    · exact iff_of_true (mg_caraQuieta D hF h0 ha q) (by rw [mg_ponMas]; exact mg_caraQuieta D hF h0 hb _)
    · refine mg_signoLejos (j := 1) (mg_deCara hF) hQ (by omega) (fun v => ?_)
        (hq F (mg_viva (mg_deCara hF) h0))
      rw [add_sub_cancel_left]
      exact (hs' v).trans (by exact_mod_cast (by omega : B ≤ T))
  · calc _ ≤ C + C := (norm_sub_le _ _).trans (add_le_add (mg_cotaH h hC (by omega) (by omega) _)
          (mg_cotaH h hC hn hp _))
      _ = _ := by ring

/-! ## 3. Dos pasos -/

/-- Los signos de una cara lejana en los cuatro puntos de dos pasos. -/
theorem mg_cuatro {F : Cara (Option V)} (hF : F ∈ mg_formas R) {T Q : ℕ} (hT : 2*B ≤ T) (hT' : 2 ≤ T)
    (hQ : mg_giro (mg_formas R) * T ≤ Q) {y s t : Option V → ℤ} (hs : ∀ v, |s v| ≤ B) (ht : ∀ v, |t v| ≤ B)
    (hl : (Q:ℤ) < |F.en n y|) :
    (0 ≤ F.en n y ↔ 0 ≤ F.en (n+2) fun v => y v + s v) ∧ (0 ≤ F.en n y ↔ 0 ≤ F.en (n+2) fun v => y v + t v) ∧
    (0 ≤ F.en n y ↔ 0 ≤ F.en (n+4) fun v => y v + s v + t v) := by
  have hB : (2:ℤ)*B ≤ T := by exact_mod_cast hT
  have hB' : (0:ℤ) ≤ B := Int.natCast_nonneg B
  refine ⟨mg_signoLejos (j := 1) hF hQ (by omega) (fun v => ?_) hl,
    mg_signoLejos (j := 1) hF hQ (by omega) (fun v => ?_) hl,
    mg_signoLejos (j := 2) hF hQ (by omega) (fun v => ?_) hl⟩
  · rw [add_sub_cancel_left]; linarith [hs v]
  · rw [add_sub_cancel_left]; linarith [ht v]
  · rw [add_assoc,add_sub_cancel_left]; linarith [abs_add_le (s v) (t v),hs v,ht v]

/-- Cerca de un extremo: el paso s es paralelo a todas las caras cercanas. -/
theorem mg_extremo (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n) {T Q : ℕ} (hT : 2*B ≤ T)
    (hT' : 2 ≤ T) (hQ : mg_giro (mg_formas R) * T ≤ Q) {y s t : Option V → ℤ} (hs : ∀ v, |s v| ≤ B)
    (ht : ∀ v, |t v| ≤ B) (hl : R.licito s)
    (h0 : ∀ F ∈ R.caras, F.c none = 0 → 0 ≤ F.en n y ∧ (0 ≤ F.en (n+2) fun v => y v + s v) ∧
      (0 ≤ F.en (n+2) fun v => y v + t v) ∧ 0 ≤ F.en (n+4) fun v => y v + t v + s v)
    (hf : ∀ F ∈ R.caras, F.c none ≠ 0 → |F.en n y| ≤ Q → F.sube s = 0) :
    ‖avance t (avance s (mg_H R g)) n y‖ ≤ 2*C/n := by
  refine mg_pasoMedio h hC hn hp hs hl (mg_dentroIff hl fun F hF => ?_) (mg_dentroIff hl fun F hF => ?_)
  · by_cases c0 : F.c none = 0
    · exact iff_of_true (h0 F hF c0).1 (h0 F hF c0).2.1
    · by_cases c : |F.en n y| ≤ Q
      · rw [mg_enPaso,hf F hF c0 c,add_zero]
      · exact (mg_cuatro (mg_deCara hF) hT hT' hQ hs ht (not_le.mp c)).1
  · by_cases c0 : F.c none = 0
    · exact iff_of_true (h0 F hF c0).2.2.1 (h0 F hF c0).2.2.2
    · by_cases c : |F.en n y| ≤ Q
      · rw [mg_enPaso F (n+2) (fun v => y v + t v) s,hf F hF c0 c,add_zero]
      · have := mg_cuatro (mg_deCara hF) hT hT' hQ ht hs (not_le.mp c)
        exact this.1.symm.trans this.2.2

theorem mg_difDos (D : mg_Datos R R' K) (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n)
    {T Q Z : ℕ} (hT : 2*B ≤ T) (hT' : 2 ≤ T) (hQ : mg_giro (mg_formas R) * T ≤ Q) (hMQ : M ≤ Q)
    (hZ : 4*K+2*B ≤ Z) {x s t : V → ℤ} {p p' : ℤ} (hs : ∀ v, |pon p s v| ≤ B) (ht : ∀ v, |pon p' t v| ≤ B)
    (hl : R.licito (pon p s)) (hl' : R.licito (pon p' t)) (ha : R'.dentro n x)
    (hb : R'.dentro (n+2) fun v => x v + s v) (hb' : R'.dentro (n+2) fun v => x v + t v)
    (hc : R'.dentro (n+4) fun v => x v + s v + t v)
    (hW : ∀ W ∈ R'.muros, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0))
    (hf : ∀ q, (∀ F ∈ R.caras, -(Q:ℤ) ≤ F.en n (pon q x)) →
      (∀ F ∈ R.caras, F.c none ≠ 0 → F.en n (pon q x) ≤ Q → F.sube (pon p s) = 0) ∨
      ∀ F ∈ R.caras, F.c none ≠ 0 → F.en n (pon q x) ≤ Q → F.sube (pon p' t) = 0) :
    ‖avance t (avance s (mg_S (mg_H R g))) n x‖ ≤
      (2*K+2*Z+1)*n*(C/(n:ℝ)^2) + (mg_vivas R).length*(2*Q+1)*(2*C/n) := by
  have hc' : R'.dentro (n+4) fun v => x v + t v + s v := by
    rwa [show (fun v => x v + t v + s v) = fun v => x v + s v + t v by funext v; ring]
  have r (q : ℤ) : (fun v => pon q x v + pon p s v + pon p' t v) = pon (q+p+p') fun v => x v + s v + t v := by
    rw [← mg_ponMas,← mg_ponMas]
  have r' (q : ℤ) : (fun v => pon q x v + pon p' t v + pon p s v) = pon (q+p'+p) fun v => x v + t v + s v := by
    rw [← mg_ponMas,← mg_ponMas]
  have h0 (q : ℤ) (F : Cara (Option V)) (hF : F ∈ R.caras) (c0 : F.c none = 0) : 0 ≤ F.en n (pon q x) ∧
      (0 ≤ F.en (n+2) fun v => pon q x v + pon p s v) ∧ (0 ≤ F.en (n+2) fun v => pon q x v + pon p' t v) ∧
      (0 ≤ F.en (n+4) fun v => pon q x v + pon p s v + pon p' t v) ∧
      0 ≤ F.en (n+4) fun v => pon q x v + pon p' t v + pon p s v := by
    rw [r,r',mg_ponMas,mg_ponMas]
    exact ⟨mg_caraQuieta D hF c0 ha _,mg_caraQuieta D hF c0 hb _,mg_caraQuieta D hF c0 hb' _,
      mg_caraQuieta D hF c0 hc _,mg_caraQuieta D hF c0 hc' _⟩
  rw [mg_avanceSS (mg_finitaH D) p p' s t hp x]
  refine mg_cuenta hp (fun q hq => ?_) mg_vivasNo (x := x) (Q := Q) (by positivity) (by positivity)
    (fun q hq => ?_) fun q => ?_
  · have a1 := abs_le.mp (hs none)
    have a2 := abs_le.mp (ht none)
    have a3 : pon p s none = p := rfl
    have a4 : pon p' t none = p' := rfl
    have hZ' : 4*(K:ℤ)+2*B ≤ Z := by exact_mod_cast hZ
    have m1 : (K:ℤ)*(n+2:ℕ) = K*n+2*K := by push_cast; ring
    have m2 : (K:ℤ)*(n+2+2:ℕ) = K*n+4*K := by push_cast; ring
    rw [a3] at a1; rw [a4] at a2
    have lt (r : ℤ) (hr : |r| ≤ 2*B) : (K:ℤ)*n + 4*K < |q+r| := by
      have := abs_sub_abs_le_abs_sub q (-r)
      rw [abs_neg,sub_neg_eq_add] at this
      omega
    have h1 : mg_H R g n (pon q x) = 0 := by
      refine mg_fuera D hp ?_
      show _ < |q|
      have := lt 0 (by simp)
      rw [add_zero] at this
      omega
    have h2 : mg_H R g (n+2) (fun v => pon q x v + pon p s v) = 0 := by
      refine mg_fuera D (by omega) ?_
      show _ < |q+p|
      have := lt p (by rw [abs_le]; omega)
      omega
    have h3 : mg_H R g (n+2) (fun v => pon q x v + pon p' t v) = 0 := by
      refine mg_fuera D (by omega) ?_
      show _ < |q+p'|
      have := lt p' (by rw [abs_le]; omega)
      omega
    have h4 : mg_H R g (n+2+2) (fun v => pon q x v + pon p' t v + pon p s v) = 0 := by
      refine mg_fuera D (by omega) ?_
      show _ < |q+p'+p|
      have := lt (p'+p) (by rw [abs_le]; omega)
      rw [← add_assoc] at this
      omega
    simp only [avance,h1,h2,h3,h4,sub_zero]
  · have sg (F : Cara (Option V)) (hF : F ∈ R.caras) := fun c0 : F.c none ≠ 0 =>
      mg_cuatro (n := n) (y := pon q x) (mg_deCara hF) hT hT' hQ hs ht (hq F (mg_viva (mg_deCara hF) c0))
    have i1 : R.dentro n (pon q x) ↔ R.dentro (n+2) fun v => pon q x v + pon p s v :=
      mg_dentroIff hl fun F hF => by
        by_cases c0 : F.c none = 0
        · exact iff_of_true (h0 q F hF c0).1 (h0 q F hF c0).2.1
        · exact (sg F hF c0).1
    refine mg_pasoDos h hC hn hp hs ht hl hl' i1 (mg_dentroIff hl' fun F hF => ?_)
      (i1.trans (mg_dentroIff hl' fun F hF => ?_)) fun W hW' => ?_
    · by_cases c0 : F.c none = 0
      · exact iff_of_true (h0 q F hF c0).1 (h0 q F hF c0).2.2.1
      · exact (sg F hF c0).2.1
    · by_cases c0 : F.c none = 0
      · exact iff_of_true (h0 q F hF c0).2.1 (h0 q F hF c0).2.2.2.1
      · exact (sg F hF c0).1.symm.trans (sg F hF c0).2.2
    · by_cases c0 : W.c none = 0
      · rw [mg_enMuerta c0,mg_subePon,mg_subePon,c0,zero_mul,zero_mul,zero_add,zero_add]
        exact hW _ (D.muros W hW' c0)
      · exact Or.inl (hMQ.trans_lt (hq W (mg_viva (mg_deMuro hW') c0)))
  · by_cases hfar : ∀ F ∈ R.caras, -(Q:ℤ) ≤ F.en n (pon q x)
    · rcases hf q hfar with hf | hf
      · exact mg_extremo h hC hn hp hT hT' hQ hs ht hl (fun F hF c0 => ⟨(h0 q F hF c0).1,(h0 q F hF c0).2.1,
          (h0 q F hF c0).2.2.1,(h0 q F hF c0).2.2.2.2⟩) fun F hF c0 c => hf F hF c0 (abs_le.mp c).2
      · rw [mg_conmutaAvance]
        exact mg_extremo h hC hn hp hT hT' hQ ht hs hl' (fun F hF c0 => ⟨(h0 q F hF c0).1,(h0 q F hF c0).2.2.1,
          (h0 q F hF c0).2.1,(h0 q F hF c0).2.2.2.1⟩) fun F hF c0 c => hf F hF c0 (abs_le.mp c).2
    · push_neg at hfar
      obtain ⟨F,hF,hm⟩ := hfar
      have hQ0 : (0:ℤ) ≤ Q := Int.natCast_nonneg Q
      have hl0 : (Q:ℤ) < |F.en n (pon q x)| := lt_abs.mpr (Or.inr (by linarith))
      have f0 : ¬ 0 ≤ F.en n (pon q x) := by linarith
      have sg := mg_cuatro (mg_deCara hF) hT hT' hQ hs ht hl0
      have sg' := mg_cuatro (mg_deCara hF) hT hT' hQ ht hs hl0
      have no {m : ℕ} {y : Option V → ℤ} (hy : ¬ 0 ≤ F.en m y) : mg_H R g m y = 0 :=
        mg_H0 fun hd => hy (hd.1 F hF)
      have h4 : mg_H R g (n+2+2) (fun v => pon q x v + pon p' t v + pon p s v) = 0 := no (mt sg'.2.2.mpr f0)
      simp only [avance,no f0,no (mt sg.1.mpr f0),no (mt sg.2.1.mpr f0),h4,sub_zero,norm_zero]
      positivity

end
end ReinasTercero
