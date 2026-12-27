import ReinasTercero.MargenB

/-! # Una etiqueta interior: datos de la región y cotas en cada punto

Un paso lícito que no cambia el signo de ninguna cara deja los dos puntos dentro o los dos fuera de la región.
Ahí valen las cotas del peso; si no, se pierde un orden, y eso sólo pasa en unos pocos puntos. -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V W : Type} [Fintype V] [Fintype W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Lo que hay que comprobar en cada familia -/

/-- Todas las formas de una red. -/
def mg_formas (R : Red V) : List (Cara V) := R.caras ++ R.muros ++ R.mallas

/-- Las que dependen de la etiqueta interior. -/
def mg_vivas (R : Red (Option V)) : List (Cara (Option V)) := (mg_formas R).filter fun F => F.c none ≠ 0

/-- Datos para sumar en la etiqueta interior un peso de la red R y quedarse en la red R'. -/
structure mg_Datos (R : Red (Option V)) (R' : Red V) (K : ℕ) : Prop where
  /-- La etiqueta interior está en una caja. -/
  caja : ∀ n y, 0 < n → R.dentro n y → |y none| ≤ (K:ℤ)*n
  /-- Las caras sin etiqueta interior están en la red de fuera. -/
  quietas : ∀ F ∈ R.caras, F.c none = 0 → ∀ n x, R'.dentro n x → 0 ≤ (mg_res F).en n x
  licito : ∀ s, R'.licito s → R.licito (pon 0 s)
  /-- Con las etiquetas de fuera quietas, cada cara y cada muro tienen un paso paralelo. -/
  paralelo : ∀ F ∈ R.caras ++ R.muros, F.c none ≠ 0 →
    ∃ p, R.licito (pon p fun _ => 0) ∧ F.sube (pon p fun _ => 0) = 0
  muros : ∀ F ∈ R.muros, F.c none = 0 → mg_res F ∈ R'.muros
  mallas : ∀ F ∈ R.mallas, F.c none = 0 → mg_res F ∈ R'.mallas
  cruces : ∀ F ∈ R.caras ++ R.muros, ∀ G ∈ R.caras ++ R.muros, (mg_cruce F G).c ≠ 0 → mg_cruce F G ∈ R'.mallas
  /-- El paso s se completa con uno de q, y el paso t con otro, de modo que en cada punto que no esté muy fuera
  uno de los dos sea paralelo a todas las caras cercanas: el del extremo inferior o el del superior. -/
  extremos : ∀ B : ℕ, ∃ P : ℕ, ∀ Q : ℕ, ∃ (M : ℤ) (N : ℕ), ∀ n ≥ N, ∀ x s t : V → ℤ, (∀ v, |s v| ≤ B) →
    (∀ v, |t v| ≤ B) → R'.licito s → R'.licito t → R'.dentro n x →
    (∀ W ∈ R'.muros, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0)) →
    ∃ p p' : ℤ, |p| ≤ P ∧ |p'| ≤ P ∧ R.licito (pon p s) ∧ R.licito (pon p' t) ∧
      ∀ q, (∀ F ∈ R.caras, -(Q:ℤ) ≤ F.en n (pon q x)) →
        (∀ F ∈ R.caras, F.c none ≠ 0 → F.en n (pon q x) ≤ Q → F.sube (pon p s) = 0) ∨
        ∀ F ∈ R.caras, F.c none ≠ 0 → F.en n (pon q x) ≤ Q → F.sube (pon p' t) = 0

/-- Las cotas de `Regular`, ya abiertas. -/
def mg_Cotas (R : Red W) (g : ℕ → (W → ℤ) → E) (k B : ℕ) (C : ℝ) (M : ℤ) (N : ℕ) : Prop :=
  ∀ n ≥ N, 0 < n → ∀ x : W → ℤ,
    (R.dentro n x → ‖g n x‖ ≤ C) ∧
    (∀ s : W → ℤ, (∀ v, |s v| ≤ B) → R.licito s → R.dentro n x → R.dentro (n+2) (fun v => x v + s v) →
      ‖avance s g n x‖ ≤ C/n) ∧
    (∀ s t : W → ℤ, (∀ v, |s v| ≤ B) → (∀ v, |t v| ≤ B) → R.licito s → R.licito t → R.dentro n x →
      R.dentro (n+2) (fun v => x v + s v) → R.dentro (n+2) (fun v => x v + t v) →
      R.dentro (n+4) (fun v => x v + s v + t v) →
      (∀ W ∈ R.muros, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0)) →
      ‖avance t (avance s g) n x‖ ≤ C/(n:ℝ)^2) ∧
    ((∀ i ≤ k, R.dentro (n+2*i) x) → (∀ W ∈ R.muros ++ R.mallas, M < |W.en n x|) →
      ‖(avance fun _ => 0)^[k] g n x‖ ≤ C/(n:ℝ)^3)

/-! ## 2. Dentro y fuera -/

/-- El peso, prolongado por cero fuera de la región. -/
def mg_H (R : Red W) (g : ℕ → (W → ℤ) → E) (n : ℕ) (y : W → ℤ) : E := if R.dentro n y then g n y else 0

variable {R : Red W} {g : ℕ → (W → ℤ) → E} {k B : ℕ} {C : ℝ} {M : ℤ} {N n : ℕ}

theorem mg_H1 {y : W → ℤ} (h : R.dentro n y) : mg_H R g n y = g n y := if_pos h
theorem mg_H0 {y : W → ℤ} (h : ¬ R.dentro n y) : mg_H R g n y = 0 := if_neg h

/-- Un paso lícito que no cambia el signo de ninguna cara no entra ni sale de la región. -/
theorem mg_dentroIff {m : ℕ} {y s : W → ℤ} (hl : R.licito s)
    (h : ∀ F ∈ R.caras, 0 ≤ F.en n y ↔ 0 ≤ F.en m fun v => y v + s v) :
    R.dentro n y ↔ R.dentro m fun v => y v + s v := by
  unfold Red.dentro
  refine and_congr (forall₂_congr h) (forall₂_congr fun π hπ => ?_)
  have e : ∑ v, π.1 v * (y v + s v) + π.2 = (∑ v, π.1 v * y v + π.2) + ∑ v, π.1 v * s v := by
    simp only [mul_add,sum_add_distrib]; ring
  rw [e]
  exact (Int.dvd_add_left (hl π hπ)).symm

theorem mg_signo {a b Q : ℤ} (h : |b-a| ≤ Q) (h' : Q < |a|) : 0 ≤ a ↔ 0 ≤ b := by
  rw [abs_le] at h
  rcases lt_abs.mp h' with h' | h' <;> constructor <;> intro _ <;> linarith [h.1,h.2]

/-- Una forma lejana tiene el mismo signo en toda la órbita. -/
theorem mg_signoLejos {L : List (Cara W)} {F : Cara W} (hF : F ∈ L) {T Q : ℕ} (hQ : mg_giro L * T ≤ Q) {j : ℕ}
    (hj : j ≤ T) {y y' : W → ℤ} (hy : ∀ v, |y' v - y v| ≤ T) (hl : (Q:ℤ) < |F.en n y|) :
    0 ≤ F.en n y ↔ 0 ≤ F.en (n+2*j) y' :=
  mg_signo ((mg_deriva hF (by exact_mod_cast hj) hy).trans hQ) hl

theorem mg_conmutaAvance (s t : W → ℤ) (f : ℕ → (W → ℤ) → E) (n : ℕ) (y : W → ℤ) :
    avance t (avance s f) n y = avance s (avance t f) n y := by
  have r : (fun v => y v + t v + s v) = fun v => y v + s v + t v := by funext v; ring
  simp only [avance,r]; abel

/-! ## 3. Cotas en un punto -/

theorem mg_pasoUno (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n) {y s : W → ℤ}
    (hs : ∀ v, |s v| ≤ B) (hl : R.licito s) (hi : R.dentro n y ↔ R.dentro (n+2) fun v => y v + s v) :
    ‖avance s (mg_H R g) n y‖ ≤ C/n := by
  by_cases hd : R.dentro n y
  · have e : avance s (mg_H R g) n y = avance s g n y := by simp only [avance,mg_H1 hd,mg_H1 (hi.mp hd)]
    rw [e]
    exact (h n hn hp y).2.1 s hs hl hd (hi.mp hd)
  · have e : avance s (mg_H R g) n y = 0 := by
      simp only [avance,mg_H0 hd,mg_H0 (mt hi.mpr hd),sub_zero]
    rw [e,norm_zero]; positivity

/-- Dos pasos con los cuatro puntos a la vez dentro o fuera. -/
theorem mg_pasoDos (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n) {y s t : W → ℤ}
    (hs : ∀ v, |s v| ≤ B) (ht : ∀ v, |t v| ≤ B) (hl : R.licito s) (hl' : R.licito t)
    (h1 : R.dentro n y ↔ R.dentro (n+2) fun v => y v + s v)
    (h2 : R.dentro n y ↔ R.dentro (n+2) fun v => y v + t v)
    (h3 : R.dentro n y ↔ R.dentro (n+4) fun v => y v + s v + t v)
    (hW : ∀ W ∈ R.muros, M < |W.en n y| ∨ (W.sube s = 0 ∧ W.sube t = 0)) :
    ‖avance t (avance s (mg_H R g)) n y‖ ≤ C/(n:ℝ)^2 := by
  have r : (fun v => y v + t v + s v) = fun v => y v + s v + t v := by funext v; ring
  by_cases hd : R.dentro n y
  · have e : avance t (avance s (mg_H R g)) n y = avance t (avance s g) n y := by
      simp only [avance,r,mg_H1 hd,mg_H1 (h1.mp hd),mg_H1 (h2.mp hd)]
      rw [mg_H1 (h3.mp hd)]
    rw [e]
    exact (h n hn hp y).2.2.1 s t hs ht hl hl' hd (h1.mp hd) (h2.mp hd) (h3.mp hd) hW
  · have e : avance t (avance s (mg_H R g)) n y = 0 := by
      simp only [avance,r,mg_H0 hd,mg_H0 (mt h1.mpr hd),mg_H0 (mt h2.mpr hd)]
      rw [mg_H0 (mt h3.mpr hd)]; simp only [sub_zero]
    rw [e,norm_zero]; positivity

/-- Dos pasos, si el primero no entra ni sale: se pierde un orden. -/
theorem mg_pasoMedio (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n) {y s t : W → ℤ}
    (hs : ∀ v, |s v| ≤ B) (hl : R.licito s) (h1 : R.dentro n y ↔ R.dentro (n+2) fun v => y v + s v)
    (h2 : R.dentro (n+2) (fun v => y v + t v) ↔ R.dentro (n+2+2) fun v => y v + t v + s v) :
    ‖avance t (avance s (mg_H R g)) n y‖ ≤ 2*C/n := by
  have q1 := mg_pasoUno h hC hn hp hs hl h1
  have q2 := mg_pasoUno h hC (n := n+2) (by omega) (by omega) hs hl h2
  have d : C/((n+2:ℕ):ℝ) ≤ C/n := by
    have := masDiv (k := 1) hC hp 2
    rwa [pow_one,pow_one] at this
  calc _ ≤ C/n + C/n := (norm_sub_le _ _).trans (add_le_add (q2.trans d) q1)
    _ = _ := by ring

theorem mg_difIgual {a b : ℕ → E} (k : ℕ) :
    ∀ i, (∀ j ≤ k, a (i+j) = b (i+j)) → dif1^[k] a i = dif1^[k] b i := by
  induction k with
  | zero => exact fun i h => h 0 le_rfl
  | succ k ih =>
    intro i h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dif1,dif1,ih i fun j hj => h j (by omega),
      ih (i+1) fun j hj => by rw [add_right_comm,add_assoc]; exact h (j+1) (by omega)]

/-- Los k pasos quietos con todos los tableros a la vez dentro o fuera. -/
theorem mg_pasoQuieto (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n) {y : W → ℤ}
    (hi : ∀ i ≤ k, (R.dentro n y ↔ R.dentro (n+2*i) y)) (hW : ∀ W ∈ R.muros ++ R.mallas, M < |W.en n y|) :
    ‖dif1^[k] (fun i => mg_H R g (n+2*i) y) 0‖ ≤ C/(n:ℝ)^3 := by
  by_cases hd : R.dentro n y
  · rw [mg_difIgual (b := fun i => g (n+2*i) y) k 0 fun j hj => by
      rw [Nat.zero_add]; exact mg_H1 ((hi j hj).mp hd),← quietoCero]
    exact (h n hn hp y).2.2.2 (fun i hk => (hi i hk).mp hd) hW
  · have := difCota (a := fun i => mg_H R g (n+2*i) y) (A := 0) (K := k)
      (fun i hk => by simp only [mg_H0 (mt (hi i hk).mpr hd),norm_zero,le_refl]) k 0 (by omega)
    rw [mul_zero] at this
    exact this.trans (by positivity)

/-! ## 4. La suma y sus diferencias -/

/-- Suma en la etiqueta interior. -/
def mg_S (G : ℕ → (Option V → ℤ) → E) (n : ℕ) (x : V → ℤ) : E := ∑ᶠ q : ℤ, G n (pon q x)

theorem mg_avanceS {G : ℕ → (Option V → ℤ) → E}
    (hG : ∀ n, 0 < n → ∀ x, (Function.support fun q => G n (pon q x)).Finite) (p : ℤ) (s : V → ℤ) :
    ∀ n, 0 < n → ∀ x, (Function.support fun q => avance (pon p s) G n (pon q x)).Finite ∧
      avance s (mg_S G) n x = mg_S (avance (pon p s) G) n x := by
  intro n hn x
  have e : (fun q => avance (pon p s) G n (pon q x)) =
      fun q => G (n+2) (pon (q+p) fun v => x v + s v) - G n (pon q x) := by
    funext q; simp only [avance,mg_ponMas]
  have h1 := hG n hn x
  have h2 := hG (n+2) (by omega) fun v => x v + s v
  refine ⟨by rw [e]; exact mg_finita h1 h2 p,?_⟩
  unfold mg_S
  rw [e]
  exact mg_corre h1 h2 p

theorem mg_avanceSS {G : ℕ → (Option V → ℤ) → E}
    (hG : ∀ n, 0 < n → ∀ x, (Function.support fun q => G n (pon q x)).Finite) (p p' : ℤ) (s t : V → ℤ)
    (hn : 0 < n) (x : V → ℤ) :
    avance t (avance s (mg_S G)) n x = mg_S (avance (pon p' t) (avance (pon p s) G)) n x := by
  have h := mg_avanceS hG p s
  rw [← (mg_avanceS (fun n hn x => (h n hn x).1) p' t n hn x).2]
  simp only [avance] at h ⊢
  rw [(h (n+2) (by omega) _).2,(h n hn x).2]

theorem mg_quieta {G : ℕ → (Option V → ℤ) → E}
    (hG : ∀ n, 0 < n → ∀ x, (Function.support fun q => G n (pon q x)).Finite) (L : List ℤ) (hn : 0 < n)
    (x : V → ℤ) : (avance fun _ => 0)^[L.length] (mg_S G) n x =
      ∑ᶠ q, mg_saltos L (fun i q => G (n+2*i) (pon q x)) 0 q := by
  rw [quietoCero,(mg_sumaSaltos (a := fun i q => G (n+2*i) (pon q x)) (fun i => hG _ (by omega) x) L 0).2]
  rfl

end
end ReinasTercero
