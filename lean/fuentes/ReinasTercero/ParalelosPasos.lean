import ReinasTercero.ParalelosFormas

/-!
# Desplazamientos paralelos, 2: listas de pasos, traslación y órbitas

La diferencia iterada de una suma sobre todo el retículo es la suma de los pasos de una lista cualquiera, en
cualquier orden. Un paso que en cada cara cercana no cambia nada deja los puntos a la vez dentro o fuera de la
región, y entonces las cotas del peso regular valen también para el peso extendido por cero.
-/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-! ## 1. Listas de pasos -/

/-- Los pasos de una lista, uno tras otro. -/
def pa_D (L : List (V → ℤ)) (f : ℕ → (V → ℤ) → ℝ) : ℕ → (V → ℤ) → ℝ := L.foldr avance f

theorem pa_conmuta (s t : V → ℤ) (f : ℕ → (V → ℤ) → ℝ) : avance s (avance t f) = avance t (avance s f) := by
  funext n x
  have r : (fun v => x v + s v + t v) = fun v => x v + t v + s v := by funext v; ring
  simp only [avance,r]; ring

instance pa_izquierda : LeftCommutative (avance (V := V) (E := ℝ)) := ⟨pa_conmuta⟩

theorem pa_permuta {L L' : List (V → ℤ)} (h : L.Perm L') (f : ℕ → (V → ℤ) → ℝ) : pa_D L f = pa_D L' f :=
  h.foldr_eq f

theorem pa_junta (L L' : List (V → ℤ)) (f : ℕ → (V → ℤ) → ℝ) : pa_D (L++L') f = pa_D L (pa_D L' f) :=
  List.foldr_append

theorem pa_ceros (k : ℕ) (f : ℕ → (V → ℤ) → ℝ) :
    pa_D (List.replicate k fun _ => 0) f = (avance fun _ => 0)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',← ih]; rfl

/-- Los puntos de la órbita: i pasos después, con cada etiqueta movida i B como mucho. -/
theorem pa_orbita {B : ℕ} (L : List (V → ℤ)) (hL : ∀ s ∈ L, ∀ v, |s v| ≤ B) (f : ℕ → (V → ℤ) → ℝ) (ε : ℝ) :
    ∀ n x, (∀ i ≤ L.length, ∀ y : V → ℤ, (∀ v, |y v - x v| ≤ (i:ℤ)*B) → |f (n+2*i) y| ≤ ε) →
      |pa_D L f n x| ≤ 2^L.length*ε := by
  induction L with
  | nil => intro n x h; simpa [pa_D] using h 0 le_rfl x (by simp)
  | cons s L ih =>
    intro n x h
    have hL' := fun t ht => hL t (List.mem_cons_of_mem s ht)
    have h1 := ih hL' (n+2) (fun v => x v + s v) fun i hi y hy => by
      have := h (i+1) (by simp only [List.length_cons]; omega) y fun v => by
        have a1 := abs_add_le (y v - (x v + s v)) (s v)
        have a2 := hL s List.mem_cons_self v
        rw [show y v - (x v + s v) + s v = y v - x v by ring] at a1
        push_cast
        linarith [hy v]
      rwa [show n+2*(i+1) = n+2+2*i by ring] at this
    have h2 := ih hL' n x fun i hi y hy => h i (by simp only [List.length_cons]; omega) y hy
    calc |pa_D L f (n+2) (fun v => x v + s v) - pa_D L f n x|
        ≤ 2^L.length*ε + 2^L.length*ε := (abs_sub _ _).trans (add_le_add h1 h2)
      _ = _ := by rw [List.length_cons,pow_succ]; ring

/-! ## 2. Traslación -/

/-- Soporte finito en cada tablero. -/
def pa_Fin (f : ℕ → (V → ℤ) → ℝ) : Prop := ∀ n, 0 < n → (Function.support (f n)).Finite

def pa_mueve (s : V → ℤ) : (V → ℤ) ≃ (V → ℤ) := Equiv.addRight s

theorem pa_finMueve {f : ℕ → (V → ℤ) → ℝ} (h : pa_Fin f) (s : V → ℤ) {n : ℕ} (hn : 0 < n) :
    (Function.support fun x : V → ℤ => f n fun v => x v + s v).Finite :=
  ((h n hn).preimage (pa_mueve s).injective.injOn).subset fun _ hx => hx

theorem pa_finAvance {f : ℕ → (V → ℤ) → ℝ} (h : pa_Fin f) (s : V → ℤ) : pa_Fin (avance s f) := fun n hn =>
  ((pa_finMueve h s (by omega : 0 < n+2)).union (h n hn)).subset (Function.support_sub _ _)

theorem pa_finD {f : ℕ → (V → ℤ) → ℝ} (h : pa_Fin f) (L : List (V → ℤ)) : pa_Fin (pa_D L f) := by
  induction L with
  | nil => exact h
  | cons s L ih => exact pa_finAvance ih s

/-- La suma en todo el retículo no cambia al trasladar. -/
theorem pa_sumaAvance {f : ℕ → (V → ℤ) → ℝ} (h : pa_Fin f) (s : V → ℤ) {n : ℕ} (hn : 0 < n) :
    ∑ᶠ x, avance s f n x = ∑ᶠ x, f (n+2) x - ∑ᶠ x, f n x := by
  rw [← finsum_comp_equiv (pa_mueve s) (f := f (n+2))]
  exact finsum_sub_distrib (pa_finMueve h s (by omega)) (h n hn)

/-- TRASLACIÓN. La diferencia iterada de la suma es la suma de los pasos de cualquier lista de esa longitud. -/
theorem pa_traslada {f : ℕ → (V → ℤ) → ℝ} (h : pa_Fin f) (L : List (V → ℤ)) :
    ∀ n, 0 < n → dif2^[L.length] (fun n => ∑ᶠ x, f n x) n = ∑ᶠ x, pa_D L f n x := by
  induction L with
  | nil => intro n _; rfl
  | cons s L ih =>
    intro n hn
    rw [List.length_cons,Function.iterate_succ_apply']
    calc _ = ∑ᶠ x, pa_D L f (n+2) x - ∑ᶠ x, pa_D L f n x := by rw [dif2,ih _ (by omega),ih _ hn]
      _ = _ := (pa_sumaAvance (pa_finD h L) s hn).symm

/-! ## 3. El peso extendido por cero -/

def pa_f (R : Red V) (g : ℕ → (V → ℤ) → ℝ) (n : ℕ) (x : V → ℤ) : ℝ := if R.dentro n x then g n x else 0

variable {R : Red V} {g : ℕ → (V → ℤ) → ℝ}

theorem pa_fDentro {n : ℕ} {x : V → ℤ} (h : R.dentro n x) : pa_f R g n x = g n x := if_pos h

theorem pa_fFuera {n : ℕ} {x : V → ℤ} (h : ¬ R.dentro n x) : pa_f R g n x = 0 := if_neg h

/-- Un paso lícito que no cambia el signo de ninguna cara deja los dos puntos a la vez dentro o fuera. -/
theorem pa_dentroPaso {n : ℕ} {x s : V → ℤ} (hs : R.licito s)
    (h : ∀ H ∈ R.caras, 0 ≤ H.en (n+2) (fun v => x v + s v) ↔ 0 ≤ H.en n x) :
    R.dentro (n+2) (fun v => x v + s v) ↔ R.dentro n x := by
  refine and_congr (forall₂_congr h) (forall₂_congr fun π hπ => ?_)
  have e : ∑ v, π.1 v*(x v + s v) + π.2 = (∑ v, π.1 v*x v + π.2) + ∑ v, π.1 v*s v := by
    simp only [mul_add,sum_add_distrib]; ring
  rw [e]
  exact (Int.dvd_add_left (hs π hπ))

theorem pa_uno {n : ℕ} {x s : V → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (h : R.dentro (n+2) (fun v => x v + s v) ↔ R.dentro n x) (hr : R.dentro n x → |avance s g n x| ≤ C) :
    |avance s (pa_f R g) n x| ≤ C := by
  by_cases h0 : R.dentro n x
  · have := hr h0
    simpa only [avance,pa_fDentro h0,pa_fDentro (h.mpr h0)] using this
  · simpa only [avance,pa_fFuera h0,pa_fFuera (fun h' => h0 (h.mp h')),sub_self,abs_zero] using hC

theorem pa_dos {n : ℕ} {x s : V → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (h : R.dentro (n+2) (fun v => x v + s v) ↔ R.dentro n x)
    (h' : R.dentro (n+4) (fun v => x v + s v + s v) ↔ R.dentro (n+2) fun v => x v + s v)
    (hr : R.dentro n x → |avance s (avance s g) n x| ≤ C) : |avance s (avance s (pa_f R g)) n x| ≤ C := by
  by_cases h0 : R.dentro n x
  · have h1 := h.mpr h0
    have h2 := h'.mpr h1
    have := hr h0
    have e (f : ℕ → (V → ℤ) → ℝ) : avance s (avance s f) n x =
        f (n+4) (fun v => x v + s v + s v) - f (n+2) (fun v => x v + s v) -
          (f (n+2) (fun v => x v + s v) - f n x) := rfl
    rw [e,pa_fDentro h0,pa_fDentro h1,pa_fDentro h2,← e]
    exact this
  · have h1 := fun a => h0 (h.mp a)
    have h2 := fun a => h1 (h'.mp a)
    have e : avance s (avance s (pa_f R g)) n x =
        pa_f R g (n+4) (fun v => x v + s v + s v) - pa_f R g (n+2) (fun v => x v + s v) -
          (pa_f R g (n+2) (fun v => x v + s v) - pa_f R g n x) := rfl
    rw [e,pa_fFuera h0,pa_fFuera h1,pa_fFuera h2]
    simpa using hC

theorem pa_difIgual {a b : ℕ → ℝ} (k : ℕ) :
    ∀ j, (∀ i ≤ k, a (j+i) = b (j+i)) → dif1^[k] a j = dif1^[k] b j := by
  induction k with
  | zero => intro j h; exact h 0 le_rfl
  | succ k ih =>
    intro j h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dif1,dif1,
      ih (j+1) (fun i hi => by have := h (i+1) (by omega); rwa [show j+(i+1) = j+1+i by ring] at this),
      ih j fun i hi => h i (by omega)]

theorem pa_difCero (k : ℕ) (j : ℕ) : dif1^[k] (fun _ => (0:ℝ)) j = 0 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',dif1,ih,ih,sub_self]

theorem pa_quieto {n k : ℕ} {x : V → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ≤ k, (R.dentro (n+2*i) x ↔ R.dentro n x))
    (hr : R.dentro n x → |(avance fun _ => 0)^[k] g n x| ≤ C) :
    |(avance fun _ => 0)^[k] (pa_f R g) n x| ≤ C := by
  rw [quietoCero] at hr ⊢
  by_cases h0 : R.dentro n x
  · rw [pa_difIgual (b := fun i => g (n+2*i) x) k 0 fun i hi => ?_]
    · exact hr h0
    · rw [Nat.zero_add]; exact pa_fDentro ((h i hi).mpr h0)
  · rw [pa_difIgual (b := fun _ => 0) k 0 fun i hi => ?_,pa_difCero,abs_zero]
    · exact hC
    · rw [Nat.zero_add]; exact pa_fFuera fun a => h0 ((h i hi).mp a)

end
end ReinasTercero
