import ReinasFormulas.MuestrasB

/-! # Muestras, parte C: el lema central de las tablas regulares

La segunda diferencia en un mismo tablero sale de restar dos diferencias de dos pasos desde el tablero de lado
3n − 2: la de (p, p) y la de (p − e, p + e), con p = (1, 1) y e la dirección de la línea. El muro que corre a lo
largo de la línea es paralelo a los tres desplazamientos; los demás tienen cerca un número acotado de casillas
de cada línea. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {n : ℕ}

/-! ## 1. En una casilla -/

/-- El muro se mueve con los tres desplazamientos. -/
def mu_sigue (F : Fam) (W : Cara Bool) : Prop :=
  W.sube (fun _ => 1) = 0 ∧ W.sube (fun b => 1 - mu_e F b) = 0 ∧ W.sube (fun b => 1 + mu_e F b) = 0

/-- Los pasos son de una casilla. -/
theorem mu_eCota (F : Fam) (b : Bool) : -1 ≤ mu_e F b ∧ mu_e F b ≤ 1 := by
  cases F <;> cases b <;> simp [mu_e]

/-- La segunda diferencia desde el tablero m: O(1/m) siempre y O(1/m²) lejos de los muros que la cortan. -/
theorem mu_punto {L : List (Cara Bool)} {f : ℕ → (Bool → ℤ) → ℝ} {C : ℝ} {M : ℤ} {m : ℕ} {y : Bool → ℤ}
    (F : Fam)
    (h1 : ∀ s : Bool → ℤ, (∀ v, |s v| ≤ ((2:ℕ):ℤ)) → (redCasilla L).licito s → (redCasilla L).dentro m y →
      (redCasilla L).dentro (m+2) (fun v => y v + s v) → ‖avance s f m y‖ ≤ C/m)
    (h2 : ∀ s t : Bool → ℤ, (∀ v, |s v| ≤ ((2:ℕ):ℤ)) → (∀ v, |t v| ≤ ((2:ℕ):ℤ)) → (redCasilla L).licito s →
      (redCasilla L).licito t → (redCasilla L).dentro m y → (redCasilla L).dentro (m+2) (fun v => y v + s v) →
      (redCasilla L).dentro (m+2) (fun v => y v + t v) →
      (redCasilla L).dentro (m+4) (fun v => y v + s v + t v) →
      (∀ W ∈ (redCasilla L).muros, M < |W.en m y| ∨ (W.sube s = 0 ∧ W.sube t = 0)) →
      ‖avance t (avance s f) m y‖ ≤ C/(m:ℝ)^2)
    (hy : ∀ b, 0 ≤ y b ∧ y b < m) :
    |mu_dos F (f (m+2)) y| ≤ 4*C/m ∧ ((∀ W ∈ (redCasilla L).muros, M < |W.en m y| ∨ mu_sigue F W) →
      |mu_dos F (f (m+2)) y| ≤ 2*C/(m:ℝ)^2) := by
  have hl (s : Bool → ℤ) : (redCasilla L).licito s := fun π hπ => absurd hπ List.not_mem_nil
  have hd {q : ℕ} {z : Bool → ℤ} (hz : ∀ b, 0 ≤ z b ∧ z b < q) : (redCasilla L).dentro q z :=
    (dentroCasilla L q z).mpr ⟨hz false,hz true⟩
  have d0 := hd hy
  have c0 : ∀ v : Bool, |(1:ℤ)| ≤ ((2:ℕ):ℤ) := fun _ => by norm_num
  have c1 (b : Bool) : |1 - mu_e F b| ≤ ((2:ℕ):ℤ) := by
    have := mu_eCota F b; rw [abs_le]; push_cast; constructor <;> omega
  have c2 (b : Bool) : |1 + mu_e F b| ≤ ((2:ℕ):ℤ) := by
    have := mu_eCota F b; rw [abs_le]; push_cast; constructor <;> omega
  have a0 : (redCasilla L).dentro (m+2) fun v => y v + 1 := hd fun b => by have := hy b; push_cast; omega
  have a1 : (redCasilla L).dentro (m+2) fun v => y v + (1 - mu_e F v) := hd fun b => by
    have := hy b; have := mu_eCota F b; push_cast; omega
  have a2 : (redCasilla L).dentro (m+2) fun v => y v + (1 + mu_e F v) := hd fun b => by
    have := hy b; have := mu_eCota F b; push_cast; omega
  constructor
  · have q0 := h1 (fun _ => 1) c0 (hl _) d0 a0
    have q1 := h1 (fun b => 1 - mu_e F b) c1 (hl _) d0 a1
    have q2 := h1 (fun b => 1 + mu_e F b) c2 (hl _) d0 a2
    rw [Real.norm_eq_abs,abs_le] at q0 q1 q2
    have e : mu_dos F (f (m+2)) y = avance (fun b => 1 - mu_e F b) f m y +
        avance (fun b => 1 + mu_e F b) f m y - 2 * avance (fun _ => 1) f m y := by
      simp only [mu_dos,avance]; ring
    rw [e,mul_div_assoc,abs_le]
    constructor <;> linarith [q0.1,q0.2,q1.1,q1.2,q2.1,q2.2]
  · intro hW
    have b0 : (redCasilla L).dentro (m+4) fun v => y v + 1 + 1 := hd fun b => by have := hy b; push_cast; omega
    have b1 : (redCasilla L).dentro (m+4) fun v => y v + (1 - mu_e F v) + (1 + mu_e F v) := hd fun b => by
      have := hy b; push_cast; omega
    have q0 := h2 (fun _ => 1) (fun _ => 1) c0 c0 (hl _) (hl _) d0 a0 a0 b0 fun W h =>
      (hW W h).imp id fun k => ⟨k.1,k.1⟩
    have q1 := h2 (fun b => 1 - mu_e F b) (fun b => 1 + mu_e F b) c1 c2 (hl _) (hl _) d0 a1 a2 b1 fun W h =>
      (hW W h).imp id fun k => k.2
    rw [Real.norm_eq_abs,abs_le] at q0 q1
    have r : (fun v => y v + (1 + mu_e F v) + (1 - mu_e F v)) = fun v => y v + 1 + 1 := by funext v; ring
    have e : mu_dos F (f (m+2)) y = avance (fun _ => 1) (avance (fun _ => 1) f) m y -
        avance (fun b => 1 + mu_e F b) (avance (fun b => 1 - mu_e F b) f) m y := by
      simp only [mu_dos,avance,r]; ring
    rw [e,mul_div_assoc,abs_le]
    constructor <;> linarith [q0.1,q0.2,q1.1,q1.2]

/-! ## 2. Las casillas malas de una línea -/

/-- Un conjunto de números a distancia D unos de otros tiene D + 1 como mucho. -/
theorem mu_pocos {S : Finset ℕ} {D : ℕ} (h : ∀ t ∈ S, ∀ t' ∈ S, t ≤ t' + D) : S.card ≤ D+1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · refine (card_le_card (t := Icc (S.min' hS) (S.min' hS + D)) fun t ht => ?_).trans
      (by rw [Nat.card_Icc]; omega)
    exact mem_Icc.mpr ⟨S.min'_le t ht,h t ht _ (S.min'_mem hS)⟩

/-- Un muro sigue a la línea o tiene cerca un número acotado de sus casillas. -/
theorem mu_muros {L : List (Cara Bool)} (F : Fam) {W : Cara Bool} (hW : W ∈ (redCasilla L).muros) {m : ℕ}
    (hm : m + 2 = 3*n) {v M : ℤ} (hM : 0 ≤ M) : mu_sigue F W ∨ ∀ t t' : ℕ,
      (∀ b, 0 ≤ mu_x F v t b ∧ mu_x F v t b < m) → (∀ b, 0 ≤ mu_x F v t' b ∧ mu_x F v t' b < m) →
      |W.en m (mu_x F v t)| ≤ M → |W.en m (mu_x F v t')| ≤ M → (t:ℤ) ≤ t' + (2*M+2) := by
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hW
  have k (W : Cara Bool) (h : ∀ t t' : ℕ,
      ((0 ≤ mu_x F v t false ∧ mu_x F v t false < m) ∧ 0 ≤ mu_x F v t true ∧ mu_x F v t true < m) →
      ((0 ≤ mu_x F v t' false ∧ mu_x F v t' false < m) ∧ 0 ≤ mu_x F v t' true ∧ mu_x F v t' true < m) →
      (-M ≤ W.c true * mu_x F v t true + W.c false * mu_x F v t false + W.a * m + W.b ∧
        W.c true * mu_x F v t true + W.c false * mu_x F v t false + W.a * m + W.b ≤ M) →
      (-M ≤ W.c true * mu_x F v t' true + W.c false * mu_x F v t' false + W.a * m + W.b ∧
        W.c true * mu_x F v t' true + W.c false * mu_x F v t' false + W.a * m + W.b ≤ M) →
      (t:ℤ) ≤ t' + (2*M+2)) : ∀ t t' : ℕ,
      (∀ b, 0 ≤ mu_x F v t b ∧ mu_x F v t b < m) → (∀ b, 0 ≤ mu_x F v t' b ∧ mu_x F v t' b < m) →
      |W.en m (mu_x F v t)| ≤ M → |W.en m (mu_x F v t')| ≤ M → (t:ℤ) ≤ t' + (2*M+2) := by
    intro t t' a a' b b'
    unfold Cara.en afin at b b'
    rw [Fintype.sum_bool,abs_le] at b b'
    exact h t t' ⟨a false,a true⟩ ⟨a' false,a' true⟩ b b'
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl <;> cases F
  case inl.D => left; simp [mu_sigue,Cara.sube,mu_e]
  case inr.inr.inr.inl.A => left; simp [mu_sigue,Cara.sube,mu_e]
  all_goals
    right
    refine k _ fun t t' a a' b b' => ?_
    simp only [mu_x,ma_Casilla,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,Pi.add_apply] at a a' b b'
    omega

/-- Fuera del tablero la tabla prolongada vale cero. -/
theorem mu_fuera (T : ∀ n, Fin n → Fin n → ℝ) {m : ℕ} {x : Bool → ℤ} (h : ∃ b, x b < 0 ∨ (m:ℤ) ≤ x b) :
    tablaZ T m x = 0 := by
  unfold tablaZ
  refine dif_neg fun a => ?_
  obtain ⟨b,hb⟩ := h
  cases b <;> omega

end
end ReinasTercero
