import Mathlib.Tactic.Linarith
import ReinasPF.Enunciados
import ReinasPF.Figuras36

/-!
# Puntos 5 y 6 del plan · pruebas

Parte G: aritmética lineal sobre las sumas de la lista de grupos. Parte E: la suma de las colocaciones se corta
en m = (n − 1)/a; la suma cortada tiene fórmula cerrada por inducción; cada clase de n es una identidad
polinómica. E3 está en `PF/Figuras36.lean`, generado.
-/

namespace ReinasPF
open ReinasFiguras

/-! ## Parte G -/

theorem suma_ganancia (l : List (Nat × Nat)) :
    (l.map (fun g => ganancia20 g.1 g.2)).sum =
      20 * (l.map (fun g => (g.1 : Int))).sum - 40 * l.length + (l.map (fun g => mu20 g.2)).sum +
        10 * (l.map (fun g => salidas g.1 g.2)).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ganancia20] at ih ⊢
    push_cast
    omega

theorem suma_cota (l : List (Nat × Nat)) (h : ∀ g ∈ l, 1 ≤ g.1 ∧ g.2 ≤ 4) :
    (l.map (fun g => ganancia20 g.1 g.2)).sum ≥ 5 * (l.map (fun g => (g.1 : Int))).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hg := h g (by simp)
    have hl := ih (fun g' hg' => h g' (by simp [hg']))
    have hb : ganancia20 g.1 g.2 ≥ 5 * (g.1 : Int) := by
      obtain ⟨a, b⟩ := g
      simp only at hg ⊢
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl <;>
        by_cases ha : a = 1 <;> simp [ganancia20, salidas, mu20, ha] <;> omega
    omega

theorem suma_sitios (l : List (Nat × Nat)) (h : ∀ g ∈ l, 1 ≤ g.1 ∧ g.2 ≤ 4) :
    (l.map (fun g => (g.1 : Int))).sum ≥ l.length ∧ (l.map (fun g => mu20 g.2)).sum ≥ 0 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hg := h g (by simp)
    have hl := ih (fun g' hg' => h g' (by simp [hg']))
    have hm : mu20 g.2 ≥ 0 := by
      obtain ⟨a, b⟩ := g
      simp only at hg ⊢
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
    push_cast
    omega

theorem g1 : G1 := by
  intro E
  have h1 := E.coste
  have h2 := E.rango
  have h3 := E.extremos
  rw [suma_ganancia]
  simp only [Esqueleto.x]
  omega

theorem g2 : G2 := by
  refine ⟨fun a b ha hb => ?_, fun E => ?_⟩
  · have := suma_cota [(a, b)] (by simp [ha, hb])
    simpa using this
  · have h1 := g1 E
    have h2 := suma_cota E.grupos E.validos
    simp only [Esqueleto.q, Esqueleto.x] at *
    omega

theorem g3 : G3 := by
  intro E
  have h1 := E.coste
  have h2 := E.rango
  have h4 := E.no_neg
  have h5 := (g2.2 E)
  have h6 := suma_sitios E.grupos E.validos
  simp only [Esqueleto.q, Esqueleto.x] at *
  omega

theorem g4 : G4 := by
  intro E
  have h1 := g2.2 E
  have h2 := g3 E
  have h3 := E.no_neg
  simp only [Esqueleto.q, Esqueleto.x] at *
  omega

theorem g5 : G5 := by
  intro E
  have h1 := E.coste
  simp only [Esqueleto.q] at *
  omega

theorem g6 : G6 := by
  intro q hq
  omega

theorem parteG : ParteG := ⟨g1, g2, g3, g4, g5, g6⟩

/-! ## Parte E -/

theorem suma_congr (m : Nat) (g g' : Nat → Int) (h : ∀ s, 1 ≤ s → s ≤ m → g s = g' s) :
    sumaHasta m g = sumaHasta m g' := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumaHasta]
    rw [ih (fun s h1 h2 => h s h1 (by omega)), h (m + 1) (by omega) (by omega)]

theorem suma_corte (m : Nat) (g : Nat → Int) :
    ∀ N, m ≤ N → (∀ s, m < s → s ≤ N → g s = 0) → sumaHasta N g = sumaHasta m g := by
  intro N
  induction N with
  | zero =>
    intro hm _
    have : m = 0 := by omega
    subst this
    rfl
  | succ N ih =>
    intro hm h0
    by_cases hmN : m = N + 1
    · subst hmN
      rfl
    · simp only [sumaHasta]
      rw [ih (by omega) (fun s h1 h2 => h0 s h1 (by omega)), h0 (N + 1) (by omega) (Nat.le_refl _)]
      omega

theorem suma_cerrada (a b : Nat) (n : Int) (m : Nat) :
    6 * sumaHasta m (fun s => (n - a * s) * (n - b * s)) =
      6 * n ^ 2 * m - 3 * (a + b) * n * m * (m + 1) + a * b * m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp [sumaHasta]
  | succ m ih =>
    simp only [sumaHasta]
    push_cast at ih ⊢
    linarith

theorem col_corte (a b n m t : Nat) (ha : 1 ≤ a) (hb : b ≤ a) (ht : t < a) (hn : n = a * m + t + 1) :
    colocaciones a b n =
      (n : Int) ^ 2 + 2 * sumaHasta m (fun s => ((n : Int) - a * s) * ((n : Int) - b * s)) := by
  unfold colocaciones
  have hma : m ≤ a * m := Nat.le_mul_of_pos_left m ha
  rw [suma_corte m _ n (by omega)]
  · congr 2
    apply suma_congr
    intro s h1 h2
    have e1 : a * s ≤ a * m := Nat.mul_le_mul_left a h2
    have e2 : b * s ≤ a * s := Nat.mul_le_mul_right s hb
    have p1 : (0 : Int) ≤ (n : Int) - a * s := by
      have : ((a * s : Nat) : Int) ≤ (n : Int) := by omega
      push_cast at this
      omega
    have p2 : (0 : Int) ≤ (n : Int) - b * s := by
      have : ((b * s : Nat) : Int) ≤ (n : Int) := by omega
      push_cast at this
      omega
    simp only [pos, if_pos p1, if_pos p2]
  · intro s h1 h2
    have e1 : a * (m + 1) ≤ a * s := Nat.mul_le_mul_left a h1
    have e3 : a * (m + 1) = a * m + a := by rw [Nat.mul_succ]
    have p1 : (n : Int) - a * s ≤ 0 := by
      have : (n : Int) ≤ ((a * s : Nat) : Int) := by omega
      push_cast at this
      omega
    have hp : pos ((n : Int) - a * s) = 0 := by
      unfold pos
      split <;> omega
    show pos ((n : Int) - a * s) * pos ((n : Int) - b * s) = 0
    rw [hp, Int.zero_mul]

theorem descomponer (a n : Nat) (ha : 1 ≤ a) (hn : 1 ≤ n) : ∃ m t, t < a ∧ n = a * m + t + 1 :=
  ⟨(n - 1) / a, (n - 1) % a, Nat.mod_lt _ (by omega), by
    have := Nat.div_add_mod (n - 1) a
    omega⟩

theorem c11 (n : Nat) : 3 * colocaciones 1 1 n = 2 * (n : Int) ^ 3 + n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · obtain ⟨m, t, ht, rfl⟩ := descomponer 1 n (by decide) hn
    have ht0 : t = 0 := by omega
    subst ht0
    have hS := suma_cerrada 1 1 ((1 * m + 0 + 1 : Nat) : Int) m
    rw [col_corte 1 1 _ m 0 (by decide) (by decide) (by decide) rfl]
    push_cast at hS ⊢
    linarith

theorem c22 (n : Nat) : 3 * colocaciones 2 2 n = (n : Int) ^ 3 + 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · obtain ⟨m, t, ht, rfl⟩ := descomponer 2 n (by decide) hn
    have hS := suma_cerrada 2 2 ((2 * m + t + 1 : Nat) : Int) m
    rw [col_corte 2 2 _ m t (by decide) (by decide) ht rfl]
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> push_cast at hS ⊢ <;> linarith

theorem c21 (n : Nat) :
    (n % 2 = 0 → 12 * colocaciones 2 1 n = 5 * (n : Int) ^ 3 + 4 * n) ∧
    (n % 2 = 1 → 12 * colocaciones 2 1 n = 5 * (n : Int) ^ 3 + 7 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · obtain ⟨m, t, ht, rfl⟩ := descomponer 2 n (by decide) hn
    have hS := suma_cerrada 2 1 ((2 * m + t + 1 : Nat) : Int) m
    rw [col_corte 2 1 _ m t (by decide) (by decide) ht rfl]
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      push_cast at hS ⊢
      linarith
    · refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      push_cast at hS ⊢
      linarith

theorem c31 (n : Nat) :
    (n % 3 = 0 → 27 * colocaciones 3 1 n = 8 * (n : Int) ^ 3 + 9 * n) ∧
    (n % 3 = 1 → 27 * colocaciones 3 1 n = 8 * (n : Int) ^ 3 + 21 * n - 2) ∧
    (n % 3 = 2 → 27 * colocaciones 3 1 n = 8 * (n : Int) ^ 3 + 21 * n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · obtain ⟨m, t, ht, rfl⟩ := descomponer 3 n (by decide) hn
    have hS := suma_cerrada 3 1 ((3 * m + t + 1 : Nat) : Int) m
    rw [col_corte 3 1 _ m t (by decide) (by decide) ht rfl]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_, fun h => absurd h (by omega)⟩
      push_cast at hS ⊢
      linarith
    · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ?_⟩
      push_cast at hS ⊢
      linarith
    · refine ⟨fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      push_cast at hS ⊢
      linarith

theorem c32 (n : Nat) :
    (n % 3 = 0 → 27 * colocaciones 3 2 n = 7 * (n : Int) ^ 3 + 18 * n) ∧
    (n % 3 = 1 → 27 * colocaciones 3 2 n = 7 * (n : Int) ^ 3 + 24 * n - 4) ∧
    (n % 3 = 2 → 27 * colocaciones 3 2 n = 7 * (n : Int) ^ 3 + 24 * n + 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · obtain ⟨m, t, ht, rfl⟩ := descomponer 3 n (by decide) hn
    have hS := suma_cerrada 3 2 ((3 * m + t + 1 : Nat) : Int) m
    rw [col_corte 3 2 _ m t (by decide) (by decide) ht rfl]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_, fun h => absurd h (by omega)⟩
      push_cast at hS ⊢
      linarith
    · refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ?_⟩
      push_cast at hS ⊢
      linarith
    · refine ⟨fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      push_cast at hS ⊢
      linarith

theorem e1 : E1 := by
  intro n
  obtain ⟨a1, a2⟩ := c21 n
  obtain ⟨b1, b2, b3⟩ := c31 n
  obtain ⟨d1, d2, d3⟩ := c32 n
  exact ⟨c11 n, c22 n, a1, a2, b1, b2, b3, d1, d2, d3⟩

theorem e2 : E2 := by
  unfold E2
  decide

theorem e4 : E4 := by
  unfold E4
  decide

theorem parteE : ParteE := ⟨e1, e2, e3, e4⟩

/-! ## El enunciado completo -/

theorem presupuestoYControles : PresupuestoYControles := ⟨parteG, parteE⟩

end ReinasPF
