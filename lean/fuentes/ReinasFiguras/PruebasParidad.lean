import Mathlib.Data.Nat.Init
import ReinasFiguras.Pruebas
import ReinasFiguras.Paridad

/-!
# Paridad directa · pruebas

Fichero generado por un programa. Los lemas generales están escritos a mano; el patrón
de cada figura lo propone el generador y Lean comprueba que parametriza su red.
-/

namespace ReinasFiguras

/-- Las figuras de anchuras {2, 1} y {2, 2}. -/
def l21 : List Fig := [F00, F04, F09, F13, F19, F20, F21, F24, F28, F29, F30, F33]
def l22 : List Fig := [F08, F17, F23, F25, F32, F34]

/-! ## Lemas generales -/

theorem unidad {s q : Int} (h : s * q = 1) : s = 1 ∨ s = -1 := by
  have h1 : s.natAbs * q.natAbs = 1 := by rw [← Int.natAbs_mul, h]; rfl
  have h2 : s.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
  rcases Int.natAbs_eq_iff.mp h2 with h3 | h3
  · left; exact h3
  · right; exact h3

theorem opuesto_opuesto (P : Patron) : P.opuesto.opuesto = P := by
  cases P
  simp [Patron.opuesto]

theorem anchos_de {F : Fig} {P : Patron} (hP : Parametriza F P)
    (hU : ∀ Q, Parametriza F Q → Q = P ∨ Q = P.opuesto)
    (hF : P.opuesto.anchoF = P.anchoF) (hC : P.opuesto.anchoC = P.anchoC) :
    ∀ a b, Anchos F a b ↔ a = P.anchoF ∧ b = P.anchoC := by
  intro a b
  constructor
  · rintro ⟨Q, hQ, ha, hb⟩
    rcases hU Q hQ with rfl | rfl
    · exact ⟨ha.symm, hb.symm⟩
    · exact ⟨by rw [← ha, hF], by rw [← hb, hC]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨P, hP, rfl, rfl⟩

theorem uni_de {F : Fig} {P : Patron} (hU : ∀ Q, Parametriza F Q → Q = P ∨ Q = P.opuesto) :
    ∀ Q Q', Parametriza F Q → Parametriza F Q' → Q' = Q ∨ Q' = Q.opuesto := by
  intro Q Q' hQ hQ'
  rcases hU Q hQ with h1 | h1 <;> rcases hU Q' hQ' with h2 | h2 <;> subst h1 <;> subst h2 <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inr (opuesto_opuesto _).symm

theorem max_tabla {T : Par → Eje → Int} {M : Int} (hle : ∀ k e, T k e ≤ M) (k1 : Par) (e1 : Eje)
    (h1 : T k1 e1 = M) (m : Int) : ((∃ k e, T k e = m) ∧ ∀ k e, T k e ≤ m) ↔ m = M := by
  constructor
  · rintro ⟨⟨k, e, hk⟩, hall⟩
    have := hle k e
    have := hall k1 e1
    omega
  · rintro rfl
    exact ⟨⟨k1, e1, h1⟩, hle⟩

/-- Lo que se prueba de cada figura. -/
structure PaqP (F : Fig) : Prop where
  par : ∃ P, Parametriza F P
  uni : ∀ P Q, Parametriza F P → Parametriza F Q → Q = P ∨ Q = P.opuesto
  c21 : (Anchos F 2 1 ∨ Anchos F 1 2) ↔ F ∈ l21
  c22 : (Anchos F 2 2 ∨ Anchos F 2 2) ↔ F ∈ l22
  maxc : ∀ m : Int, MaxCont F m ↔ ∃ a b, Anchos F a b ∧ max a b = m
  inter : ∀ a b, Anchos F a b ↔ Anchos F.intercambio a b

theorem paqP_de {F : Fig} {P : Patron} {T : Par → Eje → Int} {M : Int}
    (hP : Parametriza F P) (hU : ∀ Q, Parametriza F Q → Q = P ∨ Q = P.opuesto)
    (hF : P.opuesto.anchoF = P.anchoF) (hC : P.opuesto.anchoC = P.anchoC)
    (h21 : ((2 = P.anchoF ∧ 1 = P.anchoC) ∨ (1 = P.anchoF ∧ 2 = P.anchoC)) ↔ F ∈ l21)
    (h22 : ((2 = P.anchoF ∧ 2 = P.anchoC) ∨ (2 = P.anchoF ∧ 2 = P.anchoC)) ↔ F ∈ l22)
    (hT : ∀ k e, Contenido F (dif k e) (T k e)) (hle : ∀ k e, T k e ≤ M) (k1 : Par) (e1 : Eje)
    (h1 : T k1 e1 = M) (hM : max P.anchoF P.anchoC = M)
    (hI : ∀ a b, Anchos F.intercambio a b ↔ a = P.anchoF ∧ b = P.anchoC) : PaqP F := by
  have hA := anchos_de hP hU hF hC
  refine ⟨⟨P, hP⟩, uni_de hU, ?_, ?_, ?_, ?_⟩
  · rw [hA, hA]
    exact h21
  · rw [hA]
    exact h22
  · intro m
    rw [maxcont_de_tabla hT, max_tabla hle k1 e1 h1 m]
    constructor
    · rintro rfl
      exact ⟨P.anchoF, P.anchoC, (hA _ _).mpr ⟨rfl, rfl⟩, hM⟩
    · rintro ⟨a, b, hab, hm⟩
      obtain ⟨rfl, rfl⟩ := (hA a b).mp hab
      omega
  · intro a b
    rw [hA, hI]

theorem clase_de {a b : Int} {N nR nC nD nA : Nat} (l : List Fig) (hnd : l.Nodup)
    (hlen : l.length = N) (hsub : ∀ F ∈ l, F ∈ figuras)
    (hiff : ∀ F ∈ figuras, (Anchos F a b ∨ Anchos F b a) ↔ F ∈ l)
    (hR : (l.filter (fun F => F.x == .R)).length = nR)
    (hC : (l.filter (fun F => F.x == .C)).length = nC)
    (hD : (l.filter (fun F => F.x == .D)).length = nD)
    (hA : (l.filter (fun F => F.x == .A)).length = nA) : Clase a b N nR nC nD nA := by
  unfold Clase
  refine ⟨l, hnd, hlen, fun F => ⟨fun h => ⟨hsub F h, (hiff F (hsub F h)).mpr h⟩, ?_⟩,
    hR, hC, hD, hA⟩
  rintro ⟨hv, hab⟩
  exact (hiff F hv).mp hab

/-! ### F00: patrón r2 0, c2 1, r3 -1, c3 0, r4 1, c4 1; anchuras 2 y 1 -/

def P00 : Patron := ⟨0, 1, (-1), 0, 1, 1⟩

theorem par00 : Parametriza F00 P00 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F00, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, c2 - c1, ?_⟩
    simp only [Conf.desde, P00, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P00, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F00, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni00 (Q : Patron) (hQ : Parametriza F00 Q) : Q = P00 ∨ Q = P00.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P00)).mp ((par00 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P00, Conf.mk.injEq] at h
  have hu : s * q3 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P00, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P00, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha00 : ∀ a b, Anchos F00 a b ↔ a = P00.anchoF ∧ b = P00.anchoC :=
  anchos_de par00 uni00 (by decide) (by decide)

/-! ### F01: patrón r2 0, c2 2, r3 -2, c3 0, r4 1, c4 1; anchuras 3 y 2 -/

def P01 : Patron := ⟨0, 2, (-2), 0, 1, 1⟩

theorem par01 : Parametriza F01 P01 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F01, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r4 - r1, ?_⟩
    simp only [Conf.desde, P01, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P01, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F01, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni01 (Q : Patron) (hQ : Parametriza F01 Q) : Q = P01 ∨ Q = P01.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P01)).mp ((par01 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P01, Conf.mk.injEq] at h
  have hu : s * q6 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P01, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P01, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha01 : ∀ a b, Anchos F01 a b ↔ a = P01.anchoF ∧ b = P01.anchoC :=
  anchos_de par01 uni01 (by decide) (by decide)

/-! ### F02: patrón r2 0, c2 1, r3 -1, c3 0, r4 -1, c4 1; anchuras 1 y 1 -/

def P02 : Patron := ⟨0, 1, (-1), 0, (-1), 1⟩

theorem par02 : Parametriza F02 P02 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F02, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, c2 - c1, ?_⟩
    simp only [Conf.desde, P02, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P02, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F02, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni02 (Q : Patron) (hQ : Parametriza F02 Q) : Q = P02 ∨ Q = P02.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P02)).mp ((par02 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P02, Conf.mk.injEq] at h
  have hu : s * q3 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P02, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P02, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha02 : ∀ a b, Anchos F02 a b ↔ a = P02.anchoF ∧ b = P02.anchoC :=
  anchos_de par02 uni02 (by decide) (by decide)

/-! ### F03: patrón r2 0, c2 1, r3 1, c3 0, r4 1, c4 1; anchuras 1 y 1 -/

def P03 : Patron := ⟨0, 1, 1, 0, 1, 1⟩

theorem par03 : Parametriza F03 P03 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F03, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, c2 - c1, ?_⟩
    simp only [Conf.desde, P03, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P03, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F03, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni03 (Q : Patron) (hQ : Parametriza F03 Q) : Q = P03 ∨ Q = P03.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P03)).mp ((par03 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P03, Conf.mk.injEq] at h
  have hu : s * q3 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P03, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P03, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha03 : ∀ a b, Anchos F03 a b ↔ a = P03.anchoF ∧ b = P03.anchoC :=
  anchos_de par03 uni03 (by decide) (by decide)

/-! ### F04: patrón r2 0, c2 1, r3 1, c3 0, r4 -1, c4 1; anchuras 2 y 1 -/

def P04 : Patron := ⟨0, 1, 1, 0, (-1), 1⟩

theorem par04 : Parametriza F04 P04 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F04, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, c2 - c1, ?_⟩
    simp only [Conf.desde, P04, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P04, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F04, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni04 (Q : Patron) (hQ : Parametriza F04 Q) : Q = P04 ∨ Q = P04.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P04)).mp ((par04 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P04, Conf.mk.injEq] at h
  have hu : s * q3 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P04, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P04, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha04 : ∀ a b, Anchos F04 a b ↔ a = P04.anchoF ∧ b = P04.anchoC :=
  anchos_de par04 uni04 (by decide) (by decide)

/-! ### F05: patrón r2 0, c2 2, r3 2, c3 0, r4 -1, c4 1; anchuras 3 y 2 -/

def P05 : Patron := ⟨0, 2, 2, 0, (-1), 1⟩

theorem par05 : Parametriza F05 P05 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F05, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r1 - r4, ?_⟩
    simp only [Conf.desde, P05, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P05, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F05, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni05 (Q : Patron) (hQ : Parametriza F05 Q) : Q = P05 ∨ Q = P05.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P05)).mp ((par05 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P05, Conf.mk.injEq] at h
  have hu : s * (-q6) = 1 := by rw [Int.mul_neg]; omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P05, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P05, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha05 : ∀ a b, Anchos F05 a b ↔ a = P05.anchoF ∧ b = P05.anchoC :=
  anchos_de par05 uni05 (by decide) (by decide)

/-! ### F06: patrón r2 0, c2 2, r3 2, c3 2, r4 -1, c4 1; anchuras 3 y 2 -/

def P06 : Patron := ⟨0, 2, 2, 2, (-1), 1⟩

theorem par06 : Parametriza F06 P06 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F06, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r1 - r4, ?_⟩
    simp only [Conf.desde, P06, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P06, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F06, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni06 (Q : Patron) (hQ : Parametriza F06 Q) : Q = P06 ∨ Q = P06.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P06)).mp ((par06 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P06, Conf.mk.injEq] at h
  have hu : s * (-q6) = 1 := by rw [Int.mul_neg]; omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P06, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P06, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha06 : ∀ a b, Anchos F06 a b ↔ a = P06.anchoF ∧ b = P06.anchoC :=
  anchos_de par06 uni06 (by decide) (by decide)

/-! ### F07: patrón r2 0, c2 2, r3 1, c3 1, r4 -2, c4 2; anchuras 3 y 2 -/

def P07 : Patron := ⟨0, 2, 1, 1, (-2), 2⟩

theorem par07 : Parametriza F07 P07 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F07, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r3 - r1, ?_⟩
    simp only [Conf.desde, P07, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P07, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F07, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni07 (Q : Patron) (hQ : Parametriza F07 Q) : Q = P07 ∨ Q = P07.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P07)).mp ((par07 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P07, Conf.mk.injEq] at h
  have hu : s * q4 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P07, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P07, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha07 : ∀ a b, Anchos F07 a b ↔ a = P07.anchoF ∧ b = P07.anchoC :=
  anchos_de par07 uni07 (by decide) (by decide)

/-! ### F08: patrón r2 0, c2 2, r3 1, c3 1, r4 -1, c4 1; anchuras 2 y 2 -/

def P08 : Patron := ⟨0, 2, 1, 1, (-1), 1⟩

theorem par08 : Parametriza F08 P08 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F08, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r3 - r1, ?_⟩
    simp only [Conf.desde, P08, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P08, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F08, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni08 (Q : Patron) (hQ : Parametriza F08 Q) : Q = P08 ∨ Q = P08.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P08)).mp ((par08 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P08, Conf.mk.injEq] at h
  have hu : s * q4 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P08, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P08, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha08 : ∀ a b, Anchos F08 a b ↔ a = P08.anchoF ∧ b = P08.anchoC :=
  anchos_de par08 uni08 (by decide) (by decide)

/-! ### F09: patrón r2 1, c2 0, r3 0, c3 -1, r4 1, c4 1; anchuras 1 y 2 -/

def P09 : Patron := ⟨1, 0, 0, (-1), 1, 1⟩

theorem par09 : Parametriza F09 P09 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F09, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P09, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P09, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F09, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni09 (Q : Patron) (hQ : Parametriza F09 Q) : Q = P09 ∨ Q = P09.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P09)).mp ((par09 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P09, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P09, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P09, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha09 : ∀ a b, Anchos F09 a b ↔ a = P09.anchoF ∧ b = P09.anchoC :=
  anchos_de par09 uni09 (by decide) (by decide)

/-! ### F10: patrón r2 2, c2 0, r3 0, c3 -2, r4 1, c4 1; anchuras 2 y 3 -/

def P10 : Patron := ⟨2, 0, 0, (-2), 1, 1⟩

theorem par10 : Parametriza F10 P10 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F10, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r4 - r1, ?_⟩
    simp only [Conf.desde, P10, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P10, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F10, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni10 (Q : Patron) (hQ : Parametriza F10 Q) : Q = P10 ∨ Q = P10.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P10)).mp ((par10 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P10, Conf.mk.injEq] at h
  have hu : s * q6 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P10, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P10, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha10 : ∀ a b, Anchos F10 a b ↔ a = P10.anchoF ∧ b = P10.anchoC :=
  anchos_de par10 uni10 (by decide) (by decide)

/-! ### F11: patrón r2 1, c2 0, r3 0, c3 -1, r4 1, c4 -1; anchuras 1 y 1 -/

def P11 : Patron := ⟨1, 0, 0, (-1), 1, (-1)⟩

theorem par11 : Parametriza F11 P11 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F11, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P11, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P11, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F11, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni11 (Q : Patron) (hQ : Parametriza F11 Q) : Q = P11 ∨ Q = P11.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P11)).mp ((par11 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P11, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P11, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P11, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha11 : ∀ a b, Anchos F11 a b ↔ a = P11.anchoF ∧ b = P11.anchoC :=
  anchos_de par11 uni11 (by decide) (by decide)

/-! ### F12: patrón r2 1, c2 0, r3 0, c3 1, r4 1, c4 1; anchuras 1 y 1 -/

def P12 : Patron := ⟨1, 0, 0, 1, 1, 1⟩

theorem par12 : Parametriza F12 P12 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F12, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P12, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P12, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F12, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni12 (Q : Patron) (hQ : Parametriza F12 Q) : Q = P12 ∨ Q = P12.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P12)).mp ((par12 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P12, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P12, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P12, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha12 : ∀ a b, Anchos F12 a b ↔ a = P12.anchoF ∧ b = P12.anchoC :=
  anchos_de par12 uni12 (by decide) (by decide)

/-! ### F13: patrón r2 1, c2 0, r3 0, c3 1, r4 1, c4 -1; anchuras 1 y 2 -/

def P13 : Patron := ⟨1, 0, 0, 1, 1, (-1)⟩

theorem par13 : Parametriza F13 P13 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F13, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P13, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P13, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F13, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni13 (Q : Patron) (hQ : Parametriza F13 Q) : Q = P13 ∨ Q = P13.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P13)).mp ((par13 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P13, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P13, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P13, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha13 : ∀ a b, Anchos F13 a b ↔ a = P13.anchoF ∧ b = P13.anchoC :=
  anchos_de par13 uni13 (by decide) (by decide)

/-! ### F14: patrón r2 2, c2 0, r3 0, c3 2, r4 1, c4 -1; anchuras 2 y 3 -/

def P14 : Patron := ⟨2, 0, 0, 2, 1, (-1)⟩

theorem par14 : Parametriza F14 P14 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F14, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r4 - r1, ?_⟩
    simp only [Conf.desde, P14, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P14, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F14, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni14 (Q : Patron) (hQ : Parametriza F14 Q) : Q = P14 ∨ Q = P14.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P14)).mp ((par14 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P14, Conf.mk.injEq] at h
  have hu : s * q6 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P14, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P14, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha14 : ∀ a b, Anchos F14 a b ↔ a = P14.anchoF ∧ b = P14.anchoC :=
  anchos_de par14 uni14 (by decide) (by decide)

/-! ### F15: patrón r2 2, c2 0, r3 2, c3 2, r4 1, c4 -1; anchuras 2 y 3 -/

def P15 : Patron := ⟨2, 0, 2, 2, 1, (-1)⟩

theorem par15 : Parametriza F15 P15 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F15, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r4 - r1, ?_⟩
    simp only [Conf.desde, P15, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P15, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F15, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni15 (Q : Patron) (hQ : Parametriza F15 Q) : Q = P15 ∨ Q = P15.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P15)).mp ((par15 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P15, Conf.mk.injEq] at h
  have hu : s * q6 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P15, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P15, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha15 : ∀ a b, Anchos F15 a b ↔ a = P15.anchoF ∧ b = P15.anchoC :=
  anchos_de par15 uni15 (by decide) (by decide)

/-! ### F16: patrón r2 2, c2 0, r3 1, c3 1, r4 2, c4 -2; anchuras 2 y 3 -/

def P16 : Patron := ⟨2, 0, 1, 1, 2, (-2)⟩

theorem par16 : Parametriza F16 P16 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F16, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r3 - r1, ?_⟩
    simp only [Conf.desde, P16, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P16, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F16, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni16 (Q : Patron) (hQ : Parametriza F16 Q) : Q = P16 ∨ Q = P16.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P16)).mp ((par16 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P16, Conf.mk.injEq] at h
  have hu : s * q4 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P16, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P16, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha16 : ∀ a b, Anchos F16 a b ↔ a = P16.anchoF ∧ b = P16.anchoC :=
  anchos_de par16 uni16 (by decide) (by decide)

/-! ### F17: patrón r2 2, c2 0, r3 1, c3 1, r4 1, c4 -1; anchuras 2 y 2 -/

def P17 : Patron := ⟨2, 0, 1, 1, 1, (-1)⟩

theorem par17 : Parametriza F17 P17 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F17, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r3 - r1, ?_⟩
    simp only [Conf.desde, P17, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P17, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F17, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni17 (Q : Patron) (hQ : Parametriza F17 Q) : Q = P17 ∨ Q = P17.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P17)).mp ((par17 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P17, Conf.mk.injEq] at h
  have hu : s * q4 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P17, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P17, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha17 : ∀ a b, Anchos F17 a b ↔ a = P17.anchoF ∧ b = P17.anchoC :=
  anchos_de par17 uni17 (by decide) (by decide)

/-! ### F18: patrón r2 1, c2 1, r3 0, c3 1, r4 1, c4 0; anchuras 1 y 1 -/

def P18 : Patron := ⟨1, 1, 0, 1, 1, 0⟩

theorem par18 : Parametriza F18 P18 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F18, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P18, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P18, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F18, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni18 (Q : Patron) (hQ : Parametriza F18 Q) : Q = P18 ∨ Q = P18.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P18)).mp ((par18 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P18, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P18, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P18, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha18 : ∀ a b, Anchos F18 a b ↔ a = P18.anchoF ∧ b = P18.anchoC :=
  anchos_de par18 uni18 (by decide) (by decide)

/-! ### F19: patrón r2 1, c2 1, r3 0, c3 1, r4 2, c4 0; anchuras 2 y 1 -/

def P19 : Patron := ⟨1, 1, 0, 1, 2, 0⟩

theorem par19 : Parametriza F19 P19 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F19, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P19, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P19, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F19, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni19 (Q : Patron) (hQ : Parametriza F19 Q) : Q = P19 ∨ Q = P19.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P19)).mp ((par19 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P19, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P19, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P19, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha19 : ∀ a b, Anchos F19 a b ↔ a = P19.anchoF ∧ b = P19.anchoC :=
  anchos_de par19 uni19 (by decide) (by decide)

/-! ### F20: patrón r2 1, c2 1, r3 0, c3 1, r4 1, c4 -1; anchuras 1 y 2 -/

def P20 : Patron := ⟨1, 1, 0, 1, 1, (-1)⟩

theorem par20 : Parametriza F20 P20 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F20, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P20, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P20, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F20, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni20 (Q : Patron) (hQ : Parametriza F20 Q) : Q = P20 ∨ Q = P20.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P20)).mp ((par20 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P20, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P20, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P20, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha20 : ∀ a b, Anchos F20 a b ↔ a = P20.anchoF ∧ b = P20.anchoC :=
  anchos_de par20 uni20 (by decide) (by decide)

/-! ### F21: patrón r2 1, c2 1, r3 0, c3 2, r4 1, c4 0; anchuras 1 y 2 -/

def P21 : Patron := ⟨1, 1, 0, 2, 1, 0⟩

theorem par21 : Parametriza F21 P21 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F21, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P21, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P21, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F21, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni21 (Q : Patron) (hQ : Parametriza F21 Q) : Q = P21 ∨ Q = P21.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P21)).mp ((par21 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P21, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P21, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P21, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha21 : ∀ a b, Anchos F21 a b ↔ a = P21.anchoF ∧ b = P21.anchoC :=
  anchos_de par21 uni21 (by decide) (by decide)

/-! ### F22: patrón r2 1, c2 1, r3 0, c3 2, r4 1, c4 -1; anchuras 1 y 3 -/

def P22 : Patron := ⟨1, 1, 0, 2, 1, (-1)⟩

theorem par22 : Parametriza F22 P22 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F22, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P22, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P22, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F22, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni22 (Q : Patron) (hQ : Parametriza F22 Q) : Q = P22 ∨ Q = P22.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P22)).mp ((par22 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P22, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P22, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P22, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha22 : ∀ a b, Anchos F22 a b ↔ a = P22.anchoF ∧ b = P22.anchoC :=
  anchos_de par22 uni22 (by decide) (by decide)

/-! ### F23: patrón r2 1, c2 1, r3 0, c3 2, r4 -1, c4 1; anchuras 2 y 2 -/

def P23 : Patron := ⟨1, 1, 0, 2, (-1), 1⟩

theorem par23 : Parametriza F23 P23 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F23, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P23, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P23, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F23, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni23 (Q : Patron) (hQ : Parametriza F23 Q) : Q = P23 ∨ Q = P23.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P23)).mp ((par23 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P23, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P23, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P23, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha23 : ∀ a b, Anchos F23 a b ↔ a = P23.anchoF ∧ b = P23.anchoC :=
  anchos_de par23 uni23 (by decide) (by decide)

/-! ### F24: patrón r2 1, c2 1, r3 1, c3 0, r4 -1, c4 1; anchuras 2 y 1 -/

def P24 : Patron := ⟨1, 1, 1, 0, (-1), 1⟩

theorem par24 : Parametriza F24 P24 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F24, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P24, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P24, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F24, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni24 (Q : Patron) (hQ : Parametriza F24 Q) : Q = P24 ∨ Q = P24.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P24)).mp ((par24 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P24, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P24, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P24, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha24 : ∀ a b, Anchos F24 a b ↔ a = P24.anchoF ∧ b = P24.anchoC :=
  anchos_de par24 uni24 (by decide) (by decide)

/-! ### F25: patrón r2 1, c2 1, r3 2, c3 0, r4 1, c4 -1; anchuras 2 y 2 -/

def P25 : Patron := ⟨1, 1, 2, 0, 1, (-1)⟩

theorem par25 : Parametriza F25 P25 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F25, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P25, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P25, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F25, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni25 (Q : Patron) (hQ : Parametriza F25 Q) : Q = P25 ∨ Q = P25.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P25)).mp ((par25 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P25, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P25, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P25, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha25 : ∀ a b, Anchos F25 a b ↔ a = P25.anchoF ∧ b = P25.anchoC :=
  anchos_de par25 uni25 (by decide) (by decide)

/-! ### F26: patrón r2 1, c2 1, r3 2, c3 0, r4 -1, c4 1; anchuras 3 y 1 -/

def P26 : Patron := ⟨1, 1, 2, 0, (-1), 1⟩

theorem par26 : Parametriza F26 P26 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F26, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P26, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P26, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F26, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni26 (Q : Patron) (hQ : Parametriza F26 Q) : Q = P26 ∨ Q = P26.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P26)).mp ((par26 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P26, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P26, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P26, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha26 : ∀ a b, Anchos F26 a b ↔ a = P26.anchoF ∧ b = P26.anchoC :=
  anchos_de par26 uni26 (by decide) (by decide)

/-! ### F27: patrón r2 1, c2 -1, r3 0, c3 -1, r4 1, c4 0; anchuras 1 y 1 -/

def P27 : Patron := ⟨1, (-1), 0, (-1), 1, 0⟩

theorem par27 : Parametriza F27 P27 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F27, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P27, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P27, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F27, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni27 (Q : Patron) (hQ : Parametriza F27 Q) : Q = P27 ∨ Q = P27.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P27)).mp ((par27 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P27, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P27, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P27, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha27 : ∀ a b, Anchos F27 a b ↔ a = P27.anchoF ∧ b = P27.anchoC :=
  anchos_de par27 uni27 (by decide) (by decide)

/-! ### F28: patrón r2 1, c2 -1, r3 0, c3 -1, r4 2, c4 0; anchuras 2 y 1 -/

def P28 : Patron := ⟨1, (-1), 0, (-1), 2, 0⟩

theorem par28 : Parametriza F28 P28 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F28, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P28, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P28, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F28, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni28 (Q : Patron) (hQ : Parametriza F28 Q) : Q = P28 ∨ Q = P28.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P28)).mp ((par28 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P28, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P28, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P28, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha28 : ∀ a b, Anchos F28 a b ↔ a = P28.anchoF ∧ b = P28.anchoC :=
  anchos_de par28 uni28 (by decide) (by decide)

/-! ### F29: patrón r2 1, c2 -1, r3 0, c3 -1, r4 1, c4 1; anchuras 1 y 2 -/

def P29 : Patron := ⟨1, (-1), 0, (-1), 1, 1⟩

theorem par29 : Parametriza F29 P29 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F29, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P29, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P29, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F29, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni29 (Q : Patron) (hQ : Parametriza F29 Q) : Q = P29 ∨ Q = P29.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P29)).mp ((par29 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P29, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P29, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P29, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha29 : ∀ a b, Anchos F29 a b ↔ a = P29.anchoF ∧ b = P29.anchoC :=
  anchos_de par29 uni29 (by decide) (by decide)

/-! ### F30: patrón r2 1, c2 -1, r3 0, c3 -2, r4 1, c4 0; anchuras 1 y 2 -/

def P30 : Patron := ⟨1, (-1), 0, (-2), 1, 0⟩

theorem par30 : Parametriza F30 P30 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F30, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P30, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P30, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F30, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni30 (Q : Patron) (hQ : Parametriza F30 Q) : Q = P30 ∨ Q = P30.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P30)).mp ((par30 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P30, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P30, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P30, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha30 : ∀ a b, Anchos F30 a b ↔ a = P30.anchoF ∧ b = P30.anchoC :=
  anchos_de par30 uni30 (by decide) (by decide)

/-! ### F31: patrón r2 1, c2 -1, r3 0, c3 -2, r4 1, c4 1; anchuras 1 y 3 -/

def P31 : Patron := ⟨1, (-1), 0, (-2), 1, 1⟩

theorem par31 : Parametriza F31 P31 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F31, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P31, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P31, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F31, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni31 (Q : Patron) (hQ : Parametriza F31 Q) : Q = P31 ∨ Q = P31.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P31)).mp ((par31 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P31, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P31, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P31, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha31 : ∀ a b, Anchos F31 a b ↔ a = P31.anchoF ∧ b = P31.anchoC :=
  anchos_de par31 uni31 (by decide) (by decide)

/-! ### F32: patrón r2 1, c2 -1, r3 0, c3 -2, r4 -1, c4 -1; anchuras 2 y 2 -/

def P32 : Patron := ⟨1, (-1), 0, (-2), (-1), (-1)⟩

theorem par32 : Parametriza F32 P32 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F32, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P32, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P32, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F32, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni32 (Q : Patron) (hQ : Parametriza F32 Q) : Q = P32 ∨ Q = P32.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P32)).mp ((par32 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P32, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P32, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P32, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha32 : ∀ a b, Anchos F32 a b ↔ a = P32.anchoF ∧ b = P32.anchoC :=
  anchos_de par32 uni32 (by decide) (by decide)

/-! ### F33: patrón r2 1, c2 -1, r3 1, c3 0, r4 -1, c4 -1; anchuras 2 y 1 -/

def P33 : Patron := ⟨1, (-1), 1, 0, (-1), (-1)⟩

theorem par33 : Parametriza F33 P33 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F33, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P33, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P33, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F33, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni33 (Q : Patron) (hQ : Parametriza F33 Q) : Q = P33 ∨ Q = P33.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P33)).mp ((par33 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P33, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P33, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P33, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha33 : ∀ a b, Anchos F33 a b ↔ a = P33.anchoF ∧ b = P33.anchoC :=
  anchos_de par33 uni33 (by decide) (by decide)

/-! ### F34: patrón r2 1, c2 -1, r3 2, c3 0, r4 1, c4 1; anchuras 2 y 2 -/

def P34 : Patron := ⟨1, (-1), 2, 0, 1, 1⟩

theorem par34 : Parametriza F34 P34 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F34, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P34, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P34, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F34, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni34 (Q : Patron) (hQ : Parametriza F34 Q) : Q = P34 ∨ Q = P34.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P34)).mp ((par34 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P34, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P34, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P34, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha34 : ∀ a b, Anchos F34 a b ↔ a = P34.anchoF ∧ b = P34.anchoC :=
  anchos_de par34 uni34 (by decide) (by decide)

/-! ### F35: patrón r2 1, c2 -1, r3 2, c3 0, r4 -1, c4 -1; anchuras 3 y 1 -/

def P35 : Patron := ⟨1, (-1), 2, 0, (-1), (-1)⟩

theorem par35 : Parametriza F35 P35 := by
  intro v
  obtain ⟨r1, c1, r2, c2, r3, c3, r4, c4⟩ := v
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [F35, Fam.val] at h1 h2 h3 h4 h5
    refine ⟨r1, c1, r2 - r1, ?_⟩
    simp only [Conf.desde, P35, Conf.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · rintro ⟨tr, tc, s, h⟩
    simp only [Conf.desde, P35, Conf.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [Fig.Red, F35, Fam.val, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem uni35 (Q : Patron) (hQ : Parametriza F35 Q) : Q = P35 ∨ Q = P35.opuesto := by
  obtain ⟨tr, tc, s, h⟩ := (hQ (Conf.desde 0 0 1 P35)).mp ((par35 _).mpr ⟨0, 0, 1, rfl⟩)
  obtain ⟨q2, q3, q4, q5, q6, q7⟩ := Q
  simp only [Conf.desde, P35, Conf.mk.injEq] at h
  have hu : s * q2 = 1 := by omega
  rcases unidad hu with rfl | rfl
  · left
    simp only [P35, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)
  · right
    simp only [P35, Patron.opuesto, Patron.mk.injEq, true_and, and_true]
    all_goals (and_intros <;> omega)

theorem ficha35 : ∀ a b, Anchos F35 a b ↔ a = P35.anchoF ∧ b = P35.anchoC :=
  anchos_de par35 uni35 (by decide) (by decide)

theorem inter00 : ∀ a b, Anchos F00.intercambio a b ↔ a = P00.anchoF ∧ b = P00.anchoC := by
  have h : F00.intercambio = F00 := by decide
  rw [h]
  exact ficha00

theorem paqP00 : PaqP F00 :=
  paqP_de (M := 2) par00 uni00 (by decide) (by decide) (by decide) (by decide) tabla00
    (by decide) .p34 .fila (by decide) (by decide) inter00

theorem inter01 : ∀ a b, Anchos F01.intercambio a b ↔ a = P01.anchoF ∧ b = P01.anchoC := by
  have h : F01.intercambio = F06 := by decide
  rw [h]
  intro a b
  have hf : P06.anchoF = P01.anchoF := by decide
  have hc : P06.anchoC = P01.anchoC := by decide
  rw [ficha06 a b, hf, hc]

theorem paqP01 : PaqP F01 :=
  paqP_de (M := 3) par01 uni01 (by decide) (by decide) (by decide) (by decide) tabla01
    (by decide) .p34 .fila (by decide) (by decide) inter01

theorem inter02 : ∀ a b, Anchos F02.intercambio a b ↔ a = P02.anchoF ∧ b = P02.anchoC := by
  have h : F02.intercambio = F03 := by decide
  rw [h]
  intro a b
  have hf : P03.anchoF = P02.anchoF := by decide
  have hc : P03.anchoC = P02.anchoC := by decide
  rw [ficha03 a b, hf, hc]

theorem paqP02 : PaqP F02 :=
  paqP_de (M := 1) par02 uni02 (by decide) (by decide) (by decide) (by decide) tabla02
    (by decide) .p12 .col (by decide) (by decide) inter02

theorem inter03 : ∀ a b, Anchos F03.intercambio a b ↔ a = P03.anchoF ∧ b = P03.anchoC := by
  have h : F03.intercambio = F02 := by decide
  rw [h]
  intro a b
  have hf : P02.anchoF = P03.anchoF := by decide
  have hc : P02.anchoC = P03.anchoC := by decide
  rw [ficha02 a b, hf, hc]

theorem paqP03 : PaqP F03 :=
  paqP_de (M := 1) par03 uni03 (by decide) (by decide) (by decide) (by decide) tabla03
    (by decide) .p12 .col (by decide) (by decide) inter03

theorem inter04 : ∀ a b, Anchos F04.intercambio a b ↔ a = P04.anchoF ∧ b = P04.anchoC := by
  have h : F04.intercambio = F04 := by decide
  rw [h]
  exact ficha04

theorem paqP04 : PaqP F04 :=
  paqP_de (M := 2) par04 uni04 (by decide) (by decide) (by decide) (by decide) tabla04
    (by decide) .p34 .fila (by decide) (by decide) inter04

theorem inter05 : ∀ a b, Anchos F05.intercambio a b ↔ a = P05.anchoF ∧ b = P05.anchoC := by
  have h : F05.intercambio = F07 := by decide
  rw [h]
  intro a b
  have hf : P07.anchoF = P05.anchoF := by decide
  have hc : P07.anchoC = P05.anchoC := by decide
  rw [ficha07 a b, hf, hc]

theorem paqP05 : PaqP F05 :=
  paqP_de (M := 3) par05 uni05 (by decide) (by decide) (by decide) (by decide) tabla05
    (by decide) .p34 .fila (by decide) (by decide) inter05

theorem inter06 : ∀ a b, Anchos F06.intercambio a b ↔ a = P06.anchoF ∧ b = P06.anchoC := by
  have h : F06.intercambio = F01 := by decide
  rw [h]
  intro a b
  have hf : P01.anchoF = P06.anchoF := by decide
  have hc : P01.anchoC = P06.anchoC := by decide
  rw [ficha01 a b, hf, hc]

theorem paqP06 : PaqP F06 :=
  paqP_de (M := 3) par06 uni06 (by decide) (by decide) (by decide) (by decide) tabla06
    (by decide) .p34 .fila (by decide) (by decide) inter06

theorem inter07 : ∀ a b, Anchos F07.intercambio a b ↔ a = P07.anchoF ∧ b = P07.anchoC := by
  have h : F07.intercambio = F05 := by decide
  rw [h]
  intro a b
  have hf : P05.anchoF = P07.anchoF := by decide
  have hc : P05.anchoC = P07.anchoC := by decide
  rw [ficha05 a b, hf, hc]

theorem paqP07 : PaqP F07 :=
  paqP_de (M := 3) par07 uni07 (by decide) (by decide) (by decide) (by decide) tabla07
    (by decide) .p34 .fila (by decide) (by decide) inter07

theorem inter08 : ∀ a b, Anchos F08.intercambio a b ↔ a = P08.anchoF ∧ b = P08.anchoC := by
  have h : F08.intercambio = F08 := by decide
  rw [h]
  exact ficha08

theorem paqP08 : PaqP F08 :=
  paqP_de (M := 2) par08 uni08 (by decide) (by decide) (by decide) (by decide) tabla08
    (by decide) .p12 .col (by decide) (by decide) inter08

theorem inter09 : ∀ a b, Anchos F09.intercambio a b ↔ a = P09.anchoF ∧ b = P09.anchoC := by
  have h : F09.intercambio = F09 := by decide
  rw [h]
  exact ficha09

theorem paqP09 : PaqP F09 :=
  paqP_de (M := 2) par09 uni09 (by decide) (by decide) (by decide) (by decide) tabla09
    (by decide) .p34 .col (by decide) (by decide) inter09

theorem inter10 : ∀ a b, Anchos F10.intercambio a b ↔ a = P10.anchoF ∧ b = P10.anchoC := by
  have h : F10.intercambio = F15 := by decide
  rw [h]
  intro a b
  have hf : P15.anchoF = P10.anchoF := by decide
  have hc : P15.anchoC = P10.anchoC := by decide
  rw [ficha15 a b, hf, hc]

theorem paqP10 : PaqP F10 :=
  paqP_de (M := 3) par10 uni10 (by decide) (by decide) (by decide) (by decide) tabla10
    (by decide) .p34 .col (by decide) (by decide) inter10

theorem inter11 : ∀ a b, Anchos F11.intercambio a b ↔ a = P11.anchoF ∧ b = P11.anchoC := by
  have h : F11.intercambio = F12 := by decide
  rw [h]
  intro a b
  have hf : P12.anchoF = P11.anchoF := by decide
  have hc : P12.anchoC = P11.anchoC := by decide
  rw [ficha12 a b, hf, hc]

theorem paqP11 : PaqP F11 :=
  paqP_de (M := 1) par11 uni11 (by decide) (by decide) (by decide) (by decide) tabla11
    (by decide) .p12 .fila (by decide) (by decide) inter11

theorem inter12 : ∀ a b, Anchos F12.intercambio a b ↔ a = P12.anchoF ∧ b = P12.anchoC := by
  have h : F12.intercambio = F11 := by decide
  rw [h]
  intro a b
  have hf : P11.anchoF = P12.anchoF := by decide
  have hc : P11.anchoC = P12.anchoC := by decide
  rw [ficha11 a b, hf, hc]

theorem paqP12 : PaqP F12 :=
  paqP_de (M := 1) par12 uni12 (by decide) (by decide) (by decide) (by decide) tabla12
    (by decide) .p12 .fila (by decide) (by decide) inter12

theorem inter13 : ∀ a b, Anchos F13.intercambio a b ↔ a = P13.anchoF ∧ b = P13.anchoC := by
  have h : F13.intercambio = F13 := by decide
  rw [h]
  exact ficha13

theorem paqP13 : PaqP F13 :=
  paqP_de (M := 2) par13 uni13 (by decide) (by decide) (by decide) (by decide) tabla13
    (by decide) .p34 .col (by decide) (by decide) inter13

theorem inter14 : ∀ a b, Anchos F14.intercambio a b ↔ a = P14.anchoF ∧ b = P14.anchoC := by
  have h : F14.intercambio = F16 := by decide
  rw [h]
  intro a b
  have hf : P16.anchoF = P14.anchoF := by decide
  have hc : P16.anchoC = P14.anchoC := by decide
  rw [ficha16 a b, hf, hc]

theorem paqP14 : PaqP F14 :=
  paqP_de (M := 3) par14 uni14 (by decide) (by decide) (by decide) (by decide) tabla14
    (by decide) .p34 .col (by decide) (by decide) inter14

theorem inter15 : ∀ a b, Anchos F15.intercambio a b ↔ a = P15.anchoF ∧ b = P15.anchoC := by
  have h : F15.intercambio = F10 := by decide
  rw [h]
  intro a b
  have hf : P10.anchoF = P15.anchoF := by decide
  have hc : P10.anchoC = P15.anchoC := by decide
  rw [ficha10 a b, hf, hc]

theorem paqP15 : PaqP F15 :=
  paqP_de (M := 3) par15 uni15 (by decide) (by decide) (by decide) (by decide) tabla15
    (by decide) .p34 .col (by decide) (by decide) inter15

theorem inter16 : ∀ a b, Anchos F16.intercambio a b ↔ a = P16.anchoF ∧ b = P16.anchoC := by
  have h : F16.intercambio = F14 := by decide
  rw [h]
  intro a b
  have hf : P14.anchoF = P16.anchoF := by decide
  have hc : P14.anchoC = P16.anchoC := by decide
  rw [ficha14 a b, hf, hc]

theorem paqP16 : PaqP F16 :=
  paqP_de (M := 3) par16 uni16 (by decide) (by decide) (by decide) (by decide) tabla16
    (by decide) .p34 .col (by decide) (by decide) inter16

theorem inter17 : ∀ a b, Anchos F17.intercambio a b ↔ a = P17.anchoF ∧ b = P17.anchoC := by
  have h : F17.intercambio = F17 := by decide
  rw [h]
  exact ficha17

theorem paqP17 : PaqP F17 :=
  paqP_de (M := 2) par17 uni17 (by decide) (by decide) (by decide) (by decide) tabla17
    (by decide) .p12 .fila (by decide) (by decide) inter17

theorem inter18 : ∀ a b, Anchos F18.intercambio a b ↔ a = P18.anchoF ∧ b = P18.anchoC := by
  have h : F18.intercambio = F18 := by decide
  rw [h]
  exact ficha18

theorem paqP18 : PaqP F18 :=
  paqP_de (M := 1) par18 uni18 (by decide) (by decide) (by decide) (by decide) tabla18
    (by decide) .p12 .fila (by decide) (by decide) inter18

theorem inter19 : ∀ a b, Anchos F19.intercambio a b ↔ a = P19.anchoF ∧ b = P19.anchoC := by
  have h : F19.intercambio = F24 := by decide
  rw [h]
  intro a b
  have hf : P24.anchoF = P19.anchoF := by decide
  have hc : P24.anchoC = P19.anchoC := by decide
  rw [ficha24 a b, hf, hc]

theorem paqP19 : PaqP F19 :=
  paqP_de (M := 2) par19 uni19 (by decide) (by decide) (by decide) (by decide) tabla19
    (by decide) .p14 .fila (by decide) (by decide) inter19

theorem inter20 : ∀ a b, Anchos F20.intercambio a b ↔ a = P20.anchoF ∧ b = P20.anchoC := by
  have h : F20.intercambio = F21 := by decide
  rw [h]
  intro a b
  have hf : P21.anchoF = P20.anchoF := by decide
  have hc : P21.anchoC = P20.anchoC := by decide
  rw [ficha21 a b, hf, hc]

theorem paqP20 : PaqP F20 :=
  paqP_de (M := 2) par20 uni20 (by decide) (by decide) (by decide) (by decide) tabla20
    (by decide) .p24 .col (by decide) (by decide) inter20

theorem inter21 : ∀ a b, Anchos F21.intercambio a b ↔ a = P21.anchoF ∧ b = P21.anchoC := by
  have h : F21.intercambio = F20 := by decide
  rw [h]
  intro a b
  have hf : P20.anchoF = P21.anchoF := by decide
  have hc : P20.anchoC = P21.anchoC := by decide
  rw [ficha20 a b, hf, hc]

theorem paqP21 : PaqP F21 :=
  paqP_de (M := 2) par21 uni21 (by decide) (by decide) (by decide) (by decide) tabla21
    (by decide) .p13 .col (by decide) (by decide) inter21

theorem inter22 : ∀ a b, Anchos F22.intercambio a b ↔ a = P22.anchoF ∧ b = P22.anchoC := by
  have h : F22.intercambio = F22 := by decide
  rw [h]
  exact ficha22

theorem paqP22 : PaqP F22 :=
  paqP_de (M := 3) par22 uni22 (by decide) (by decide) (by decide) (by decide) tabla22
    (by decide) .p34 .col (by decide) (by decide) inter22

theorem inter23 : ∀ a b, Anchos F23.intercambio a b ↔ a = P23.anchoF ∧ b = P23.anchoC := by
  have h : F23.intercambio = F25 := by decide
  rw [h]
  intro a b
  have hf : P25.anchoF = P23.anchoF := by decide
  have hc : P25.anchoC = P23.anchoC := by decide
  rw [ficha25 a b, hf, hc]

theorem paqP23 : PaqP F23 :=
  paqP_de (M := 2) par23 uni23 (by decide) (by decide) (by decide) (by decide) tabla23
    (by decide) .p13 .col (by decide) (by decide) inter23

theorem inter24 : ∀ a b, Anchos F24.intercambio a b ↔ a = P24.anchoF ∧ b = P24.anchoC := by
  have h : F24.intercambio = F19 := by decide
  rw [h]
  intro a b
  have hf : P19.anchoF = P24.anchoF := by decide
  have hc : P19.anchoC = P24.anchoC := by decide
  rw [ficha19 a b, hf, hc]

theorem paqP24 : PaqP F24 :=
  paqP_de (M := 2) par24 uni24 (by decide) (by decide) (by decide) (by decide) tabla24
    (by decide) .p24 .fila (by decide) (by decide) inter24

theorem inter25 : ∀ a b, Anchos F25.intercambio a b ↔ a = P25.anchoF ∧ b = P25.anchoC := by
  have h : F25.intercambio = F23 := by decide
  rw [h]
  intro a b
  have hf : P23.anchoF = P25.anchoF := by decide
  have hc : P23.anchoC = P25.anchoC := by decide
  rw [ficha23 a b, hf, hc]

theorem paqP25 : PaqP F25 :=
  paqP_de (M := 2) par25 uni25 (by decide) (by decide) (by decide) (by decide) tabla25
    (by decide) .p13 .fila (by decide) (by decide) inter25

theorem inter26 : ∀ a b, Anchos F26.intercambio a b ↔ a = P26.anchoF ∧ b = P26.anchoC := by
  have h : F26.intercambio = F26 := by decide
  rw [h]
  exact ficha26

theorem paqP26 : PaqP F26 :=
  paqP_de (M := 3) par26 uni26 (by decide) (by decide) (by decide) (by decide) tabla26
    (by decide) .p34 .fila (by decide) (by decide) inter26

theorem inter27 : ∀ a b, Anchos F27.intercambio a b ↔ a = P27.anchoF ∧ b = P27.anchoC := by
  have h : F27.intercambio = F27 := by decide
  rw [h]
  exact ficha27

theorem paqP27 : PaqP F27 :=
  paqP_de (M := 1) par27 uni27 (by decide) (by decide) (by decide) (by decide) tabla27
    (by decide) .p12 .fila (by decide) (by decide) inter27

theorem inter28 : ∀ a b, Anchos F28.intercambio a b ↔ a = P28.anchoF ∧ b = P28.anchoC := by
  have h : F28.intercambio = F33 := by decide
  rw [h]
  intro a b
  have hf : P33.anchoF = P28.anchoF := by decide
  have hc : P33.anchoC = P28.anchoC := by decide
  rw [ficha33 a b, hf, hc]

theorem paqP28 : PaqP F28 :=
  paqP_de (M := 2) par28 uni28 (by decide) (by decide) (by decide) (by decide) tabla28
    (by decide) .p14 .fila (by decide) (by decide) inter28

theorem inter29 : ∀ a b, Anchos F29.intercambio a b ↔ a = P29.anchoF ∧ b = P29.anchoC := by
  have h : F29.intercambio = F30 := by decide
  rw [h]
  intro a b
  have hf : P30.anchoF = P29.anchoF := by decide
  have hc : P30.anchoC = P29.anchoC := by decide
  rw [ficha30 a b, hf, hc]

theorem paqP29 : PaqP F29 :=
  paqP_de (M := 2) par29 uni29 (by decide) (by decide) (by decide) (by decide) tabla29
    (by decide) .p24 .col (by decide) (by decide) inter29

theorem inter30 : ∀ a b, Anchos F30.intercambio a b ↔ a = P30.anchoF ∧ b = P30.anchoC := by
  have h : F30.intercambio = F29 := by decide
  rw [h]
  intro a b
  have hf : P29.anchoF = P30.anchoF := by decide
  have hc : P29.anchoC = P30.anchoC := by decide
  rw [ficha29 a b, hf, hc]

theorem paqP30 : PaqP F30 :=
  paqP_de (M := 2) par30 uni30 (by decide) (by decide) (by decide) (by decide) tabla30
    (by decide) .p13 .col (by decide) (by decide) inter30

theorem inter31 : ∀ a b, Anchos F31.intercambio a b ↔ a = P31.anchoF ∧ b = P31.anchoC := by
  have h : F31.intercambio = F31 := by decide
  rw [h]
  exact ficha31

theorem paqP31 : PaqP F31 :=
  paqP_de (M := 3) par31 uni31 (by decide) (by decide) (by decide) (by decide) tabla31
    (by decide) .p34 .col (by decide) (by decide) inter31

theorem inter32 : ∀ a b, Anchos F32.intercambio a b ↔ a = P32.anchoF ∧ b = P32.anchoC := by
  have h : F32.intercambio = F34 := by decide
  rw [h]
  intro a b
  have hf : P34.anchoF = P32.anchoF := by decide
  have hc : P34.anchoC = P32.anchoC := by decide
  rw [ficha34 a b, hf, hc]

theorem paqP32 : PaqP F32 :=
  paqP_de (M := 2) par32 uni32 (by decide) (by decide) (by decide) (by decide) tabla32
    (by decide) .p13 .col (by decide) (by decide) inter32

theorem inter33 : ∀ a b, Anchos F33.intercambio a b ↔ a = P33.anchoF ∧ b = P33.anchoC := by
  have h : F33.intercambio = F28 := by decide
  rw [h]
  intro a b
  have hf : P28.anchoF = P33.anchoF := by decide
  have hc : P28.anchoC = P33.anchoC := by decide
  rw [ficha28 a b, hf, hc]

theorem paqP33 : PaqP F33 :=
  paqP_de (M := 2) par33 uni33 (by decide) (by decide) (by decide) (by decide) tabla33
    (by decide) .p24 .fila (by decide) (by decide) inter33

theorem inter34 : ∀ a b, Anchos F34.intercambio a b ↔ a = P34.anchoF ∧ b = P34.anchoC := by
  have h : F34.intercambio = F32 := by decide
  rw [h]
  intro a b
  have hf : P32.anchoF = P34.anchoF := by decide
  have hc : P32.anchoC = P34.anchoC := by decide
  rw [ficha32 a b, hf, hc]

theorem paqP34 : PaqP F34 :=
  paqP_de (M := 2) par34 uni34 (by decide) (by decide) (by decide) (by decide) tabla34
    (by decide) .p13 .fila (by decide) (by decide) inter34

theorem inter35 : ∀ a b, Anchos F35.intercambio a b ↔ a = P35.anchoF ∧ b = P35.anchoC := by
  have h : F35.intercambio = F35 := by decide
  rw [h]
  exact ficha35

theorem paqP35 : PaqP F35 :=
  paqP_de (M := 3) par35 uni35 (by decide) (by decide) (by decide) (by decide) tabla35
    (by decide) .p34 .fila (by decide) (by decide) inter35

/-! ## Ensamblaje -/

theorem paquetesP : ∀ F ∈ figuras, PaqP F := by
  rw [lista]
  exact
    todo_cons paqP00 (todo_cons paqP01 (todo_cons paqP02 (todo_cons paqP03 (todo_cons paqP04
    (todo_cons paqP05 (todo_cons paqP06 (todo_cons paqP07 (todo_cons paqP08 (todo_cons paqP09
    (todo_cons paqP10 (todo_cons paqP11 (todo_cons paqP12 (todo_cons paqP13 (todo_cons paqP14
    (todo_cons paqP15 (todo_cons paqP16 (todo_cons paqP17 (todo_cons paqP18 (todo_cons paqP19
    (todo_cons paqP20 (todo_cons paqP21 (todo_cons paqP22 (todo_cons paqP23 (todo_cons paqP24
    (todo_cons paqP25 (todo_cons paqP26 (todo_cons paqP27 (todo_cons paqP28 (todo_cons paqP29
    (todo_cons paqP30 (todo_cons paqP31 (todo_cons paqP32 (todo_cons paqP33 (todo_cons paqP34
    (todo_cons paqP35 todo_nil)))))))))))))))))))))))))))))))))))

theorem l21_en : ∀ F ∈ l21, F ∈ figuras := by rw [lista]; decide
theorem l22_en : ∀ F ∈ l22, F ∈ figuras := by rw [lista]; decide
theorem inter_en : ∀ F ∈ figuras, F.intercambio ∈ figuras := by rw [lista]; decide
theorem inter_inv : ∀ F ∈ figuras, F.intercambio.intercambio = F := by rw [lista]; decide

/-! ## Los cinco enunciados -/

theorem q1 : Q1 := by
  unfold Q1
  exact fun F hF => (paquetesP F hF).par

theorem q2 : Q2 := by
  unfold Q2
  exact fun F hF => (paquetesP F hF).uni

theorem q3 : Q3 := by
  unfold Q3
  exact ⟨clase_de l21 (by decide) (by decide) l21_en (fun F hF => (paquetesP F hF).c21)
      (by decide) (by decide) (by decide) (by decide),
    clase_de l22 (by decide) (by decide) l22_en (fun F hF => (paquetesP F hF).c22)
      (by decide) (by decide) (by decide) (by decide)⟩

theorem q4 : Q4 := by
  unfold Q4
  exact fun F hF => (paquetesP F hF).maxc

theorem q5 : Q5 := by
  unfold Q5
  exact fun F hF => ⟨inter_en F hF, inter_inv F hF, (paquetesP F hF).inter⟩

/-- El enunciado completo de la paridad directa. -/
theorem paridadDirecta : ParidadDirecta := ⟨q1, q2, q3, q4, q5⟩

end ReinasFiguras
