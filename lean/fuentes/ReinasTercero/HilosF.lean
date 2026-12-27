import ReinasTercero.HilosE

/-! # Hilos, parte F: la casilla donde se cortan dos líneas

La casilla de dos líneas de familias distintas tiene cuatro caras. Las que dependen de las dos líneas serán las
caras del hilo; las otras son el rango de un extremo axial. Cada una de las primeras se deja quieta con el paso
par de una línea dado y el de la otra a elegir, y las parejas, en bloque. El rango de una línea oblicua sale de
la casilla: ponerlo como cara sobraría y rompería las parejas. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} {L : List (Cara Bool)}

/-! ## 1. La casilla en los dos extremos -/

theorem hi_formas (v w : Bool) : co_formas s lee1 v w = s.c v w := by
  cases w <;> simp [co_formas,lee1,Pi.single_apply]

theorem hi_traeC (C : Cara Bool) (w : Bool) :
    (co_trae m (co_formas s lee1) C).c w = C.c false * s.c false w + C.c true * s.c true w := by
  simp only [co_trae,Fintype.sum_bool,hi_formas]; ring

theorem hi_traeEn (C : Cara Bool) (n : ℕ) (y : Bool → ℤ) : (co_trae m (co_formas s lee1) C).en n y =
    C.c false * (s.c false false * y false + s.c false true * y true) +
      C.c true * (s.c true false * y false + s.c true true * y true) + ((m:ℤ)+1)*C.a*n + ((m:ℤ)+1)*C.b := by
  have e : (co_trae m (co_formas s lee1) C).en n y = (co_trae m (co_formas s lee1) C).c true * y true +
      (co_trae m (co_formas s lee1) C).c false * y false + ((m:ℤ)+1)*C.a*n + ((m:ℤ)+1)*C.b := by
    unfold Cara.en afin
    rw [Fintype.sum_bool]; rfl
  rw [e,hi_traeC,hi_traeC]; ring

/-- Si las dos líneas suben en bloque, la casilla sube (a, b). -/
theorem hi_casilla (h : cruza F G = some (m,s)) (a b : ℤ) (t : Bool) :
    s.c t false * sigue F a b + s.c t true * sigue G a b = ((m:ℤ)+1) * if t then b else a := by
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> cases t <;> simp [lee1,sigue] <;> ring

theorem hi_traeVal (h : cruza F G = some (m,s)) (C : Cara Bool) (a b : ℤ) :
    co_val (co_trae m (co_formas s lee1) C).c (hi_bl F G a b) = ((m:ℤ)+1) * (C.c false * a + C.c true * b) := by
  unfold co_val
  rw [Fintype.sum_bool,hi_traeC,hi_traeC]
  have k := hi_casilla h a b false
  have k' := hi_casilla h a b true
  simp only [Bool.false_eq_true,if_false,if_true] at k k'
  simp only [hi_bl,Bool.false_eq_true,if_false,if_true]
  linear_combination C.c false * k + C.c true * k'

theorem hi_traeSube (h : cruza F G = some (m,s)) (C : Cara Bool) (a b : ℤ) :
    (co_trae m (co_formas s lee1) C).sube (hi_bl F G a b) =
      ((m:ℤ)+1) * (C.c false * a + C.c true * b + 2*C.a) := by
  have e : (co_trae m (co_formas s lee1) C).sube (hi_bl F G a b) =
      co_val (co_trae m (co_formas s lee1) C).c (hi_bl F G a b) + 2*(((m:ℤ)+1)*C.a) := rfl
  rw [e,hi_traeVal h]; ring

/-! ## 2. Las caras y los muros se mueven en bloque -/

/-- Cada cara de la casilla mira la fila o la columna, y se deja quieta moviéndola cero o dos. -/
theorem hi_caraUna {C : Cara Bool} (hC : C ∈ (redCasilla []).caras) :
    ∃ t : Bool, C.c (!t) = 0 ∧ ∃ x ∈ ({0,2} : Set ℤ), C.c t * x + 2*C.a = 0 := by
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ⟨false,by simp,0,by simp,by simp⟩
  · exact ⟨false,by simp,2,by simp,by simp⟩
  · exact ⟨true,by simp,0,by simp,by simp⟩
  · exact ⟨true,by simp,2,by simp,by simp⟩

theorem hi_muroUno {C : Cara Bool} (hC : C ∈ (redCasilla []).muros) : (∃ a ∈ ({0,2} : Set ℤ),
    ∃ b ∈ ({0,2} : Set ℤ), C.c false * a + C.c true * b + 2*C.a = 0) ∧ C.c ≠ 0 := by
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC
  have no {C : Cara Bool} (h : C.c false = 1) : C.c ≠ 0 := fun e => by rw [e] at h; simp at h
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨0,by simp,0,by simp,by simp⟩,no (by simp)⟩
  · exact ⟨⟨2,by simp,0,by simp,by simp⟩,no (by simp)⟩
  · exact ⟨⟨0,by simp,2,by simp,by simp⟩,no (by simp)⟩
  · exact ⟨⟨2,by simp,0,by simp,by simp⟩,no (by simp)⟩
  · exact ⟨⟨0,by simp,0,by simp,by simp⟩,no (by simp)⟩
  · exact ⟨⟨2,by simp,2,by simp,by simp⟩,no (by simp)⟩

/-- Dos caras no proporcionales de la casilla: una mira la fila y la otra la columna. -/
theorem hi_cruceDos (h : cruza F G = some (m,s)) {C C' : Cara Bool} (hC : C ∈ (co_redCruce m s lee1 L).caras)
    (hC' : C' ∈ (co_redCruce m s lee1 L).caras) (l : Libres C C') : hi_Junto F G C C' := by
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
  obtain ⟨D',hD',rfl⟩ := List.mem_map.mp hC'
  have l : Libres D D' := hi_libres (co_formas s lee1) rfl rfl l
  obtain ⟨t,k0,x,hx,k⟩ := hi_caraUna hD
  obtain ⟨t',k0',x',hx',k'⟩ := hi_caraUna hD'
  unfold hi_Junto
  simp only [hi_traeSube h]
  cases t <;> cases t' <;> simp only [Bool.not_false,Bool.not_true] at k0 k0'
  · obtain ⟨v,w,l⟩ := l
    exact absurd (by cases v <;> cases w <;> simp [k0,k0',mul_comm]) l
  · exact ⟨x,hx,x',hx',by rw [k0]; linear_combination ((m:ℤ)+1)*k,by rw [k0']; linear_combination ((m:ℤ)+1)*k'⟩
  · exact ⟨x',hx',x,hx,by rw [k0]; linear_combination ((m:ℤ)+1)*k,by rw [k0']; linear_combination ((m:ℤ)+1)*k'⟩
  · obtain ⟨v,w,l⟩ := l
    exact absurd (by cases v <;> cases w <;> simp [k0,k0',mul_comm]) l

/-! ## 3. Qué caras dependen de las dos líneas -/

/-- Una cara de la casilla depende de las dos líneas con coeficientes ±1 o es el rango de un extremo axial. -/
theorem hi_cruceTipo (h : cruza F G = some (m,s)) {C : Cara Bool} (hC : C ∈ (co_redCruce m s lee1 L).caras) :
    ((C.c false = 1 ∨ C.c false = -1) ∧ (C.c true = 1 ∨ C.c true = -1)) ∨
      (¬ Oblicua F ∧ C ∈ rangoCaras F false) ∨ ¬ Oblicua G ∧ C ∈ rangoCaras G true := by
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
  have e (c : Bool → ℤ) (a b : ℤ) : co_trae m (co_formas s lee1) D = ⟨c,a,b⟩ ↔
      (D.c false * s.c false false + D.c true * s.c true false = c false ∧
        D.c false * s.c false true + D.c true * s.c true true = c true) ∧
          ((m:ℤ)+1)*D.a = a ∧ ((m:ℤ)+1)*D.b = b := by
    rw [← hi_traeC (m := m),← hi_traeC (m := m)]
    constructor
    · rintro k; rw [k]; refine ⟨⟨rfl,rfl⟩,?_,?_⟩
      · exact congrArg Cara.a k
      · exact congrArg Cara.b k
    · rintro ⟨⟨k1,k2⟩,k3,k4⟩
      have : (co_trae m (co_formas s lee1) D).c = c := funext fun b => by cases b <;> assumption
      rw [← this,← k3,← k4]; rfl
  simp only [hi_traeC]
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hD
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;>
    simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false,e,Oblicua] <;>
    rcases hD with rfl | rfl | rfl | rfl <;> simp [lee1]

/-- El rango de un extremo axial está entre las caras de la casilla. -/
theorem hi_cruceRango (h : cruza F G = some (m,s)) :
    (¬ Oblicua F → ∀ C ∈ rangoCaras F false, C ∈ (co_redCruce m s lee1 L).caras) ∧
      (¬ Oblicua G → ∀ C ∈ rangoCaras G true, C ∈ (co_redCruce m s lee1 L).caras) := by
  have e {C D : Cara Bool} (hD : D ∈ (redCasilla []).caras)
      (k : (D.c false * s.c false false + D.c true * s.c true false = C.c false ∧
        D.c false * s.c false true + D.c true * s.c true true = C.c true) ∧
          ((m:ℤ)+1)*D.a = C.a ∧ ((m:ℤ)+1)*D.b = C.b) : C ∈ (co_redCruce m s lee1 L).caras := by
    refine List.mem_map.mpr ⟨D,hD,?_⟩
    obtain ⟨⟨k1,k2⟩,k3,k4⟩ := k
    have : (co_trae m (co_formas s lee1) D).c = C.c := funext fun b => by
      rw [hi_traeC]; cases b <;> assumption
    cases C
    simp only at this k3 k4
    rw [← this,← k3,← k4]; rfl
  have r1 : (⟨fun b => if b then 0 else 1,0,0⟩ : Cara Bool) ∈ (redCasilla []).caras := List.mem_cons_self
  have r2 : (⟨-fun b => if b then 0 else 1,1,-1⟩ : Cara Bool) ∈ (redCasilla []).caras :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have r3 : (⟨fun b => if b then 1 else 0,0,0⟩ : Cara Bool) ∈ (redCasilla []).caras :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have r4 : (⟨-fun b => if b then 1 else 0,1,-1⟩ : Cara Bool) ∈ (redCasilla []).caras :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  constructor <;> intro o C hC <;> cases F <;> cases G <;>
    simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl⟩ := h <;>
    simp only [Oblicua,reduceCtorEq,or_false,or_true,not_false_eq_true,not_true_eq_false] at o <;>
    simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;> rcases hC with rfl | rfl <;>
    first
      | (refine e r1 ?_; solve | simp [lee1])
      | (refine e r2 ?_; solve | simp [lee1])
      | (refine e r3 ?_; solve | simp [lee1])
      | (refine e r4 ?_; solve | simp [lee1])

/-- Si la casilla está en el tablero, las dos líneas son del tablero. -/
theorem hi_cruceAcota (h : cruza F G = some (m,s)) {n : ℕ} {y : Bool → ℤ}
    (hy : ∀ C ∈ (co_redCruce m s lee1 L).caras, 0 ≤ C.en n y) :
    y false ∈ lineasFis n F ∧ y true ∈ lineasFis n G := by
  have k (D) (hD : D ∈ (redCasilla []).caras) := hy _ (List.mem_map.mpr ⟨D,hD,rfl⟩)
  simp only [hi_traeEn,redCasilla,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true] at k
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> simp [lee1] at k <;> simp only [lineasFis,mem_Ico,mem_Ioo] <;> omega

end
end ReinasTercero
