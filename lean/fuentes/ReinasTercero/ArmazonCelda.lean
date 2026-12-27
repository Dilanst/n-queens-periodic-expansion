import ReinasTercero.ArmazonBase

/-! # Armazones, 2: la casilla donde se cortan dos líneas

Lo que hace falta de `co_redCruce`: qué línea falta en cada forma, las cuatro caras escritas con la forma de la
fila y la de la columna, y cómo sube todo cuando las dos líneas suben con las casillas. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {W : Type} [Fintype W] {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} {L : List (Cara Bool)}
variable {τ : Bool → W → ℤ}

/-! ## 1. Los coeficientes de la fila y de la columna -/

/-- Cada línea entra en cada forma con coeficiente 0, 1 o −1. Si no entra la segunda, la forma es la primera
línea, que es axial. -/
theorem ar_cruzaFormas (h : cruza F G = some (m,s)) (e : Bool) :
    (s.c e true = 0 ∨ s.c e true = 1 ∨ s.c e true = -1) ∧
    (s.c e false = 0 ∨ s.c e false = 1 ∨ s.c e false = -1) ∧
    (s.c e true = 0 → m = 0 ∧ s.c e false = 1 ∧
      ∀ (n : ℕ) (v : ℤ), v ∈ lineasFis n F → 0 ≤ v ∧ v ≤ (n:ℤ)-1) := by
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> cases e <;>
    simp [lee1,Pi.single_apply,lineasFis] <;> intro n v h1 h2 <;> constructor <;> omega

/-- Cuando las líneas suben con las casillas, las formas suben la fila y la columna. -/
theorem ar_cruzaBloque (h : cruza F G = some (m,s)) (a b : ℤ) (e : Bool) :
    s.c e true * sigue G a b + s.c e false * sigue F a b = ((m:ℤ)+1) * (if e then b else a) := by
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> cases e <;> simp [lee1,Pi.single_apply,sigue] <;> ring

/-- Sólo hay que dividir en el cruce de las dos oblicuas. -/
theorem ar_cruzaM (h : cruza F G = some (m,s)) : m = 0 ∨ m = 1 ∧ Oblicua F ∧ Oblicua G := by
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> simp [Oblicua]

theorem ar_valForma (s : Cambio Bool Bool) (τ : Bool → W → ℤ) (e : Bool) (y : W → ℤ) :
    co_val (co_formas s τ e) y = s.c e true * co_val (τ true) y + s.c e false * co_val (τ false) y := by
  unfold co_val co_formas
  simp only [Fintype.sum_bool,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

/-! ## 2. Las cuatro caras -/

/-- Las dos caras de una forma: f ≥ 0 (`false`) y f ≤ (m + 1)(n − 1) (`true`). -/
def ar_cara (m : ℕ) (f : W → ℤ) (t : Bool) : Cara W := if t then ⟨-f,(m:ℤ)+1,-((m:ℤ)+1)⟩ else ⟨f,0,0⟩

theorem ar_caraEn (m : ℕ) (f : W → ℤ) (t : Bool) (n : ℕ) (y : W → ℤ) :
    (ar_cara m f t).en n y = if t then ((m:ℤ)+1)*((n:ℤ)-1) - co_val f y else co_val f y := by
  cases t
  · simp [ar_cara,Cara.en,afin,co_val]
  · simp only [ar_cara,if_true,Cara.en,afin,co_val,Pi.neg_apply,neg_mul,sum_neg_distrib]; ring

theorem ar_caraSube (m : ℕ) (f : W → ℤ) (t : Bool) (z : W → ℤ) :
    (ar_cara m f t).sube z = if t then 2*((m:ℤ)+1) - co_val f z else co_val f z := by
  cases t
  · simp [ar_cara,Cara.sube,co_val]
  · simp only [ar_cara,if_true,Cara.sube,co_val,Pi.neg_apply,neg_mul,sum_neg_distrib]; ring

theorem ar_caraC (m : ℕ) (f : W → ℤ) (t : Bool) (w : W) :
    (ar_cara m f t).c w = if t then -f w else f w := by cases t <;> simp [ar_cara]

theorem ar_carasCelda {C : Cara W} :
    C ∈ (co_redCruce m s τ L).caras ↔ ∃ e t, C = ar_cara m (co_formas s τ e) t := by
  have k (f : Bool → ℤ) (a b : ℤ) : co_trae m (co_formas s τ) ⟨f,a,b⟩ =
      ⟨fun w => f true * co_formas s τ true w + f false * co_formas s τ false w,((m:ℤ)+1)*a,
        ((m:ℤ)+1)*b⟩ := by
    simp only [co_trae,Fintype.sum_bool]
  have q : (co_redCruce m s τ L).caras = [ar_cara m (co_formas s τ false) false,
      ar_cara m (co_formas s τ false) true,ar_cara m (co_formas s τ true) false,
      ar_cara m (co_formas s τ true) true] := by
    simp only [co_redCruce,redCasilla,List.map_cons,List.map_nil,k,ar_cara,Pi.neg_apply]
    simp
    constructor <;> rfl
  rw [q]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Bool.exists_bool]
  tauto

/-! ## 3. La casilla en bloque -/

/-- Un paso que sube las dos líneas con las casillas sube la fila en a y la columna en b, por m + 1. -/
theorem ar_formaBloque (h : cruza F G = some (m,s)) {a b : ℤ} {z : W → ℤ}
    (h1 : co_val (τ false) z = sigue F a b) (h2 : co_val (τ true) z = sigue G a b) (e : Bool) :
    co_val (co_formas s τ e) z = ((m:ℤ)+1) * (if e then b else a) := by
  rw [ar_valForma,h1,h2,ar_cruzaBloque h]

theorem ar_traeBloque (h : cruza F G = some (m,s)) {a b : ℤ} {z : W → ℤ}
    (h1 : co_val (τ false) z = sigue F a b) (h2 : co_val (τ true) z = sigue G a b) (U : Cara Bool) :
    co_val (co_trae m (co_formas s τ) U).c z = ((m:ℤ)+1) * (U.c true * b + U.c false * a) ∧
    (co_trae m (co_formas s τ) U).sube z = ((m:ℤ)+1) * (U.c true * b + U.c false * a + 2*U.a) := by
  have k : co_val (co_trae m (co_formas s τ) U).c z = ((m:ℤ)+1) * (U.c true * b + U.c false * a) := by
    have e : co_val (co_trae m (co_formas s τ) U).c z = ∑ v, U.c v * lleva (co_formas s τ) z v :=
      traeSuma (co_formas s τ) U.c z
    have f (v : Bool) : lleva (co_formas s τ) z v = ((m:ℤ)+1) * (if v then b else a) :=
      ar_formaBloque h h1 h2 v
    rw [e]
    simp only [f,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
    ring
  refine ⟨k,?_⟩
  have e : (co_trae m (co_formas s τ) U).sube z =
      co_val (co_trae m (co_formas s τ) U).c z + 2*(((m:ℤ)+1)*U.a) := rfl
  rw [e,k]; ring

/-- Cada cara de la casilla se queda quieta con un paso en bloque de 0 o 2. -/
theorem ar_caraQuieta (h : cruza F G = some (m,s)) {C : Cara W} (hC : C ∈ (co_redCruce m s τ L).caras) :
    ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), ∀ z : W → ℤ, co_val (τ false) z = sigue F a b →
      co_val (τ true) z = sigue G a b → C.sube z = 0 := by
  obtain ⟨e,t,rfl⟩ := ar_carasCelda.mp hC
  refine ⟨if t then 2 else 0,by cases t <;> simp,if t then 2 else 0,by cases t <;> simp,fun z h1 h2 => ?_⟩
  rw [ar_caraSube,ar_formaBloque h h1 h2]
  cases t <;> cases e <;> simp <;> ring

/-- Y cada muro. -/
theorem ar_muroQuieto (h : cruza F G = some (m,s)) {U : Cara W} (hU : U ∈ (co_redCruce m s τ L).muros) :
    ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), ∀ z : W → ℤ, co_val (τ false) z = sigue F a b →
      co_val (τ true) z = sigue G a b → U.sube z = 0 := by
  obtain ⟨U,hU',rfl⟩ := List.mem_map.mp hU
  suffices k : ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), U.c true * b + U.c false * a + 2*U.a = 0 by
    obtain ⟨a,ha,b,hb,k⟩ := k
    exact ⟨a,ha,b,hb,fun z h1 h2 => by rw [(ar_traeBloque h h1 h2 U).2,k,mul_zero]⟩
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hU'
  rcases hU' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by simp,0,by simp,by simp⟩
  · exact ⟨2,by simp,0,by simp,by simp⟩
  · exact ⟨0,by simp,2,by simp,by simp⟩
  · exact ⟨2,by simp,0,by simp,by simp⟩
  · exact ⟨0,by simp,0,by simp,by simp⟩
  · exact ⟨2,by simp,2,by simp,by simp⟩

/-- Ni los muros ni las mallas se quedan quietos en todos los pasos en bloque. -/
theorem ar_celdaMueve (h : cruza F G = some (m,s)) (hL : ∀ U ∈ L, U.c ≠ 0) {U : Cara W}
    (hU : U ∈ (co_redCruce m s τ L).muros ++ (co_redCruce m s τ L).mallas) :
    ∃ a b : ℤ, ∀ z : W → ℤ, co_val (τ false) z = sigue F a b → co_val (τ true) z = sigue G a b →
      co_val U.c z ≠ 0 := by
  have k : ∃ U' : Cara Bool, U'.c ≠ 0 ∧ co_trae m (co_formas s τ) U' = U := by
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨U',hU',e⟩ := List.mem_map.mp hU
      refine ⟨U',fun a => ?_,e⟩
      have e1 := congrFun a false
      simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hU'
      rcases hU' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at e1
    · obtain ⟨U',hU',e⟩ := List.mem_map.mp hU
      exact ⟨U',hL U' hU',e⟩
  obtain ⟨U',hU',rfl⟩ := k
  have hq : (m:ℤ)+1 ≠ 0 := by positivity
  by_cases c : U'.c false = 0
  · refine ⟨0,1,fun z h1 h2 => ?_⟩
    rw [(ar_traeBloque h h1 h2 U').1]
    refine mul_ne_zero hq fun d => hU' (funext fun b => ?_)
    cases b
    · exact c
    · simpa using d
  · refine ⟨1,0,fun z h1 h2 => ?_⟩
    rw [(ar_traeBloque h h1 h2 U').1]
    exact mul_ne_zero hq (by simpa using c)

/-! ## 4. La región y los pasos lícitos -/

theorem ar_celdaLicito (h : cruza F G = some (m,s)) (z : W → ℤ) : (co_redCruce m s τ L).licito z ↔
    (Oblicua F → Oblicua G → (2:ℤ) ∣ co_val (τ false) z + co_val (τ true) z) := by
  have e : ∑ w, (τ false w + τ true w) * z w = co_val (τ false) z + co_val (τ true) z := by
    simp only [co_val,add_mul,sum_add_distrib]
  unfold Red.licito co_redCruce
  rcases ar_cruzaM h with rfl | ⟨rfl,o,o'⟩
  · simp only [if_true,List.not_mem_nil,false_implies,implies_true,true_iff]
    intro o o'
    exfalso
    cases F <;> cases G <;> simp [Oblicua,cruza] at o o' h
  · simp only [one_ne_zero,if_false,List.mem_singleton,forall_eq,e]
    exact ⟨fun a _ _ => a,fun a => a o o'⟩

/-- Si la casilla está en el tablero, las dos líneas también. -/
theorem ar_celdaRango (h : cruza F G = some (m,s)) {n : ℕ} {y : W → ℤ} (hd : (co_redCruce m s τ L).dentro n y) :
    co_val (τ false) y ∈ lineasFis n F ∧ co_val (τ true) y ∈ lineasFis n G := by
  obtain ⟨h1,h2⟩ := (co_redCruceDentro h τ L n y).mp hd
  have h2 := (dentroCasilla _ _ _).mp h2
  have k (b : Bool) := (co_parteVale h1 b).trans (co_formasVale s (co_cruzaCero h) τ n y b)
  obtain ⟨e1,e2⟩ := (cruzaPunto h n (fun b => co_val (τ b) y) _ _).mpr ⟨k false,k true⟩
  rw [e1,e2]
  constructor
  · cases F <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega
  · cases G <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega

end
end ReinasTercero
