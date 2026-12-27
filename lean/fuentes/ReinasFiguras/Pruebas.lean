import ReinasFiguras.Enunciados

/-!
# Piloto · pruebas

Fichero generado por un programa. Los lemas generales están escritos a mano; los
contenidos y las configuraciones de cada figura los propone el generador y los comprueba Lean.
-/

namespace ReinasFiguras

/-! ## Lemas generales -/

/-- E3: el contenido es único. -/
theorem unico {F : Fig} {φ : Conf → Int} {g h : Int}
    (hg : Contenido F φ g) (hh : Contenido F φ h) : g = h := by
  obtain ⟨g0, gd, vg, mg, eg⟩ := hg
  obtain ⟨h0, hd, vh, mh, eh⟩ := hh
  have h1 : g ∣ h := by rw [← eh]; exact gd vh mh
  have h2 : h ∣ g := by rw [← eg]; exact hd vg mg
  exact Int.dvd_antisymm g0 h0 h1 h2

/-- Los doce pares (par de casillas, eje). -/
def pares : List (Par × Eje) :=
  [(.p12, .fila), (.p12, .col), (.p13, .fila), (.p13, .col), (.p14, .fila), (.p14, .col),
   (.p23, .fila), (.p23, .col), (.p24, .fila), (.p24, .col), (.p34, .fila), (.p34, .col)]

theorem pares_completo : ∀ k e, (k, e) ∈ pares := by
  intro k e
  cases k <;> cases e <;> decide

instance decExistsPE (P : Par → Eje → Prop) [∀ k e, Decidable (P k e)] :
    Decidable (∃ k e, P k e) :=
  decidable_of_iff (∃ p ∈ pares, P p.1 p.2) (by
    constructor
    · rintro ⟨⟨k, e⟩, _, h⟩
      exact ⟨k, e, h⟩
    · rintro ⟨k, e, h⟩
      exact ⟨(k, e), pares_completo k e, h⟩)

instance decForallPE (P : Par → Eje → Prop) [∀ k e, Decidable (P k e)] :
    Decidable (∀ k e, P k e) :=
  decidable_of_iff (∀ p ∈ pares, P p.1 p.2) (by
    constructor
    · intro h k e
      exact h (k, e) (pares_completo k e)
    · intro h p _
      exact h p.1 p.2)

theorem tres_de_tabla {F : Fig} {T : Par → Eje → Int}
    (hT : ∀ k e, Contenido F (dif k e) (T k e)) : TieneTres F ↔ ∃ k e, T k e = 3 := by
  constructor
  · rintro ⟨k, e, h⟩
    exact ⟨k, e, unico (hT k e) h⟩
  · rintro ⟨k, e, h⟩
    exact ⟨k, e, by rw [← h]; exact hT k e⟩

theorem maxcont_de_tabla {F : Fig} {T : Par → Eje → Int} {m : Int}
    (hT : ∀ k e, Contenido F (dif k e) (T k e)) :
    MaxCont F m ↔ (∃ k e, T k e = m) ∧ ∀ k e, T k e ≤ m := by
  constructor
  · rintro ⟨⟨k, e, h⟩, hle⟩
    exact ⟨⟨k, e, unico (hT k e) h⟩, fun k e => hle k e (T k e) (hT k e)⟩
  · rintro ⟨⟨k, e, h⟩, hle⟩
    refine ⟨⟨k, e, by rw [← h]; exact hT k e⟩, ?_⟩
    intro k' e' g hg
    have h1 := unico (hT k' e') hg
    have h2 := hle k' e'
    omega

theorem todo_cons {P : Fig → Prop} {a : Fig} {l : List Fig} (ha : P a) (hl : ∀ F ∈ l, P F) :
    ∀ F ∈ a :: l, P F := by
  intro F hF
  cases hF with
  | head => exact ha
  | tail _ h => exact hl F h

theorem todo_nil {P : Fig → Prop} : ∀ F ∈ ([] : List Fig), P F := by
  intro F hF
  cases hF

/-! ## Las 36 figuras, en el orden de `figuras` -/

def F00 : Fig := ⟨.R, .C, .D, .D, .C⟩
def F01 : Fig := ⟨.R, .C, .D, .D, .A⟩
def F02 : Fig := ⟨.R, .C, .D, .A, .C⟩
def F03 : Fig := ⟨.R, .C, .A, .D, .C⟩
def F04 : Fig := ⟨.R, .C, .A, .A, .C⟩
def F05 : Fig := ⟨.R, .C, .A, .A, .D⟩
def F06 : Fig := ⟨.R, .D, .C, .A, .D⟩
def F07 : Fig := ⟨.R, .D, .A, .A, .C⟩
def F08 : Fig := ⟨.R, .D, .A, .A, .D⟩
def F09 : Fig := ⟨.C, .R, .D, .D, .R⟩
def F10 : Fig := ⟨.C, .R, .D, .D, .A⟩
def F11 : Fig := ⟨.C, .R, .D, .A, .R⟩
def F12 : Fig := ⟨.C, .R, .A, .D, .R⟩
def F13 : Fig := ⟨.C, .R, .A, .A, .R⟩
def F14 : Fig := ⟨.C, .R, .A, .A, .D⟩
def F15 : Fig := ⟨.C, .D, .R, .A, .D⟩
def F16 : Fig := ⟨.C, .D, .A, .A, .R⟩
def F17 : Fig := ⟨.C, .D, .A, .A, .D⟩
def F18 : Fig := ⟨.D, .R, .C, .C, .R⟩
def F19 : Fig := ⟨.D, .R, .C, .C, .A⟩
def F20 : Fig := ⟨.D, .R, .C, .A, .R⟩
def F21 : Fig := ⟨.D, .R, .A, .C, .R⟩
def F22 : Fig := ⟨.D, .R, .A, .A, .R⟩
def F23 : Fig := ⟨.D, .R, .A, .A, .C⟩
def F24 : Fig := ⟨.D, .C, .R, .A, .C⟩
def F25 : Fig := ⟨.D, .C, .A, .A, .R⟩
def F26 : Fig := ⟨.D, .C, .A, .A, .C⟩
def F27 : Fig := ⟨.A, .R, .C, .C, .R⟩
def F28 : Fig := ⟨.A, .R, .C, .C, .D⟩
def F29 : Fig := ⟨.A, .R, .C, .D, .R⟩
def F30 : Fig := ⟨.A, .R, .D, .C, .R⟩
def F31 : Fig := ⟨.A, .R, .D, .D, .R⟩
def F32 : Fig := ⟨.A, .R, .D, .D, .C⟩
def F33 : Fig := ⟨.A, .C, .R, .D, .C⟩
def F34 : Fig := ⟨.A, .C, .D, .D, .R⟩
def F35 : Fig := ⟨.A, .C, .D, .D, .C⟩

/-- Las figuras con contenido máximo uno, dos y tres. -/
def uno : List Fig := [F02, F03, F11, F12, F18, F27]
def dos : List Fig := [F00, F04, F08, F09, F13, F17, F19, F20, F21, F23, F24, F25, F28, F29, F30, F32, F33, F34]
def doce : List Fig := [F01, F05, F06, F07, F10, F14, F15, F16, F22, F26, F31, F35]

/-- Lo que se prueba de cada figura. -/
structure Paquete (F : Fig) : Prop where
  existe : ∀ k e, ∃ g, g ≤ 3 ∧ Contenido F (dif k e) g
  cota : ∀ k e g, Contenido F (dif k e) g → g ≤ 3
  solo34 : ∀ k e, Contenido F (dif k e) 3 → k = .p34
  tres : TieneTres F ↔ F ∈ doce
  max1 : MaxCont F 1 ↔ F ∈ uno
  max2 : MaxCont F 2 ↔ F ∈ dos
  max3 : MaxCont F 3 ↔ F ∈ doce

theorem paquete_de_tabla {F : Fig} {T : Par → Eje → Int}
    (hT : ∀ k e, Contenido F (dif k e) (T k e))
    (h3 : ∀ k e, T k e ≤ 3)
    (h34 : ∀ k e, T k e = 3 → k = .p34)
    (ht : (∃ k e, T k e = 3) ↔ F ∈ doce)
    (hm1 : ((∃ k e, T k e = 1) ∧ ∀ k e, T k e ≤ 1) ↔ F ∈ uno)
    (hm2 : ((∃ k e, T k e = 2) ∧ ∀ k e, T k e ≤ 2) ↔ F ∈ dos)
    (hm3 : ((∃ k e, T k e = 3) ∧ ∀ k e, T k e ≤ 3) ↔ F ∈ doce) : Paquete F :=
  { existe := fun k e => ⟨T k e, h3 k e, hT k e⟩
    cota := by
      intro k e g hg
      have h1 := unico (hT k e) hg
      have h2 := h3 k e
      omega
    solo34 := fun k e hg => h34 k e (unico (hT k e) hg)
    tres := (tres_de_tabla hT).trans ht
    max1 := (maxcont_de_tabla hT).trans hm1
    max2 := (maxcont_de_tabla hT).trans hm2
    max3 := (maxcont_de_tabla hT).trans hm3 }

/-! ### F00: familia común R; sitio 1 con C y D; sitio 2 con D y C; cruces C×D y D×C -/

theorem c00_p12_fila : Contenido F00 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c00_p12_col : Contenido F00 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p13_fila : Contenido F00 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p13_col : Contenido F00 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c00_p14_fila : Contenido F00 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p14_col : Contenido F00 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p23_fila : Contenido F00 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p23_col : Contenido F00 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p24_fila : Contenido F00 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p24_col : Contenido F00 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c00_p34_fila : Contenido F00 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c00_p34_col : Contenido F00 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F00, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T00 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 1
  | .p13, .fila => 1
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 1
  | .p24, .col => 0
  | .p34, .fila => 2
  | .p34, .col => 1

theorem tabla00 : ∀ k e, Contenido F00 (dif k e) (T00 k e) := by
  intro k e
  cases k <;> cases e
  · exact c00_p12_fila
  · exact c00_p12_col
  · exact c00_p13_fila
  · exact c00_p13_col
  · exact c00_p14_fila
  · exact c00_p14_col
  · exact c00_p23_fila
  · exact c00_p23_col
  · exact c00_p24_fila
  · exact c00_p24_col
  · exact c00_p34_fila
  · exact c00_p34_col

theorem paq00 : Paquete F00 :=
  paquete_de_tabla tabla00 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F01: familia común R; sitio 1 con C y D; sitio 2 con D y A; cruces C×D y D×A -/

theorem c01_p12_fila : Contenido F01 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c01_p12_col : Contenido F01 (dif .p12 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p13_fila : Contenido F01 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p13_col : Contenido F01 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c01_p14_fila : Contenido F01 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p14_col : Contenido F01 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p23_fila : Contenido F01 (dif .p23 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p23_col : Contenido F01 (dif .p23 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p24_fila : Contenido F01 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p24_col : Contenido F01 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p34_fila : Contenido F01 (dif .p34 .fila) 3 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c01_p34_col : Contenido F01 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F01, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T01 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 2
  | .p13, .fila => 2
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 2
  | .p23, .col => 2
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 3
  | .p34, .col => 1

theorem tabla01 : ∀ k e, Contenido F01 (dif k e) (T01 k e) := by
  intro k e
  cases k <;> cases e
  · exact c01_p12_fila
  · exact c01_p12_col
  · exact c01_p13_fila
  · exact c01_p13_col
  · exact c01_p14_fila
  · exact c01_p14_col
  · exact c01_p23_fila
  · exact c01_p23_col
  · exact c01_p24_fila
  · exact c01_p24_col
  · exact c01_p34_fila
  · exact c01_p34_col

theorem paq01 : Paquete F01 :=
  paquete_de_tabla tabla01 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F02: familia común R; sitio 1 con C y A; sitio 2 con D y C; cruces C×D y A×C -/

theorem c02_p12_fila : Contenido F02 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c02_p12_col : Contenido F02 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 (-1) (-1) 0 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p13_fila : Contenido F02 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p13_col : Contenido F02 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c02_p14_fila : Contenido F02 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p14_col : Contenido F02 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 (-1) (-1) 0 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p23_fila : Contenido F02 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p23_col : Contenido F02 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p24_fila : Contenido F02 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 (-1) (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c02_p24_col : Contenido F02 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c02_p34_fila : Contenido F02 (dif .p34 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c02_p34_col : Contenido F02 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 (-1) (-1) 0 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F02, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T02 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 1
  | .p13, .fila => 1
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 1
  | .p24, .col => 0
  | .p34, .fila => 0
  | .p34, .col => 1

theorem tabla02 : ∀ k e, Contenido F02 (dif k e) (T02 k e) := by
  intro k e
  cases k <;> cases e
  · exact c02_p12_fila
  · exact c02_p12_col
  · exact c02_p13_fila
  · exact c02_p13_col
  · exact c02_p14_fila
  · exact c02_p14_col
  · exact c02_p23_fila
  · exact c02_p23_col
  · exact c02_p24_fila
  · exact c02_p24_col
  · exact c02_p34_fila
  · exact c02_p34_col

theorem paq02 : Paquete F02 :=
  paquete_de_tabla tabla02 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F03: familia común R; sitio 1 con C y D; sitio 2 con A y C; cruces C×A y D×C -/

theorem c03_p12_fila : Contenido F03 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c03_p12_col : Contenido F03 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p13_fila : Contenido F03 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p13_col : Contenido F03 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c03_p14_fila : Contenido F03 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p14_col : Contenido F03 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p23_fila : Contenido F03 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p23_col : Contenido F03 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) (-1) 0 0 (-1) 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p24_fila : Contenido F03 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c03_p24_col : Contenido F03 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c03_p34_fila : Contenido F03 (dif .p34 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c03_p34_col : Contenido F03 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F03, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T03 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 1
  | .p13, .fila => 1
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 1
  | .p24, .col => 0
  | .p34, .fila => 0
  | .p34, .col => 1

theorem tabla03 : ∀ k e, Contenido F03 (dif k e) (T03 k e) := by
  intro k e
  cases k <;> cases e
  · exact c03_p12_fila
  · exact c03_p12_col
  · exact c03_p13_fila
  · exact c03_p13_col
  · exact c03_p14_fila
  · exact c03_p14_col
  · exact c03_p23_fila
  · exact c03_p23_col
  · exact c03_p24_fila
  · exact c03_p24_col
  · exact c03_p34_fila
  · exact c03_p34_col

theorem paq03 : Paquete F03 :=
  paquete_de_tabla tabla03 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F04: familia común R; sitio 1 con C y A; sitio 2 con A y C; cruces C×A y A×C -/

theorem c04_p12_fila : Contenido F04 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c04_p12_col : Contenido F04 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p13_fila : Contenido F04 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p13_col : Contenido F04 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c04_p14_fila : Contenido F04 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p14_col : Contenido F04 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p23_fila : Contenido F04 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p23_col : Contenido F04 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p24_fila : Contenido F04 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p24_col : Contenido F04 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c04_p34_fila : Contenido F04 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c04_p34_col : Contenido F04 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F04, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T04 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 1
  | .p13, .fila => 1
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 1
  | .p24, .col => 0
  | .p34, .fila => 2
  | .p34, .col => 1

theorem tabla04 : ∀ k e, Contenido F04 (dif k e) (T04 k e) := by
  intro k e
  cases k <;> cases e
  · exact c04_p12_fila
  · exact c04_p12_col
  · exact c04_p13_fila
  · exact c04_p13_col
  · exact c04_p14_fila
  · exact c04_p14_col
  · exact c04_p23_fila
  · exact c04_p23_col
  · exact c04_p24_fila
  · exact c04_p24_col
  · exact c04_p34_fila
  · exact c04_p34_col

theorem paq04 : Paquete F04 :=
  paquete_de_tabla tabla04 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F05: familia común R; sitio 1 con C y A; sitio 2 con A y D; cruces C×A y A×D -/

theorem c05_p12_fila : Contenido F05 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c05_p12_col : Contenido F05 (dif .p12 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p13_fila : Contenido F05 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p13_col : Contenido F05 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c05_p14_fila : Contenido F05 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 2 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p14_col : Contenido F05 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p23_fila : Contenido F05 (dif .p23 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p23_col : Contenido F05 (dif .p23 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 2 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p24_fila : Contenido F05 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 2 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p24_col : Contenido F05 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 2 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p34_fila : Contenido F05 (dif .p34 .fila) 3 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 2 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c05_p34_col : Contenido F05 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 (-2) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F05, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T05 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 2
  | .p13, .fila => 2
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 2
  | .p23, .col => 2
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 3
  | .p34, .col => 1

theorem tabla05 : ∀ k e, Contenido F05 (dif k e) (T05 k e) := by
  intro k e
  cases k <;> cases e
  · exact c05_p12_fila
  · exact c05_p12_col
  · exact c05_p13_fila
  · exact c05_p13_col
  · exact c05_p14_fila
  · exact c05_p14_col
  · exact c05_p23_fila
  · exact c05_p23_col
  · exact c05_p24_fila
  · exact c05_p24_col
  · exact c05_p34_fila
  · exact c05_p34_col

theorem paq05 : Paquete F05 :=
  paquete_de_tabla tabla05 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F06: familia común R; sitio 1 con D y A; sitio 2 con C y D; cruces D×C y A×D -/

theorem c06_p12_fila : Contenido F06 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c06_p12_col : Contenido F06 (dif .p12 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p13_fila : Contenido F06 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p13_col : Contenido F06 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p14_fila : Contenido F06 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p14_col : Contenido F06 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p23_fila : Contenido F06 (dif .p23 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p23_col : Contenido F06 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c06_p24_fila : Contenido F06 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p24_col : Contenido F06 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p34_fila : Contenido F06 (dif .p34 .fila) 3 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c06_p34_col : Contenido F06 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 2 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F06, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T06 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 2
  | .p13, .fila => 2
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 2
  | .p23, .col => 0
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 3
  | .p34, .col => 1

theorem tabla06 : ∀ k e, Contenido F06 (dif k e) (T06 k e) := by
  intro k e
  cases k <;> cases e
  · exact c06_p12_fila
  · exact c06_p12_col
  · exact c06_p13_fila
  · exact c06_p13_col
  · exact c06_p14_fila
  · exact c06_p14_col
  · exact c06_p23_fila
  · exact c06_p23_col
  · exact c06_p24_fila
  · exact c06_p24_col
  · exact c06_p34_fila
  · exact c06_p34_col

theorem paq06 : Paquete F06 :=
  paquete_de_tabla tabla06 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F07: familia común R; sitio 1 con D y A; sitio 2 con A y C; cruces D×A y A×C -/

theorem c07_p12_fila : Contenido F07 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c07_p12_col : Contenido F07 (dif .p12 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 2 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p13_fila : Contenido F07 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 2 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p13_col : Contenido F07 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 2 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p14_fila : Contenido F07 (dif .p14 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p14_col : Contenido F07 (dif .p14 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 2 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p23_fila : Contenido F07 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 2 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p23_col : Contenido F07 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p24_fila : Contenido F07 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p24_col : Contenido F07 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c07_p34_fila : Contenido F07 (dif .p34 .fila) 3 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-2) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c07_p34_col : Contenido F07 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 2 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F07, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T07 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 2
  | .p13, .fila => 1
  | .p13, .col => 1
  | .p14, .fila => 2
  | .p14, .col => 2
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 3
  | .p34, .col => 1

theorem tabla07 : ∀ k e, Contenido F07 (dif k e) (T07 k e) := by
  intro k e
  cases k <;> cases e
  · exact c07_p12_fila
  · exact c07_p12_col
  · exact c07_p13_fila
  · exact c07_p13_col
  · exact c07_p14_fila
  · exact c07_p14_col
  · exact c07_p23_fila
  · exact c07_p23_col
  · exact c07_p24_fila
  · exact c07_p24_col
  · exact c07_p34_fila
  · exact c07_p34_col

theorem paq07 : Paquete F07 :=
  paquete_de_tabla tabla07 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F08: familia común R; sitio 1 con D y A; sitio 2 con A y D; cruces D×A y A×D -/

theorem c08_p12_fila : Contenido F08 (dif .p12 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c08_p12_col : Contenido F08 (dif .p12 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p13_fila : Contenido F08 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p13_col : Contenido F08 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p14_fila : Contenido F08 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 1 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p14_col : Contenido F08 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p23_fila : Contenido F08 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 0 (-1) (-1) 0 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p23_col : Contenido F08 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 1 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p24_fila : Contenido F08 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 1 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p24_col : Contenido F08 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 1 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p34_fila : Contenido F08 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 0 1 1 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c08_p34_col : Contenido F08 (dif .p34 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F08, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

def T08 : Par → Eje → Int
  | .p12, .fila => 0
  | .p12, .col => 2
  | .p13, .fila => 1
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 2
  | .p34, .col => 0

theorem tabla08 : ∀ k e, Contenido F08 (dif k e) (T08 k e) := by
  intro k e
  cases k <;> cases e
  · exact c08_p12_fila
  · exact c08_p12_col
  · exact c08_p13_fila
  · exact c08_p13_col
  · exact c08_p14_fila
  · exact c08_p14_col
  · exact c08_p23_fila
  · exact c08_p23_col
  · exact c08_p24_fila
  · exact c08_p24_col
  · exact c08_p34_fila
  · exact c08_p34_col

theorem paq08 : Paquete F08 :=
  paquete_de_tabla tabla08 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F09: familia común C; sitio 1 con R y D; sitio 2 con D y R; cruces R×D y D×R -/

theorem c09_p12_fila : Contenido F09 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p12_col : Contenido F09 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c09_p13_fila : Contenido F09 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c09_p13_col : Contenido F09 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p14_fila : Contenido F09 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p14_col : Contenido F09 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p23_fila : Contenido F09 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p23_col : Contenido F09 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p24_fila : Contenido F09 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c09_p24_col : Contenido F09 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p34_fila : Contenido F09 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c09_p34_col : Contenido F09 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F09, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T09 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 0
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 2

theorem tabla09 : ∀ k e, Contenido F09 (dif k e) (T09 k e) := by
  intro k e
  cases k <;> cases e
  · exact c09_p12_fila
  · exact c09_p12_col
  · exact c09_p13_fila
  · exact c09_p13_col
  · exact c09_p14_fila
  · exact c09_p14_col
  · exact c09_p23_fila
  · exact c09_p23_col
  · exact c09_p24_fila
  · exact c09_p24_col
  · exact c09_p34_fila
  · exact c09_p34_col

theorem paq09 : Paquete F09 :=
  paquete_de_tabla tabla09 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F10: familia común C; sitio 1 con R y D; sitio 2 con D y A; cruces R×D y D×A -/

theorem c10_p12_fila : Contenido F10 (dif .p12 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p12_col : Contenido F10 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c10_p13_fila : Contenido F10 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c10_p13_col : Contenido F10 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p14_fila : Contenido F10 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p14_col : Contenido F10 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p23_fila : Contenido F10 (dif .p23 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p23_col : Contenido F10 (dif .p23 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p24_fila : Contenido F10 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p24_col : Contenido F10 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p34_fila : Contenido F10 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c10_p34_col : Contenido F10 (dif .p34 .col) 3 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F10, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T10 : Par → Eje → Int
  | .p12, .fila => 2
  | .p12, .col => 0
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 2
  | .p23, .col => 2
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 3

theorem tabla10 : ∀ k e, Contenido F10 (dif k e) (T10 k e) := by
  intro k e
  cases k <;> cases e
  · exact c10_p12_fila
  · exact c10_p12_col
  · exact c10_p13_fila
  · exact c10_p13_col
  · exact c10_p14_fila
  · exact c10_p14_col
  · exact c10_p23_fila
  · exact c10_p23_col
  · exact c10_p24_fila
  · exact c10_p24_col
  · exact c10_p34_fila
  · exact c10_p34_col

theorem paq10 : Paquete F10 :=
  paquete_de_tabla tabla10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F11: familia común C; sitio 1 con R y A; sitio 2 con D y R; cruces R×D y A×R -/

theorem c11_p12_fila : Contenido F11 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) (-1) 0 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p12_col : Contenido F11 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c11_p13_fila : Contenido F11 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c11_p13_col : Contenido F11 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p14_fila : Contenido F11 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) (-1) 0 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p14_col : Contenido F11 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p23_fila : Contenido F11 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p23_col : Contenido F11 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p24_fila : Contenido F11 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c11_p24_col : Contenido F11 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) (-1) 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p34_fila : Contenido F11 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) (-1) 0 0 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c11_p34_col : Contenido F11 (dif .p34 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F11, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

def T11 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 0
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 0

theorem tabla11 : ∀ k e, Contenido F11 (dif k e) (T11 k e) := by
  intro k e
  cases k <;> cases e
  · exact c11_p12_fila
  · exact c11_p12_col
  · exact c11_p13_fila
  · exact c11_p13_col
  · exact c11_p14_fila
  · exact c11_p14_col
  · exact c11_p23_fila
  · exact c11_p23_col
  · exact c11_p24_fila
  · exact c11_p24_col
  · exact c11_p34_fila
  · exact c11_p34_col

theorem paq11 : Paquete F11 :=
  paquete_de_tabla tabla11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F12: familia común C; sitio 1 con R y D; sitio 2 con A y R; cruces R×A y D×R -/

theorem c12_p12_fila : Contenido F12 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p12_col : Contenido F12 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c12_p13_fila : Contenido F12 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c12_p13_col : Contenido F12 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p14_fila : Contenido F12 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p14_col : Contenido F12 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p23_fila : Contenido F12 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 (-1) (-1) 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p23_col : Contenido F12 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p24_fila : Contenido F12 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c12_p24_col : Contenido F12 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p34_fila : Contenido F12 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c12_p34_col : Contenido F12 (dif .p34 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F12, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

def T12 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 0
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 0

theorem tabla12 : ∀ k e, Contenido F12 (dif k e) (T12 k e) := by
  intro k e
  cases k <;> cases e
  · exact c12_p12_fila
  · exact c12_p12_col
  · exact c12_p13_fila
  · exact c12_p13_col
  · exact c12_p14_fila
  · exact c12_p14_col
  · exact c12_p23_fila
  · exact c12_p23_col
  · exact c12_p24_fila
  · exact c12_p24_col
  · exact c12_p34_fila
  · exact c12_p34_col

theorem paq12 : Paquete F12 :=
  paquete_de_tabla tabla12 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F13: familia común C; sitio 1 con R y A; sitio 2 con A y R; cruces R×A y A×R -/

theorem c13_p12_fila : Contenido F13 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p12_col : Contenido F13 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c13_p13_fila : Contenido F13 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c13_p13_col : Contenido F13 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p14_fila : Contenido F13 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p14_col : Contenido F13 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p23_fila : Contenido F13 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p23_col : Contenido F13 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p24_fila : Contenido F13 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c13_p24_col : Contenido F13 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p34_fila : Contenido F13 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c13_p34_col : Contenido F13 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F13, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T13 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 0
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 2

theorem tabla13 : ∀ k e, Contenido F13 (dif k e) (T13 k e) := by
  intro k e
  cases k <;> cases e
  · exact c13_p12_fila
  · exact c13_p12_col
  · exact c13_p13_fila
  · exact c13_p13_col
  · exact c13_p14_fila
  · exact c13_p14_col
  · exact c13_p23_fila
  · exact c13_p23_col
  · exact c13_p24_fila
  · exact c13_p24_col
  · exact c13_p34_fila
  · exact c13_p34_col

theorem paq13 : Paquete F13 :=
  paquete_de_tabla tabla13 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F14: familia común C; sitio 1 con R y A; sitio 2 con A y D; cruces R×A y A×D -/

theorem c14_p12_fila : Contenido F14 (dif .p12 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p12_col : Contenido F14 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c14_p13_fila : Contenido F14 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c14_p13_col : Contenido F14 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p14_fila : Contenido F14 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p14_col : Contenido F14 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) 2 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p23_fila : Contenido F14 (dif .p23 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) 2 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p23_col : Contenido F14 (dif .p23 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p24_fila : Contenido F14 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) 2 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p24_col : Contenido F14 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) 2 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p34_fila : Contenido F14 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-2) 0 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c14_p34_col : Contenido F14 (dif .p34 .col) 3 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 (-1) 2 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F14, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T14 : Par → Eje → Int
  | .p12, .fila => 2
  | .p12, .col => 0
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 2
  | .p23, .col => 2
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 3

theorem tabla14 : ∀ k e, Contenido F14 (dif k e) (T14 k e) := by
  intro k e
  cases k <;> cases e
  · exact c14_p12_fila
  · exact c14_p12_col
  · exact c14_p13_fila
  · exact c14_p13_col
  · exact c14_p14_fila
  · exact c14_p14_col
  · exact c14_p23_fila
  · exact c14_p23_col
  · exact c14_p24_fila
  · exact c14_p24_col
  · exact c14_p34_fila
  · exact c14_p34_col

theorem paq14 : Paquete F14 :=
  paquete_de_tabla tabla14 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F15: familia común C; sitio 1 con D y A; sitio 2 con R y D; cruces D×R y A×D -/

theorem c15_p12_fila : Contenido F15 (dif .p12 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p12_col : Contenido F15 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c15_p13_fila : Contenido F15 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p13_col : Contenido F15 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p14_fila : Contenido F15 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p14_col : Contenido F15 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p23_fila : Contenido F15 (dif .p23 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c15_p23_col : Contenido F15 (dif .p23 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p24_fila : Contenido F15 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p24_col : Contenido F15 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p34_fila : Contenido F15 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c15_p34_col : Contenido F15 (dif .p34 .col) 3 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 0 2 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F15, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T15 : Par → Eje → Int
  | .p12, .fila => 2
  | .p12, .col => 0
  | .p13, .fila => 2
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 0
  | .p23, .col => 2
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 3

theorem tabla15 : ∀ k e, Contenido F15 (dif k e) (T15 k e) := by
  intro k e
  cases k <;> cases e
  · exact c15_p12_fila
  · exact c15_p12_col
  · exact c15_p13_fila
  · exact c15_p13_col
  · exact c15_p14_fila
  · exact c15_p14_col
  · exact c15_p23_fila
  · exact c15_p23_col
  · exact c15_p24_fila
  · exact c15_p24_col
  · exact c15_p34_fila
  · exact c15_p34_col

theorem paq15 : Paquete F15 :=
  paquete_de_tabla tabla15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F16: familia común C; sitio 1 con D y A; sitio 2 con A y R; cruces D×A y A×R -/

theorem c16_p12_fila : Contenido F16 (dif .p12 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) (-1) 2, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p12_col : Contenido F16 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c16_p13_fila : Contenido F16 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) (-1) 2, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p13_col : Contenido F16 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) (-1) 2, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p14_fila : Contenido F16 (dif .p14 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) (-1) 2, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p14_col : Contenido F16 (dif .p14 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p23_fila : Contenido F16 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p23_col : Contenido F16 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) (-1) 2, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p24_fila : Contenido F16 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c16_p24_col : Contenido F16 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p34_fila : Contenido F16 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) (-1) 2, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c16_p34_col : Contenido F16 (dif .p34 .col) 3 := by
  refine ⟨by decide, ?_, Conf.mk (-2) 0 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F16, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T16 : Par → Eje → Int
  | .p12, .fila => 2
  | .p12, .col => 0
  | .p13, .fila => 1
  | .p13, .col => 1
  | .p14, .fila => 2
  | .p14, .col => 2
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 3

theorem tabla16 : ∀ k e, Contenido F16 (dif k e) (T16 k e) := by
  intro k e
  cases k <;> cases e
  · exact c16_p12_fila
  · exact c16_p12_col
  · exact c16_p13_fila
  · exact c16_p13_col
  · exact c16_p14_fila
  · exact c16_p14_col
  · exact c16_p23_fila
  · exact c16_p23_col
  · exact c16_p24_fila
  · exact c16_p24_col
  · exact c16_p34_fila
  · exact c16_p34_col

theorem paq16 : Paquete F16 :=
  paquete_de_tabla tabla16 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F17: familia común C; sitio 1 con D y A; sitio 2 con A y D; cruces D×A y A×D -/

theorem c17_p12_fila : Contenido F17 (dif .p12 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p12_col : Contenido F17 (dif .p12 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c17_p13_fila : Contenido F17 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p13_col : Contenido F17 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p14_fila : Contenido F17 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p14_col : Contenido F17 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 0 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p23_fila : Contenido F17 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 0 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p23_col : Contenido F17 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 (-1) 0 0 (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p24_fila : Contenido F17 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 0 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p24_col : Contenido F17 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 0 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c17_p34_fila : Contenido F17 (dif .p34 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c17_p34_col : Contenido F17 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 1 0 0 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F17, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T17 : Par → Eje → Int
  | .p12, .fila => 2
  | .p12, .col => 0
  | .p13, .fila => 1
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 0
  | .p34, .col => 2

theorem tabla17 : ∀ k e, Contenido F17 (dif k e) (T17 k e) := by
  intro k e
  cases k <;> cases e
  · exact c17_p12_fila
  · exact c17_p12_col
  · exact c17_p13_fila
  · exact c17_p13_col
  · exact c17_p14_fila
  · exact c17_p14_col
  · exact c17_p23_fila
  · exact c17_p23_col
  · exact c17_p24_fila
  · exact c17_p24_col
  · exact c17_p34_fila
  · exact c17_p34_col

theorem paq17 : Paquete F17 :=
  paquete_de_tabla tabla17 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F18: familia común D; sitio 1 con R y C; sitio 2 con C y R; cruces R×C y C×R -/

theorem c18_p12_fila : Contenido F18 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p12_col : Contenido F18 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p13_fila : Contenido F18 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c18_p13_col : Contenido F18 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p14_fila : Contenido F18 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p14_col : Contenido F18 (dif .p14 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c18_p23_fila : Contenido F18 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p23_col : Contenido F18 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c18_p24_fila : Contenido F18 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c18_p24_col : Contenido F18 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p34_fila : Contenido F18 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c18_p34_col : Contenido F18 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F18, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T18 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 0
  | .p23, .fila => 1
  | .p23, .col => 0
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 1

theorem tabla18 : ∀ k e, Contenido F18 (dif k e) (T18 k e) := by
  intro k e
  cases k <;> cases e
  · exact c18_p12_fila
  · exact c18_p12_col
  · exact c18_p13_fila
  · exact c18_p13_col
  · exact c18_p14_fila
  · exact c18_p14_col
  · exact c18_p23_fila
  · exact c18_p23_col
  · exact c18_p24_fila
  · exact c18_p24_col
  · exact c18_p34_fila
  · exact c18_p34_col

theorem paq18 : Paquete F18 :=
  paquete_de_tabla tabla18 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F19: familia común D; sitio 1 con R y C; sitio 2 con C y A; cruces R×C y C×A -/

theorem c19_p12_fila : Contenido F19 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p12_col : Contenido F19 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p13_fila : Contenido F19 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c19_p13_col : Contenido F19 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p14_fila : Contenido F19 (dif .p14 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p14_col : Contenido F19 (dif .p14 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c19_p23_fila : Contenido F19 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p23_col : Contenido F19 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c19_p24_fila : Contenido F19 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p24_col : Contenido F19 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p34_fila : Contenido F19 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c19_p34_col : Contenido F19 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F19, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T19 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 2
  | .p14, .col => 0
  | .p23, .fila => 1
  | .p23, .col => 0
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 2
  | .p34, .col => 1

theorem tabla19 : ∀ k e, Contenido F19 (dif k e) (T19 k e) := by
  intro k e
  cases k <;> cases e
  · exact c19_p12_fila
  · exact c19_p12_col
  · exact c19_p13_fila
  · exact c19_p13_col
  · exact c19_p14_fila
  · exact c19_p14_col
  · exact c19_p23_fila
  · exact c19_p23_col
  · exact c19_p24_fila
  · exact c19_p24_col
  · exact c19_p34_fila
  · exact c19_p34_col

theorem paq19 : Paquete F19 :=
  paquete_de_tabla tabla19 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F20: familia común D; sitio 1 con R y A; sitio 2 con C y R; cruces R×C y A×R -/

theorem c20_p12_fila : Contenido F20 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p12_col : Contenido F20 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p13_fila : Contenido F20 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c20_p13_col : Contenido F20 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p14_fila : Contenido F20 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p14_col : Contenido F20 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p23_fila : Contenido F20 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p23_col : Contenido F20 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c20_p24_fila : Contenido F20 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c20_p24_col : Contenido F20 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p34_fila : Contenido F20 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c20_p34_col : Contenido F20 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F20, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T20 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 0
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 2

theorem tabla20 : ∀ k e, Contenido F20 (dif k e) (T20 k e) := by
  intro k e
  cases k <;> cases e
  · exact c20_p12_fila
  · exact c20_p12_col
  · exact c20_p13_fila
  · exact c20_p13_col
  · exact c20_p14_fila
  · exact c20_p14_col
  · exact c20_p23_fila
  · exact c20_p23_col
  · exact c20_p24_fila
  · exact c20_p24_col
  · exact c20_p34_fila
  · exact c20_p34_col

theorem paq20 : Paquete F20 :=
  paquete_de_tabla tabla20 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F21: familia común D; sitio 1 con R y C; sitio 2 con A y R; cruces R×A y C×R -/

theorem c21_p12_fila : Contenido F21 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p12_col : Contenido F21 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p13_fila : Contenido F21 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c21_p13_col : Contenido F21 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p14_fila : Contenido F21 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p14_col : Contenido F21 (dif .p14 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c21_p23_fila : Contenido F21 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p23_col : Contenido F21 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p24_fila : Contenido F21 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c21_p24_col : Contenido F21 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p34_fila : Contenido F21 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c21_p34_col : Contenido F21 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F21, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T21 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 0
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 2

theorem tabla21 : ∀ k e, Contenido F21 (dif k e) (T21 k e) := by
  intro k e
  cases k <;> cases e
  · exact c21_p12_fila
  · exact c21_p12_col
  · exact c21_p13_fila
  · exact c21_p13_col
  · exact c21_p14_fila
  · exact c21_p14_col
  · exact c21_p23_fila
  · exact c21_p23_col
  · exact c21_p24_fila
  · exact c21_p24_col
  · exact c21_p34_fila
  · exact c21_p34_col

theorem paq21 : Paquete F21 :=
  paquete_de_tabla tabla21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F22: familia común D; sitio 1 con R y A; sitio 2 con A y R; cruces R×A y A×R -/

theorem c22_p12_fila : Contenido F22 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p12_col : Contenido F22 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p13_fila : Contenido F22 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c22_p13_col : Contenido F22 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p14_fila : Contenido F22 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p14_col : Contenido F22 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p23_fila : Contenido F22 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p23_col : Contenido F22 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p24_fila : Contenido F22 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c22_p24_col : Contenido F22 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p34_fila : Contenido F22 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) 0 (-2) (-1) 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c22_p34_col : Contenido F22 (dif .p34 .col) 3 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 (-1) 1 0 (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F22, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T22 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 3

theorem tabla22 : ∀ k e, Contenido F22 (dif k e) (T22 k e) := by
  intro k e
  cases k <;> cases e
  · exact c22_p12_fila
  · exact c22_p12_col
  · exact c22_p13_fila
  · exact c22_p13_col
  · exact c22_p14_fila
  · exact c22_p14_col
  · exact c22_p23_fila
  · exact c22_p23_col
  · exact c22_p24_fila
  · exact c22_p24_col
  · exact c22_p34_fila
  · exact c22_p34_col

theorem paq22 : Paquete F22 :=
  paquete_de_tabla tabla22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F23: familia común D; sitio 1 con R y A; sitio 2 con A y C; cruces R×A y A×C -/

theorem c23_p12_fila : Contenido F23 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p12_col : Contenido F23 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p13_fila : Contenido F23 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c23_p13_col : Contenido F23 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p14_fila : Contenido F23 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 0 1 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p14_col : Contenido F23 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p23_fila : Contenido F23 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 0 1 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p23_col : Contenido F23 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 (-1) 0 0 (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p24_fila : Contenido F23 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 0 1 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p24_col : Contenido F23 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c23_p34_fila : Contenido F23 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 0 1 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c23_p34_col : Contenido F23 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 0 1 (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F23, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T23 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 1
  | .p34, .col => 1

theorem tabla23 : ∀ k e, Contenido F23 (dif k e) (T23 k e) := by
  intro k e
  cases k <;> cases e
  · exact c23_p12_fila
  · exact c23_p12_col
  · exact c23_p13_fila
  · exact c23_p13_col
  · exact c23_p14_fila
  · exact c23_p14_col
  · exact c23_p23_fila
  · exact c23_p23_col
  · exact c23_p24_fila
  · exact c23_p24_col
  · exact c23_p34_fila
  · exact c23_p34_col

theorem paq23 : Paquete F23 :=
  paquete_de_tabla tabla23 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F24: familia común D; sitio 1 con C y A; sitio 2 con R y C; cruces C×R y A×C -/

theorem c24_p12_fila : Contenido F24 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p12_col : Contenido F24 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p13_fila : Contenido F24 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p13_col : Contenido F24 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c24_p14_fila : Contenido F24 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p14_col : Contenido F24 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p23_fila : Contenido F24 (dif .p23 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c24_p23_col : Contenido F24 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p24_fila : Contenido F24 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p24_col : Contenido F24 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c24_p34_fila : Contenido F24 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) 1 0 1 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c24_p34_col : Contenido F24 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-1) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F24, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T24 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 1
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 0
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 2
  | .p34, .col => 1

theorem tabla24 : ∀ k e, Contenido F24 (dif k e) (T24 k e) := by
  intro k e
  cases k <;> cases e
  · exact c24_p12_fila
  · exact c24_p12_col
  · exact c24_p13_fila
  · exact c24_p13_col
  · exact c24_p14_fila
  · exact c24_p14_col
  · exact c24_p23_fila
  · exact c24_p23_col
  · exact c24_p24_fila
  · exact c24_p24_col
  · exact c24_p34_fila
  · exact c24_p34_col

theorem paq24 : Paquete F24 :=
  paquete_de_tabla tabla24 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F25: familia común D; sitio 1 con C y A; sitio 2 con A y R; cruces C×A y A×R -/

theorem c25_p12_fila : Contenido F25 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) (-1) 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p12_col : Contenido F25 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) (-1) 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p13_fila : Contenido F25 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) (-1) 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p13_col : Contenido F25 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c25_p14_fila : Contenido F25 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) (-1) 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p14_col : Contenido F25 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 1 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p23_fila : Contenido F25 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 (-1) (-1) 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p23_col : Contenido F25 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 1 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p24_fila : Contenido F25 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c25_p24_col : Contenido F25 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 1 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p34_fila : Contenido F25 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 1 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c25_p34_col : Contenido F25 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 1 1 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F25, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T25 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 2
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 1

theorem tabla25 : ∀ k e, Contenido F25 (dif k e) (T25 k e) := by
  intro k e
  cases k <;> cases e
  · exact c25_p12_fila
  · exact c25_p12_col
  · exact c25_p13_fila
  · exact c25_p13_col
  · exact c25_p14_fila
  · exact c25_p14_col
  · exact c25_p23_fila
  · exact c25_p23_col
  · exact c25_p24_fila
  · exact c25_p24_col
  · exact c25_p34_fila
  · exact c25_p34_col

theorem paq25 : Paquete F25 :=
  paquete_de_tabla tabla25 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F26: familia común D; sitio 1 con C y A; sitio 2 con A y C; cruces C×A y A×C -/

theorem c26_p12_fila : Contenido F26 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p12_col : Contenido F26 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p13_fila : Contenido F26 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p13_col : Contenido F26 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c26_p14_fila : Contenido F26 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p14_col : Contenido F26 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p23_fila : Contenido F26 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p23_col : Contenido F26 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p24_fila : Contenido F26 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p24_col : Contenido F26 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c26_p34_fila : Contenido F26 (dif .p34 .fila) 3 := by
  refine ⟨by decide, ?_, Conf.mk (-1) (-1) 0 0 1 (-1) (-2) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c26_p34_col : Contenido F26 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) (-1) (-2) 0 1 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F26, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T26 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 2
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 3
  | .p34, .col => 1

theorem tabla26 : ∀ k e, Contenido F26 (dif k e) (T26 k e) := by
  intro k e
  cases k <;> cases e
  · exact c26_p12_fila
  · exact c26_p12_col
  · exact c26_p13_fila
  · exact c26_p13_col
  · exact c26_p14_fila
  · exact c26_p14_col
  · exact c26_p23_fila
  · exact c26_p23_col
  · exact c26_p24_fila
  · exact c26_p24_col
  · exact c26_p34_fila
  · exact c26_p34_col

theorem paq26 : Paquete F26 :=
  paquete_de_tabla tabla26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F27: familia común A; sitio 1 con R y C; sitio 2 con C y R; cruces R×C y C×R -/

theorem c27_p12_fila : Contenido F27 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p12_col : Contenido F27 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p13_fila : Contenido F27 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c27_p13_col : Contenido F27 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p14_fila : Contenido F27 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p14_col : Contenido F27 (dif .p14 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c27_p23_fila : Contenido F27 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p23_col : Contenido F27 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c27_p24_fila : Contenido F27 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c27_p24_col : Contenido F27 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p34_fila : Contenido F27 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c27_p34_col : Contenido F27 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F27, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T27 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 0
  | .p23, .fila => 1
  | .p23, .col => 0
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 1

theorem tabla27 : ∀ k e, Contenido F27 (dif k e) (T27 k e) := by
  intro k e
  cases k <;> cases e
  · exact c27_p12_fila
  · exact c27_p12_col
  · exact c27_p13_fila
  · exact c27_p13_col
  · exact c27_p14_fila
  · exact c27_p14_col
  · exact c27_p23_fila
  · exact c27_p23_col
  · exact c27_p24_fila
  · exact c27_p24_col
  · exact c27_p34_fila
  · exact c27_p34_col

theorem paq27 : Paquete F27 :=
  paquete_de_tabla tabla27 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F28: familia común A; sitio 1 con R y C; sitio 2 con C y D; cruces R×C y C×D -/

theorem c28_p12_fila : Contenido F28 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 (-1) 0 0 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p12_col : Contenido F28 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p13_fila : Contenido F28 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c28_p13_col : Contenido F28 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p14_fila : Contenido F28 (dif .p14 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 (-1) 0 0 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p14_col : Contenido F28 (dif .p14 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c28_p23_fila : Contenido F28 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p23_col : Contenido F28 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c28_p24_fila : Contenido F28 (dif .p24 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 (-1) 0 0 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p24_col : Contenido F28 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 (-1) 0 0 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p34_fila : Contenido F28 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 (-1) 0 0 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c28_p34_col : Contenido F28 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 (-1) 0 0 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F28, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T28 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 2
  | .p14, .col => 0
  | .p23, .fila => 1
  | .p23, .col => 0
  | .p24, .fila => 1
  | .p24, .col => 1
  | .p34, .fila => 2
  | .p34, .col => 1

theorem tabla28 : ∀ k e, Contenido F28 (dif k e) (T28 k e) := by
  intro k e
  cases k <;> cases e
  · exact c28_p12_fila
  · exact c28_p12_col
  · exact c28_p13_fila
  · exact c28_p13_col
  · exact c28_p14_fila
  · exact c28_p14_col
  · exact c28_p23_fila
  · exact c28_p23_col
  · exact c28_p24_fila
  · exact c28_p24_col
  · exact c28_p34_fila
  · exact c28_p34_col

theorem paq28 : Paquete F28 :=
  paquete_de_tabla tabla28 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F29: familia común A; sitio 1 con R y D; sitio 2 con C y R; cruces R×C y D×R -/

theorem c29_p12_fila : Contenido F29 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 1 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p12_col : Contenido F29 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p13_fila : Contenido F29 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c29_p13_col : Contenido F29 (dif .p13 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p14_fila : Contenido F29 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 1 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p14_col : Contenido F29 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 1 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p23_fila : Contenido F29 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p23_col : Contenido F29 (dif .p23 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c29_p24_fila : Contenido F29 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c29_p24_col : Contenido F29 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 1 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p34_fila : Contenido F29 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 1 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c29_p34_col : Contenido F29 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 (-1) 1 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F29, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T29 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 1
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 0
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 2

theorem tabla29 : ∀ k e, Contenido F29 (dif k e) (T29 k e) := by
  intro k e
  cases k <;> cases e
  · exact c29_p12_fila
  · exact c29_p12_col
  · exact c29_p13_fila
  · exact c29_p13_col
  · exact c29_p14_fila
  · exact c29_p14_col
  · exact c29_p23_fila
  · exact c29_p23_col
  · exact c29_p24_fila
  · exact c29_p24_col
  · exact c29_p34_fila
  · exact c29_p34_col

theorem paq29 : Paquete F29 :=
  paquete_de_tabla tabla29 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F30: familia común A; sitio 1 con R y C; sitio 2 con D y R; cruces R×D y C×R -/

theorem c30_p12_fila : Contenido F30 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p12_col : Contenido F30 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 1 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p13_fila : Contenido F30 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c30_p13_col : Contenido F30 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 1 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p14_fila : Contenido F30 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p14_col : Contenido F30 (dif .p14 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c30_p23_fila : Contenido F30 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 1 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p23_col : Contenido F30 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 1 0 0 (-1) (-1) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p24_fila : Contenido F30 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c30_p24_col : Contenido F30 (dif .p24 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p34_fila : Contenido F30 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c30_p34_col : Contenido F30 (dif .p34 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F30, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T30 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 0
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 1
  | .p34, .fila => 1
  | .p34, .col => 2

theorem tabla30 : ∀ k e, Contenido F30 (dif k e) (T30 k e) := by
  intro k e
  cases k <;> cases e
  · exact c30_p12_fila
  · exact c30_p12_col
  · exact c30_p13_fila
  · exact c30_p13_col
  · exact c30_p14_fila
  · exact c30_p14_col
  · exact c30_p23_fila
  · exact c30_p23_col
  · exact c30_p24_fila
  · exact c30_p24_col
  · exact c30_p34_fila
  · exact c30_p34_col

theorem paq30 : Paquete F30 :=
  paquete_de_tabla tabla30 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F31: familia común A; sitio 1 con R y D; sitio 2 con D y R; cruces R×D y D×R -/

theorem c31_p12_fila : Contenido F31 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p12_col : Contenido F31 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p13_fila : Contenido F31 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c31_p13_col : Contenido F31 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p14_fila : Contenido F31 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p14_col : Contenido F31 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p23_fila : Contenido F31 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p23_col : Contenido F31 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) (-1) (-2) 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p24_fila : Contenido F31 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c31_p24_col : Contenido F31 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p34_fila : Contenido F31 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c31_p34_col : Contenido F31 (dif .p34 .col) 3 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 (-1) (-2), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F31, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T31 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 3

theorem tabla31 : ∀ k e, Contenido F31 (dif k e) (T31 k e) := by
  intro k e
  cases k <;> cases e
  · exact c31_p12_fila
  · exact c31_p12_col
  · exact c31_p13_fila
  · exact c31_p13_col
  · exact c31_p14_fila
  · exact c31_p14_col
  · exact c31_p23_fila
  · exact c31_p23_col
  · exact c31_p24_fila
  · exact c31_p24_col
  · exact c31_p34_fila
  · exact c31_p34_col

theorem paq31 : Paquete F31 :=
  paquete_de_tabla tabla31 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F32: familia común A; sitio 1 con R y D; sitio 2 con D y C; cruces R×D y D×C -/

theorem c32_p12_fila : Contenido F32 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p12_col : Contenido F32 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p13_fila : Contenido F32 (dif .p13 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c32_p13_col : Contenido F32 (dif .p13 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p14_fila : Contenido F32 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p14_col : Contenido F32 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p23_fila : Contenido F32 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p23_col : Contenido F32 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p24_fila : Contenido F32 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p24_col : Contenido F32 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c32_p34_fila : Contenido F32 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 1 1 0 0 (-1) (-1) 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c32_p34_col : Contenido F32 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 0 1 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F32, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T32 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 0
  | .p13, .col => 2
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 1
  | .p34, .col => 1

theorem tabla32 : ∀ k e, Contenido F32 (dif k e) (T32 k e) := by
  intro k e
  cases k <;> cases e
  · exact c32_p12_fila
  · exact c32_p12_col
  · exact c32_p13_fila
  · exact c32_p13_col
  · exact c32_p14_fila
  · exact c32_p14_col
  · exact c32_p23_fila
  · exact c32_p23_col
  · exact c32_p24_fila
  · exact c32_p24_col
  · exact c32_p34_fila
  · exact c32_p34_col

theorem paq32 : Paquete F32 :=
  paquete_de_tabla tabla32 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F33: familia común A; sitio 1 con C y D; sitio 2 con R y C; cruces C×R y D×C -/

theorem c33_p12_fila : Contenido F33 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p12_col : Contenido F33 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 1 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p13_fila : Contenido F33 (dif .p13 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p13_col : Contenido F33 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c33_p14_fila : Contenido F33 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 1 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p14_col : Contenido F33 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 1 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p23_fila : Contenido F33 (dif .p23 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c33_p23_col : Contenido F33 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-1) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p24_fila : Contenido F33 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 1 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p24_col : Contenido F33 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c33_p34_fila : Contenido F33 (dif .p34 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 1 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c33_p34_col : Contenido F33 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 1 (-1) 1 0 (-1) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F33, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T33 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 1
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 0
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 2
  | .p34, .col => 1

theorem tabla33 : ∀ k e, Contenido F33 (dif k e) (T33 k e) := by
  intro k e
  cases k <;> cases e
  · exact c33_p12_fila
  · exact c33_p12_col
  · exact c33_p13_fila
  · exact c33_p13_col
  · exact c33_p14_fila
  · exact c33_p14_col
  · exact c33_p23_fila
  · exact c33_p23_col
  · exact c33_p24_fila
  · exact c33_p24_col
  · exact c33_p34_fila
  · exact c33_p34_col

theorem paq33 : Paquete F33 :=
  paquete_de_tabla tabla33 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F34: familia común A; sitio 1 con C y D; sitio 2 con D y R; cruces C×D y D×R -/

theorem c34_p12_fila : Contenido F34 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p12_col : Contenido F34 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p13_fila : Contenido F34 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p13_col : Contenido F34 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c34_p14_fila : Contenido F34 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p14_col : Contenido F34 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p23_fila : Contenido F34 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p23_col : Contenido F34 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p24_fila : Contenido F34 (dif .p24 .fila) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c34_p24_col : Contenido F34 (dif .p24 .col) 2 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p34_fila : Contenido F34 (dif .p34 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 0 1, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c34_p34_col : Contenido F34 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 1 0 0 1 (-1) 0 0 (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F34, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T34 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 2
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 0
  | .p24, .col => 2
  | .p34, .fila => 1
  | .p34, .col => 1

theorem tabla34 : ∀ k e, Contenido F34 (dif k e) (T34 k e) := by
  intro k e
  cases k <;> cases e
  · exact c34_p12_fila
  · exact c34_p12_col
  · exact c34_p13_fila
  · exact c34_p13_col
  · exact c34_p14_fila
  · exact c34_p14_col
  · exact c34_p23_fila
  · exact c34_p23_col
  · exact c34_p24_fila
  · exact c34_p24_col
  · exact c34_p34_fila
  · exact c34_p34_col

theorem paq34 : Paquete F34 :=
  paquete_de_tabla tabla34 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### F35: familia común A; sitio 1 con C y D; sitio 2 con D y C; cruces C×D y D×C -/

theorem c35_p12_fila : Contenido F35 (dif .p12 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p12_col : Contenido F35 (dif .p12 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 (-2) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p13_fila : Contenido F35 (dif .p13 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p13_col : Contenido F35 (dif .p13 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c35_p14_fila : Contenido F35 (dif .p14 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 (-2) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p14_col : Contenido F35 (dif .p14 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 (-2) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p23_fila : Contenido F35 (dif .p23 .fila) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p23_col : Contenido F35 (dif .p23 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk 0 (-1) (-1) 0 (-2) (-1) 1 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p24_fila : Contenido F35 (dif .p24 .fila) 2 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 (-2) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p24_col : Contenido F35 (dif .p24 .col) 0 := by
  refine ⟨by decide, ?_, Conf.mk 0 0 0 0 0 0 0 0, by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  exact Int.zero_dvd.mpr (by omega)

theorem c35_p34_fila : Contenido F35 (dif .p34 .fila) 3 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 (-2) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

theorem c35_p34_col : Contenido F35 (dif .p34 .col) 1 := by
  refine ⟨by decide, ?_, Conf.mk (-1) 0 0 (-1) 1 0 (-2) (-1), by decide, by decide⟩
  intro v hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  simp only [F35, Fam.val, dif] at h1 h2 h3 h4 h5 ⊢
  omega

def T35 : Par → Eje → Int
  | .p12, .fila => 1
  | .p12, .col => 1
  | .p13, .fila => 2
  | .p13, .col => 0
  | .p14, .fila => 1
  | .p14, .col => 1
  | .p23, .fila => 1
  | .p23, .col => 1
  | .p24, .fila => 2
  | .p24, .col => 0
  | .p34, .fila => 3
  | .p34, .col => 1

theorem tabla35 : ∀ k e, Contenido F35 (dif k e) (T35 k e) := by
  intro k e
  cases k <;> cases e
  · exact c35_p12_fila
  · exact c35_p12_col
  · exact c35_p13_fila
  · exact c35_p13_col
  · exact c35_p14_fila
  · exact c35_p14_col
  · exact c35_p23_fila
  · exact c35_p23_col
  · exact c35_p24_fila
  · exact c35_p24_col
  · exact c35_p34_fila
  · exact c35_p34_col

theorem paq35 : Paquete F35 :=
  paquete_de_tabla tabla35 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ## Ensamblaje -/

theorem lista : figuras = [F00, F01, F02, F03, F04, F05, F06, F07, F08, F09, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F28, F29, F30, F31, F32, F33, F34, F35] := by decide

theorem paquetes : ∀ F ∈ figuras, Paquete F := by
  rw [lista]
  exact
    todo_cons paq00 (todo_cons paq01 (todo_cons paq02 (todo_cons paq03 (todo_cons paq04
    (todo_cons paq05 (todo_cons paq06 (todo_cons paq07 (todo_cons paq08 (todo_cons paq09
    (todo_cons paq10 (todo_cons paq11 (todo_cons paq12 (todo_cons paq13 (todo_cons paq14
    (todo_cons paq15 (todo_cons paq16 (todo_cons paq17 (todo_cons paq18 (todo_cons paq19
    (todo_cons paq20 (todo_cons paq21 (todo_cons paq22 (todo_cons paq23 (todo_cons paq24
    (todo_cons paq25 (todo_cons paq26 (todo_cons paq27 (todo_cons paq28 (todo_cons paq29
    (todo_cons paq30 (todo_cons paq31 (todo_cons paq32 (todo_cons paq33 (todo_cons paq34
    (todo_cons paq35 todo_nil)))))))))))))))))))))))))))))))))))

theorem uno_en : ∀ F ∈ uno, F ∈ figuras := by rw [lista]; decide
theorem dos_en : ∀ F ∈ dos, F ∈ figuras := by rw [lista]; decide
theorem doce_en : ∀ F ∈ doce, F ∈ figuras := by rw [lista]; decide

theorem reparto (m : Int) (N : Nat) (l : List Fig) (hnd : l.Nodup) (hlen : l.length = N)
    (hsub : ∀ F ∈ l, F ∈ figuras) (hiff : ∀ F ∈ figuras, MaxCont F m ↔ F ∈ l) :
    Reparto m N := by
  unfold Reparto
  refine ⟨l, hnd, hlen, fun F => ⟨fun h => ⟨hsub F h, (hiff F (hsub F h)).mpr h⟩, ?_⟩⟩
  rintro ⟨hv, hm⟩
  exact (hiff F hv).mp hm

/-! ## Los siete enunciados -/

theorem e1 : E1 := by
  unfold E1
  rw [lista]
  rfl

theorem e2 : E2 := by
  unfold E2
  exact fun F hF => (paquetes F hF).existe

theorem e3 : E3 := by
  unfold E3
  exact fun _ _ _ _ hg hh => unico hg hh

theorem e4 : E4 := by
  unfold E4
  exact fun F hF => (paquetes F hF).cota

theorem e5 : E5 := by
  unfold E5
  refine ⟨doce, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro F
  constructor
  · intro h
    have hv := doce_en F h
    exact ⟨hv, (paquetes F hv).tres.mpr h⟩
  · rintro ⟨hv, ht⟩
    exact (paquetes F hv).tres.mp ht

theorem e6 : E6 := by
  unfold E6
  exact fun F hF => (paquetes F hF).solo34

theorem e7 : E7 := by
  unfold E7
  exact ⟨reparto 1 6 uno (by decide) (by decide) uno_en (fun F hF => (paquetes F hF).max1),
    reparto 2 18 dos (by decide) (by decide) dos_en (fun F hF => (paquetes F hF).max2),
    reparto 3 12 doce (by decide) (by decide) doce_en (fun F hF => (paquetes F hF).max3)⟩

/-- El enunciado completo del piloto. -/
theorem piloto : Piloto := ⟨e1, e2, e3, e4, e5, e6, e7⟩

end ReinasFiguras
