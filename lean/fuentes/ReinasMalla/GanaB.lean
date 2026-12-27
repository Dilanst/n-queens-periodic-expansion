import ReinasMalla.GanaA

/-! # La densidad del operador contra una función, hoja por hoja. Demostrado.

Segunda parte de `LeyGana`: la integral sobre la hoja j es el factor de la hoja i por una de las cuatro
integrales de `GanaA`, con el factor de la hoja j multiplicado por la función. El cambio de variable absorbe
pendientes y paridades. -/
namespace ReinasMalla
open Set ReinasTaylor ReinasGanancia ReinasOperador MeasureTheory
noncomputable section
open scoped Classical

/-- Cambio afín en la parte activa de una hoja. -/
theorem ga_cambio {A B u v α β : ℝ} {D : Set ℝ} (h : ℝ → ℝ) (hβ : β ≠ 0) (huv : u ≤ v)
    (h1 : β*u+α ∈ Icc A B) (h2 : β*v+α ∈ Icc A B) (hD : ∀ y, β*y+α ∈ D ↔ y ∈ Icc u v) :
    ∫ z in A..B, (if z ∈ D then h z else 0) = |β| * ∫ y in u..v, h (β*y+α) := by
  have clave : ∀ c d : ℝ, c ∈ Icc A B → d ∈ Icc A B → c ≤ d → D = Icc c d →
      ∫ z in A..B, (if z ∈ D then h z else 0) = ∫ z in c..d, h z := by
    intro c d hc hd hcd e
    have e' : (fun z => if z ∈ D then h z else 0) = (Icc c d).indicator h := by
      funext z; rw [e]; rfl
    rw [e',intervalIntegral.integral_of_le (hc.1.trans hc.2),intervalIntegral.integral_of_le hcd,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc hc.1 hd.2)]
  have hs := intervalIntegral.smul_integral_comp_mul_add (a := u) (b := v) h β α
  rw [smul_eq_mul] at hs
  have hy : ∀ z, ∃ y, z = β*y+α := fun z => ⟨(z-α)/β,by field_simp⟩
  rcases lt_or_gt_of_ne hβ with hn | hp
  · rw [abs_of_neg hn,neg_mul,hs,← intervalIntegral.integral_symm]
    refine clave _ _ h2 h1 (by nlinarith) (ext fun z => ?_)
    obtain ⟨y,rfl⟩ := hy z
    rw [hD]
    constructor
    · exact fun k => ⟨by nlinarith [k.2],by nlinarith [k.1]⟩
    · exact fun k => ⟨by nlinarith [k.2],by nlinarith [k.1]⟩
  · rw [abs_of_pos hp,hs]
    refine clave _ _ h1 h2 (by nlinarith) (ext fun z => ?_)
    obtain ⟨y,rfl⟩ := hy z
    rw [hD]
    constructor
    · exact fun k => ⟨by nlinarith [k.1],by nlinarith [k.2]⟩
    · exact fun k => ⟨by nlinarith [k.1],by nlinarith [k.2]⟩

/-- El perfil con el factor de la hoja j multiplicado por φ. -/
def ga_cambia (P : Perfil) (j : Fin 6) (φ : ℝ → ℝ) : Perfil :=
  if j.val = 0 then { P with fila := fun z => P.fila z * φ z } else
  if j.val = 1 then { P with columna := fun z => P.columna z * φ z } else
  if j.val < 4 then { P with resta := fun z => P.resta z * φ z } else
    { P with suma := fun z => P.suma z * φ z }

/-- El factor de la hoja i. -/
def ga_factor (P : Perfil) (i : Fin 6) : ℝ → ℝ :=
  if i.val = 0 then P.fila else if i.val = 1 then P.columna else if i.val < 4 then P.resta else P.suma

/-- La integral de la hoja i. -/
def ga_int (i : Fin 6) (P : Perfil) : ℝ → ℝ :=
  if i.val = 0 then ga_intFila P else if i.val = 1 then ga_intColumna P else
    if i.val < 4 then ga_intResta P else ga_intSuma P

/-- La parte activa del núcleo contra φ, en la hoja j. -/
def ga_parte (P : Perfil) (φ : ℝ → ℝ) (i j : Fin 6) (s : ℝ) : ℝ :=
  ∫ z in origenHoja j..finHoja j, (if z ∈ activo (i,s) j then densidad P (recta (i,s) j) z * φ z else 0)

theorem ga_caso {P : Perfil} {φ : ℝ → ℝ} {i j : Fin 6} {s c u v α β : ℝ} {F : ℝ → ℝ} (hβ : β ≠ 0) (huv : u ≤ v)
    (h1 : β*u+α ∈ Icc (origenHoja j) (finHoja j)) (h2 : β*v+α ∈ Icc (origenHoja j) (finHoja j))
    (hD : ∀ y, β*y+α ∈ activo (i,s) j ↔ y ∈ Icc u v)
    (hF : ∀ y, densidad P (recta (i,s) j) (β*y+α) * φ (β*y+α) = c * F y) :
    ga_parte P φ i j s = |β| * (c * ∫ y in u..v, F y) := by
  rw [ga_parte,ga_cambio _ hβ huv h1 h2 hD]
  simp only [hF,intervalIntegral.integral_const_mul]

/-- Las dos coordenadas de la casilla, dadas las dos rectas. -/
theorem ga_xy {i j : Fin 6} {s z x y : ℝ} (h : enlace i j) (h1 : ax i*x+ay i*y = s) (h2 : ax j*x+ay j*y = z) :
    puntoX (recta (i,s) j) z = x ∧ puntoY (recta (i,s) j) z = y := by
  obtain ⟨e1,e2⟩ := rectas (i,s) (j,z) h
  have hd : ax i*ay j - ay i*ax j ≠ 0 := h.1
  dsimp only at e1 e2
  constructor <;> apply mul_left_cancel₀ hd
  · linear_combination ay j*e1 - ay i*e2 - ay j*h1 + ay i*h2
  · linear_combination ax i*e2 - ax j*e1 - ax i*h2 + ax j*h1

/-- Versión con las dos coordenadas escritas en la variable de integración. -/
theorem ga_casoXY {P : Perfil} {φ : ℝ → ℝ} {i j : Fin 6} {s c u v α β : ℝ} {F X Y : ℝ → ℝ} (he : enlace i j)
    (hβ : β ≠ 0) (huv : u ≤ v)
    (h1 : β*u+α ∈ Icc (origenHoja j) (finHoja j)) (h2 : β*v+α ∈ Icc (origenHoja j) (finHoja j))
    (e1 : ∀ y, ax i*X y+ay i*Y y = s) (e2 : ∀ y, ax j*X y+ay j*Y y = β*y+α)
    (hD : ∀ y, (X y ∈ Icc (0:ℝ) 1 ∧ Y y ∈ Icc (0:ℝ) 1) ↔ y ∈ Icc u v)
    (hF : ∀ y, P.fila (X y) * P.columna (Y y) * (P.resta (X y-Y y) * P.suma (X y+Y y)) * φ (β*y+α) = c * F y) :
    ga_parte P φ i j s = |β| * (c * ∫ y in u..v, F y) := by
  refine ga_caso hβ huv h1 h2 (fun y => ?_) fun y => ?_
  · obtain ⟨hx,hy⟩ := ga_xy he (e1 y) (e2 y)
    rw [← hD,activo,mem_setOf_eq,dentro,hx,hy]
    exact and_iff_right he
  · obtain ⟨hx,hy⟩ := ga_xy he (e1 y) (e2 y)
    unfold puntoX at hx
    unfold puntoY at hy
    simp only [densidad]
    rw [hx,hy,hF]

/-- Extremos y factores de la hoja j en la variable de integración. -/
theorem ga_enHoja (j : Fin 6) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ax j*x+ay j*y ∈ Icc (origenHoja j) (finHoja j) := by
  have v2 : ((2:Fin 6):ℕ) = 2 := rfl
  have v3 : ((3:Fin 6):ℕ) = 3 := rfl
  fin_cases j <;> norm_num [ax,ay,origenHoja,finHoja,anchoHoja,Fin.ext_iff,v2,v3] <;> constructor <;>
    linarith [hx.1,hx.2,hy.1,hy.2]

/-- La densidad por φ es la densidad del perfil cambiado. -/
theorem ga_densidad (P : Perfil) (φ : ℝ → ℝ) (j : Fin 6) (x y : ℝ) :
    P.fila x * P.columna y * (P.resta (x-y) * P.suma (x+y)) * φ (ax j*x+ay j*y) =
      (ga_cambia P j φ).fila x * (ga_cambia P j φ).columna y *
        ((ga_cambia P j φ).resta (x-y) * (ga_cambia P j φ).suma (x+y)) := by
  fin_cases j <;> norm_num [ax,ay,ga_cambia,← sub_eq_add_neg] <;> ring

/-- Si las hojas i y j se cruzan, el cambio no toca el factor de la hoja i. -/
theorem ga_igualFactor (P : Perfil) (φ : ℝ → ℝ) {i j : Fin 6} (he : enlace i j) :
    ga_factor (ga_cambia P j φ) i = ga_factor P i := by
  have hd := he.1
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [detL,ax,ay] at hd)

variable {P : Perfil} {φ : ℝ → ℝ} {i j : Fin 6} {s : ℝ}

/-- Esquema común: las dos coordenadas afines en la variable de integración, y la hoja j recorrida con la
pendiente del determinante, salvo el signo. -/
theorem ga_esquema (he : enlace i j) {u v α β : ℝ} (hβ : |β| = |detL i j|) {F X Y : ℝ → ℝ} (huv : u ≤ v)
    (e1 : ∀ y, ax i*X y+ay i*Y y = s) (e2 : ∀ y, ax j*X y+ay j*Y y = β*y+α)
    (hD : ∀ y, (X y ∈ Icc (0:ℝ) 1 ∧ Y y ∈ Icc (0:ℝ) 1) ↔ y ∈ Icc u v)
    (hF : ∀ y, (ga_cambia P j φ).fila (X y) * (ga_cambia P j φ).columna (Y y) *
        ((ga_cambia P j φ).resta (X y-Y y) * (ga_cambia P j φ).suma (X y+Y y)) =
      ga_factor (ga_cambia P j φ) i s * F y) :
    ga_parte P φ i j s = |detL i j| * (ga_factor P i s * ∫ y in u..v, F y) := by
  have hu := (hD u).mpr ⟨le_rfl,huv⟩
  have hv := (hD v).mpr ⟨huv,le_rfl⟩
  have h0 : β ≠ 0 := abs_ne_zero.mp (hβ ▸ abs_ne_zero.mpr he.1)
  rw [← hβ]
  refine ga_casoXY (X := X) (Y := Y) he h0 huv ?_ ?_ e1 e2 hD fun y => ?_
  · rw [← e2]; exact ga_enHoja j hu.1 hu.2
  · rw [← e2]; exact ga_enHoja j hv.1 hv.2
  · rw [← e2,ga_densidad,hF,ga_igualFactor P φ he]

theorem ga_deFila (hs : s ∈ Icc (0:ℝ) 1) (he : enlace 0 j) :
    ga_parte P φ 0 j s = |detL 0 j| * (ga_factor P 0 s * ga_int 0 (ga_cambia P j φ) s) :=
  ga_esquema (X := fun _ => s) (Y := fun y => y) (α := ax j*s) (β := ay j) he
    (by norm_num [detL,ax,ay]) zero_le_one (fun y => by norm_num [ax,ay]) (fun y => by ring)
    (fun y => and_iff_right hs)
    fun y => by simp only [ga_factor,Fin.val_zero,if_true]; ring

theorem ga_deColumna (hs : s ∈ Icc (0:ℝ) 1) (he : enlace 1 j) :
    ga_parte P φ 1 j s = |detL 1 j| * (ga_factor P 1 s * ga_int 1 (ga_cambia P j φ) s) := by
  have hp := ga_esquema (P := P) (φ := φ) (X := fun x => x) (Y := fun _ => s) (α := ay j*s)
    (β := ax j) (s := s) he (by norm_num [detL,ax,ay]) zero_le_one
    (fun y => by norm_num [ax,ay]) (fun y => by ring)
    (fun y => and_iff_left hs)
    (F := fun x => (ga_cambia P j φ).fila x * (ga_cambia P j φ).resta (x-s) * (ga_cambia P j φ).suma (x+s))
    fun y => by simp only [ga_factor,Fin.val_one,if_true,one_ne_zero,if_false]; ring
  exact hp

theorem ga_deResta (hi : i = 2 ∨ i = 3) (hs : s ∈ Icc (-1:ℝ) 1) (he : enlace i j) :
    ga_parte P φ i j s = |detL i j| * (ga_factor P i s * ga_int i (ga_cambia P j φ) s) := by
  have hv : i.val = 2 ∨ i.val = 3 := hi.imp (congrArg Fin.val) (congrArg Fin.val)
  have ea : ax i = 1 := if_neg (by omega)
  have eb : ay i = -1 := by rw [ay,if_neg (by omega),if_pos hv]
  have ef : ∀ Q : Perfil, ga_factor Q i = Q.resta := fun Q => by rcases hi with rfl | rfl <;> rfl
  have eI : ∀ Q : Perfil, ga_int i Q = ga_intResta Q := fun Q => by rcases hi with rfl | rfl <;> rfl
  rw [eI]
  refine ga_esquema (X := fun y => s+y) (Y := fun y => y) (α := ax j*s) he rfl ?_ (fun y => ?_)
    (fun y => ?_) (fun y => ?_) fun y => ?_
  · apply max_le <;> apply le_min <;> linarith [hs.1,hs.2]
  · rw [ea,eb]; ring
  · rw [detL,ea,eb]; ring
  · simp only [mem_Icc,max_le_iff,le_min_iff]
    constructor
    · exact fun h => ⟨⟨h.2.1,by linarith [h.1.1]⟩,h.2.2,by linarith [h.1.2]⟩
    · exact fun h => ⟨⟨by linarith [h.1.2],by linarith [h.2.2]⟩,h.1.1,h.2.1⟩
  · rw [ef,show s+y-y = s by ring,show s+y+y = s+2*y by ring]; ring

theorem ga_deSuma (hi : i = 4 ∨ i = 5) (hs : s ∈ Icc (0:ℝ) 2) (he : enlace i j) :
    ga_parte P φ i j s = |detL i j| * (ga_factor P i s * ga_int i (ga_cambia P j φ) s) := by
  have hv : i.val = 4 ∨ i.val = 5 := hi.imp (congrArg Fin.val) (congrArg Fin.val)
  have ea : ax i = 1 := if_neg (by omega)
  have eb : ay i = 1 := by rw [ay,if_neg (by omega),if_neg (by omega)]
  have ef : ∀ Q : Perfil, ga_factor Q i = Q.suma := fun Q => by rcases hi with rfl | rfl <;> rfl
  have eI : ∀ Q : Perfil, ga_int i Q = ga_intSuma Q := fun Q => by rcases hi with rfl | rfl <;> rfl
  rw [eI]
  refine ga_esquema (X := fun y => s-y) (Y := fun y => y) (α := ax j*s) he rfl ?_ (fun y => ?_)
    (fun y => ?_) (fun y => ?_) fun y => ?_
  · apply max_le <;> apply le_min <;> linarith [hs.1,hs.2]
  · rw [ea,eb]; ring
  · rw [detL,ea,eb]; ring
  · simp only [mem_Icc,max_le_iff,le_min_iff]
    constructor
    · exact fun h => ⟨⟨h.2.1,by linarith [h.1.2]⟩,h.2.2,by linarith [h.1.1]⟩
    · exact fun h => ⟨⟨by linarith [h.2.2],by linarith [h.1.2]⟩,h.1.1,h.2.1⟩
  · rw [ef,show s-y-y = s-2*y by ring,show s-y+y = s by ring]; ring

/-- La tabla de las hojas. El factor de cada una es el valor absoluto del determinante, y cero si no hay
cruce. -/
theorem ga_hoja (P : Perfil) (φ : ℝ → ℝ) (i j : Fin 6) : ∀ s ∈ Icc (iniZ i:ℝ) (finZ i),
    ga_parte P φ i j s =
      (if enlace i j then |detL i j| else 0) * (ga_factor P i s * ga_int i (ga_cambia P j φ) s) := by
  intro s hs
  by_cases he : enlace i j
  swap
  · have : ∀ z, z ∉ activo (i,s) j := fun z hz => he hz.1
    simp [ga_parte,this,he]
  rw [if_pos he]
  have hc : i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3) ∨ i = 4 ∨ i = 5 := by omega
  rcases hc with rfl | rfl | hi | hi
  · exact ga_deFila (by simpa [iniZ,finZ] using hs) he
  · exact ga_deColumna (by simpa [iniZ,finZ] using hs) he
  · exact ga_deResta hi (by rcases hi with rfl | rfl <;> simpa [iniZ,finZ] using hs) he
  · exact ga_deSuma hi (by rcases hi with rfl | rfl <;> simpa [iniZ,finZ] using hs) he

end
end ReinasMalla
#print axioms ReinasMalla.ga_hoja
