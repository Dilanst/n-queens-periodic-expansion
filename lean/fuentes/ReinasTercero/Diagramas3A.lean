import ReinasTercero.ArmazonMeta
import ReinasTercero.Forma

/-! # Los diagramas como armazones, 1: etiquetas libres y formas

Una carta da las coordenadas de los sitios en función de unas etiquetas enteras. A ellas se añaden los nudos que
no están pegados a ningún sitio y la marca si va por el campo. La línea de cada puerto es entonces una forma
entera de las etiquetas, y dos puertos unidos por una identidad tienen la misma. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-- Coordenadas de los sitios en d etiquetas enteras, y lo que sube cada etiqueta cuando todas las casillas
suben una fila (`sube`) o una columna (`corre`). -/
structure di_Carta (D : Diagrama) where
  d : ℕ
  fil : Fin D.q → Fin d → ℤ
  col : Fin D.q → Fin d → ℤ
  sube : Fin d → ℤ
  corre : Fin d → ℤ

variable {D : Diagrama}

/-- La casilla del sitio i. -/
def di_Carta.cas (K : di_Carta D) (i : Fin D.q) (y : Fin K.d → ℤ) : ℤ × ℤ :=
  (∑ j, K.fil i j * y j,∑ j, K.col i j * y j)

/-- La carta recorre una sola vez las posiciones que cumplen las identidades. -/
structure di_Carta.Buena (K : di_Carta D) : Prop where
  une : ∀ F (i i' : Fin D.q), D.Unido F i i' → ∀ j,
    idx F (K.fil i j) (K.col i j) = idx F (K.fil i' j) (K.col i' j)
  llega : ∀ pos, Cumple D pos → ∃ y, ∀ i, pos i = K.cas i y
  unica : ∀ y y', (∀ i, K.cas i y = K.cas i y') → y = y'
  caja : ∀ (n : ℕ) y, (∀ i, (0 ≤ (K.cas i y).1 ∧ (K.cas i y).1 < n) ∧ 0 ≤ (K.cas i y).2 ∧ (K.cas i y).2 < n) →
    ∀ j, |y j| ≤ 2*n
  bloque : ∀ i, K.cas i K.sube = (1,0) ∧ K.cas i K.corre = (0,1)

/-! ## 1. Etiquetas libres -/

/-- Un nudo que no está pegado a ningún sitio, o la marca si va por el campo. -/
def di_libre (D : Diagrama) : Fin D.m ⊕ Unit → Prop
  | .inl κ => ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧ D.tipo (.sitio i F) = .identidad ∧
      D.par (.sitio i F) = .nudo κ t
  | .inr _ => D.marca.isSome ∧ D.tipo .marca = .campo

abbrev di_L (D : Diagrama) := {v : Fin D.m ⊕ Unit // di_libre D v}

def di_famL (l : di_L D) : Fam := match l.1 with
  | .inl κ => D.fam κ
  | .inr _ => D.marca.getD .R

theorem di_cuantas (D : Diagrama) : Fintype.card (di_L D) = D.f + D.xd := by
  rw [Fintype.card_subtype,card_filter,Fintype.sum_sum_type]
  congr 1
  · unfold Diagrama.f
    rw [card_filter,Finset.sum_range]
    exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  · rw [univ_unique,sum_singleton]
    unfold Diagrama.xd
    exact if_congr Iff.rfl rfl rfl

variable (K : di_Carta D)

abbrev di_V := Fin K.d ⊕ di_L D

/-- La línea de la familia F del sitio i. -/
def di_lin (i : Fin D.q) (F : Fam) : di_V K → ℤ := Sum.elim (fun j => idx F (K.fil i j) (K.col i j)) fun _ => 0

/-- Una etiqueta libre. -/
def di_sola (l : di_L D) : di_V K → ℤ := Pi.single (.inr l) 1

/-- La línea de un nudo: la suya si es libre o la del sitio al que está pegado. -/
def di_nudo (κ : Fin D.m) : di_V K → ℤ :=
  if h : di_libre D (.inl κ) then di_sola K ⟨.inl κ,h⟩ else
    di_lin K ⟨(not_not.mp h).choose,(not_not.mp h).choose_spec.choose_spec.choose_spec.1⟩ (D.fam κ)

/-- La línea de un puerto que no es la marca. -/
def di_pie : Puerto → di_V K → ℤ
  | .sitio i F => if h : i < D.q then di_lin K ⟨i,h⟩ F else 0
  | .nudo κ _ => if h : κ < D.m then di_nudo K ⟨κ,h⟩ else 0
  | .marca => 0

/-- La línea de la marca: la suya si va por el campo o la de su compañero. -/
def di_marca : di_V K → ℤ :=
  if h : di_libre D (.inr ()) then di_sola K ⟨.inr (),h⟩ else di_pie K (D.par .marca)

/-- La línea de un puerto. -/
def di_puerto (p : Puerto) : di_V K → ℤ := if p = .marca then di_marca K else di_pie K p

theorem di_pieSitio (i : Fin D.q) (F : Fam) : di_pie K (.sitio i F) = di_lin K i F := dif_pos i.isLt

theorem di_puertoSitio (i : Fin D.q) (F : Fam) : di_puerto K (.sitio i F) = di_lin K i F :=
  (if_neg (by simp)).trans (di_pieSitio K i F)

theorem di_puertoNudo (κ : Fin D.m) (t : ℕ) : di_puerto K (.nudo κ t) = di_nudo K κ :=
  (if_neg (by simp)).trans (dif_pos κ.isLt)

theorem di_puertoMarca : di_puerto K .marca = di_marca K := if_pos rfl

def di_raya (p : Puerto) : Raya (di_V K) := ⟨D.famP p,di_puerto K p⟩

/-- Los dos extremos de un enlace, con el sitio o la marca primero. -/
def di_enlace (p : Puerto) : Raya (di_V K) × Raya (di_V K) :=
  if p.esNudo = true ∧ (D.par p).esNudo = false then (di_raya K (D.par p),di_raya K p)
    else (di_raya K p,di_raya K (D.par p))

theorem di_marcaFija (hm : D.tipo .marca = .identidad) : di_marca K = di_pie K (D.par .marca) :=
  dif_neg fun h : di_libre D (.inr ()) => by have := h.2; rw [hm] at this; cases this

/-! ## 2. Valores -/

/-- Las etiquetas de los sitios en un punto. -/
def di_base (x : di_V K → ℤ) (j : Fin K.d) : ℤ := x (.inl j)

theorem di_linVale (i : Fin D.q) (F : Fam) (x : di_V K → ℤ) :
    co_val (di_lin K i F) x = idx F (K.cas i (di_base K x)).1 (K.cas i (di_base K x)).2 := by
  unfold co_val di_lin di_Carta.cas di_base
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
  cases F <;> simp only [idx,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]

theorem di_solaVale (l : di_L D) (x : di_V K → ℤ) : co_val (di_sola K l) x = x (.inr l) := by
  simp [co_val,di_sola,Pi.single_apply]

theorem di_ceroVale (x : di_V K → ℤ) : co_val (0 : di_V K → ℤ) x = 0 := by simp [co_val]

/-- Un nudo pegado a un sitio tiene la línea de un sitio unido a él. -/
theorem di_nudoPegado (hv : D.Valido) {κ : Fin D.m} (h : ¬ di_libre D (.inl κ)) :
    ∃ (i : Fin D.q) (t : ℕ), D.fam κ ∈ D.dirs i ∧ D.tipo (.sitio i (D.fam κ)) = .identidad ∧
      D.par (.sitio i (D.fam κ)) = .nudo κ t ∧ di_nudo K κ = di_lin K i (D.fam κ) := by
  obtain ⟨F,t,h1,h2,h3,h4⟩ := (not_not.mp h).choose_spec
  have hf := (v_ident hv ((sitio_mem D _ F).mpr ⟨h1,h2⟩) h3).1
  rw [h4] at hf
  simp only [famP] at hf
  subst hf
  exact ⟨⟨_,h1⟩,t,h2,h3,h4,dif_neg h⟩

/-! ## 3. Las identidades se cumplen solas -/

section Identidades
variable {K} (hv : D.Valido) (hK : K.Buena)
include hv hK

theorem di_unidos {F : Fam} {i i' : Fin D.q} (h : D.Unido F i i') : di_lin K i F = di_lin K i' F := by
  funext v
  rcases v with j | l
  · exact hK.une F i i' h j
  · rfl

theorem di_igualSitio {i : ℕ} {F : Fam} (hp : Puerto.sitio i F ∈ D.Puertos)
    (ht : D.tipo (.sitio i F) = .identidad) :
    di_puerto K (.sitio i F) = di_puerto K (D.par (.sitio i F)) := by
  have hi := (sitio_mem D i F).mp hp
  rw [di_puertoSitio K ⟨i,hi.1⟩ F]
  rcases cb_parSitio hv hp ht with ⟨i',-,e,hu⟩ | ⟨κ,t,e,hf⟩ | e
  · rw [e,di_puertoSitio K ⟨i',hu.2.1⟩ F]
    exact di_unidos hv hK (i := ⟨i,hu.1⟩) (i' := ⟨i',hu.2.1⟩) hu
  · have hm : κ < D.m := ((nudo_mem D κ t).mp (e ▸ (v_par hv hp).1)).1
    have hn : ¬ di_libre D (.inl ⟨κ,hm⟩) := fun h => h ⟨i,F,t,hi.1,hi.2,ht,e⟩
    obtain ⟨i',t',h1,h2,h3,h4⟩ := di_nudoPegado K hv hn
    rw [e,di_puertoNudo K ⟨κ,hm⟩ t,h4]
    dsimp only at h1 h2 h3 h4 ⊢
    rw [hf] at h1 h2 h3 ⊢
    exact di_unidos hv hK (i := ⟨i,hi.1⟩) (i' := i') ⟨hi.1,i'.isLt,hi.2,h1,ht,h2,Or.inr ⟨κ,t,t',e,h3⟩⟩
  · have h1 := (v_par hv hp).2
    rw [e] at h1
    rw [e,di_puertoMarca,di_marcaFija K (h1.2.2.trans ht),h1.1]
    exact (di_pieSitio K ⟨i,hi.1⟩ F).symm

/-- Dos puertos unidos por una identidad tienen la misma línea. -/
theorem di_igual {p : Puerto} (hp : p ∈ D.Puertos) (ht : D.tipo p = .identidad) :
    di_puerto K p = di_puerto K (D.par p) := by
  obtain ⟨h1,h2,h3,h4⟩ := v_par hv hp
  have pie {p : Puerto} (h : p ≠ .marca) : di_puerto K p = di_pie K p := if_neg h
  cases p with
  | sitio i F => exact di_igualSitio hv hK hp ht
  | nudo κ t =>
    rcases cb_parNudo hv hp ht with ⟨i,e,-⟩ | e
    · have := di_igualSitio hv hK (e ▸ h1) (by rw [← e,h4,ht])
      rw [← e,h2] at this
      exact this.symm
    · rw [e] at h2 h4
      rw [e,di_puertoMarca,di_marcaFija K (h4.trans ht),h2]
      exact pie (by simp)
  | marca => rw [di_puertoMarca,di_marcaFija K ht,pie h3]

end Identidades

end
end ReinasTercero
