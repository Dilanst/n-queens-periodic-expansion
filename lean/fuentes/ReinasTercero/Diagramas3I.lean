import ReinasTercero.Diagramas3H

/-! # Los diagramas como armazones, 9: de las caras a las vistas

Cada cara a la vista del armazón de un diagrama es una de las vistas de su forma. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. La casilla de un cruce, con fórmulas a la vista -/

theorem di_celVale {X Y : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza X Y = some (m,s)) (l l' : ℤ) :
    di_cel X Y l l' = ((m:ℤ)+1,s.c false false * l + s.c false true * l',
      s.c true false * l + s.c true true * l') := by
  cases X <;> cases Y <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> simp [di_cel,lee1] <;> ring

theorem di_celSim (X Y : Fam) (l l' : ℤ) : di_cel X Y l l' = di_cel Y X l' l := by
  cases X <;> cases Y <;> simp [di_cel] <;> ring

/-- Dos líneas de una misma casilla se cortan en ella. -/
theorem di_celMisma {X Y : Fam} (h : X ≠ Y) (r c l l' : ℤ) : di_cel X Y (idx X r c) (idx Y r c) =
    ((di_cel X Y l l').1,(di_cel X Y l l').1 * r,(di_cel X Y l l').1 * c) := by
  cases X <;> cases Y <;> simp [di_cel,idx] at h ⊢ <;> constructor <;> ring

theorem di_celQ (X Y : Fam) (l l' : ℤ) : (di_cel X Y l l').1 = (di_cel X Y 0 0).1 := by
  cases X <;> cases Y <;> rfl

theorem di_fuera {V : Type} {v u : V} (h : u ≠ v) (k : ℤ) : (Pi.single v k : V → ℤ) u = 0 :=
  Pi.single_eq_of_ne h _

theorem di_dentroDe {V : Type} (v : V) (k : ℤ) : (Pi.single v k : V → ℤ) v = k := Pi.single_eq_same _ _

variable {D : Diagrama} {φ : Forma} {ρ : Fin D.q → ℕ}

/-! ## 2. Desplazamientos en cuatro coordenadas -/

/-- El desplazamiento de todas las etiquetas dado por cuatro coordenadas. -/
def di_ext (φ : Forma) (ρ : Fin D.q → ℕ) (w : Fin 4 → ℤ) : di_V (di_carta φ ρ) → ℤ :=
  Sum.elim (fun j => w (di_hueco φ j)) fun _ => w 2

/-- La coordenada de cada etiqueta. -/
def di_ind (φ : Forma) (ρ : Fin D.q → ℕ) : di_V (di_carta φ ρ) → Fin 4 := Sum.elim (di_hueco φ) fun _ => 2

/-- Una cara corresponde a una vista: su forma es un múltiplo, y queda quieta cuando la vista toma su valor. -/
def di_EsVista (φ : Forma) (ρ : Fin D.q → ℕ) (C : Cara (di_V (di_carta φ ρ))) (a : di_Vista) : Prop :=
  (∃ κ : ℤ, ∀ v, C.c v = κ * a.1 (di_e (di_ind φ ρ v))) ∧ ∀ w, a.1 w = a.2 → C.sube (di_ext φ ρ w) = 0

theorem di_usaJunta {C C' : Cara (di_V (di_carta φ ρ))} {a b : di_Vista} {ok : (Fin 4 → ℤ) → Prop}
    {cand : List (Fin 4 → ℤ)} (h : di_junta ok cand a b) (ha : di_EsVista φ ρ C a) (hb : di_EsVista φ ρ C' b)
    (hl : Libres C C') : ∃ w, ok w ∧ C.sube (di_ext φ ρ w) = 0 ∧ C'.sube (di_ext φ ρ w) = 0 := by
  obtain ⟨⟨κ,ha1⟩,ha2⟩ := ha
  obtain ⟨⟨κ',hb1⟩,hb2⟩ := hb
  rcases h with ⟨w,-,h1,h2,h3⟩ | h
  · exact ⟨w,h3,ha2 w h1,hb2 w h2⟩
  · obtain ⟨v,v',hl⟩ := hl
    refine absurd ?_ hl
    rw [ha1,ha1,hb1,hb1]
    linear_combination (κ*κ') * h (di_ind φ ρ v) (di_ind φ ρ v')

/-- Las cuatro caras de una casilla dada por dos formas, salvo un factor c. -/
theorem di_vistaCasilla {m : ℕ} {τ : Bool → di_V (di_carta φ ρ) → ℤ} {f g : (Fin 4 → ℤ) → ℤ} {c q : ℤ}
    (hq : (m:ℤ)+1 = c*q) (h1 : ∀ w, lleva τ (di_ext φ ρ w) false = c * f w)
    (h2 : ∀ w, lleva τ (di_ext φ ρ w) true = c * g w) (h3 : ∀ v, τ false v = c * f (di_e (di_ind φ ρ v)))
    (h4 : ∀ v, τ true v = c * g (di_e (di_ind φ ρ v))) {F : Cara Bool} (hF : F ∈ (redCasilla []).caras) :
    ∃ a ∈ di_deCasilla q f g, di_EsVista φ ρ (co_trae m τ F) a := by
  have e1 (v) : (co_trae m τ F).c v = F.c true * (c * g (di_e (di_ind φ ρ v))) +
      F.c false * (c * f (di_e (di_ind φ ρ v))) := by
    simp only [co_trae,Fintype.sum_bool,h3,h4]
  have e2 (w) : (co_trae m τ F).sube (di_ext φ ρ w) = F.c true * (c * g w) + F.c false * (c * f w) +
      2 * (c*q*F.a) := by
    unfold Cara.sube co_trae
    rw [traeSuma,Fintype.sum_bool,h1,h2,hq]
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine ⟨(f,0),by simp [di_deCasilla],⟨c,fun v => by rw [e1]; simp⟩,fun w hw => ?_⟩
    rw [e2]; simp at hw ⊢; simp [hw]
  · refine ⟨(f,2*q),by simp [di_deCasilla],⟨-c,fun v => by rw [e1]; simp⟩,fun w hw => ?_⟩
    rw [e2]; simp at hw ⊢; rw [hw]; ring
  · refine ⟨(g,0),by simp [di_deCasilla],⟨c,fun v => by rw [e1]; simp⟩,fun w hw => ?_⟩
    rw [e2]; simp at hw ⊢; simp [hw]
  · refine ⟨(g,2*q),by simp [di_deCasilla],⟨-c,fun v => by rw [e1]; simp⟩,fun w hw => ?_⟩
    rw [e2]; simp at hw ⊢; rw [hw]; ring

/-! ## 3. Las líneas de los puertos, como ejes -/

/-- La raya r es la línea de su familia en la raíz k, o la etiqueta libre si k = 1 y hay una sola raíz. -/
def di_EsEje (φ : Forma) (ρ : Fin D.q → ℕ) (r : Raya (di_V (di_carta φ ρ))) (k : ℕ) : Prop :=
  (∀ w, co_val r.c (di_ext φ ρ w) = di_eje φ k r.fam w) ∧ ∀ v, r.c v = di_eje φ k r.fam (di_e (di_ind φ ρ v))

section Forma
variable (h : di_DeForma D φ ρ)
include h

theorem di_baseExt (i : Fin D.q) (w : Fin 4 → ℤ) :
    (di_carta φ ρ).cas i (di_base (di_carta φ ρ) (di_ext φ ρ w)) = φ.casilla (ρ i) w := di_cartaCas h i w

theorem di_ejeRaiz (i : Fin D.q) (F : Fam) (w : Fin 4 → ℤ) :
    di_eje φ (ρ i) F w = idx F (φ.casilla (ρ i) w).1 (φ.casilla (ρ i) w).2 := by
  refine if_neg fun e => ?_
  have := h.menor i
  rw [e.1,e.2] at this
  exact absurd this (by decide)

/-- Las etiquetas libres no mueven las casillas de los sitios. -/
theorem di_casLibre (i : Fin D.q) (l : di_L D) : φ.casilla (ρ i) (di_e 2) = (0,0) := by
  by_cases hu : φ = .una
  · subst hu
    have := h.menor i
    have e : ρ i = 0 := by simp only [Forma.raices] at this; omega
    rw [e]
    simp [Forma.casilla,di_e]
  · exact ((h.libres hu).false l).elim

theorem di_ejeSitio (i : Fin D.q) (F : Fam) : di_EsEje φ ρ ⟨F,di_lin (di_carta φ ρ) i F⟩ (ρ i) := by
  constructor
  · intro w
    change co_val (di_lin (di_carta φ ρ) i F) _ = di_eje φ (ρ i) F w
    rw [di_linVale,di_baseExt h,di_ejeRaiz h]
  · intro v
    change di_lin (di_carta φ ρ) i F v = di_eje φ (ρ i) F _
    rw [di_ejeRaiz h]
    rcases v with j | l
    · rfl
    · change 0 = idx F (φ.casilla (ρ i) (di_e 2)).1 (φ.casilla (ρ i) (di_e 2)).2
      rw [di_casLibre h i l]
      cases F <;> rfl

theorem di_unaDe (l : di_L D) : φ = .una := by
  by_contra hu
  exact (h.libres hu).false l

theorem di_ejeSola (l : di_L D) : di_EsEje φ ρ ⟨di_famL l,di_sola (di_carta φ ρ) l⟩ 1 := by
  have hu := di_unaDe h l
  have e (w) : di_eje φ 1 (di_famL l) w = w 2 := if_pos ⟨hu,rfl⟩
  constructor
  · intro w
    exact (di_solaVale _ l _).trans (e w).symm
  · intro v
    change di_sola (di_carta φ ρ) l v = di_eje φ 1 (di_famL l) _
    rw [e]
    rcases v with j | l'
    · have hj : (j:ℕ) < 2 := by have := j.isLt; subst hu; exact this
      have : (2 : Fin 4) ≠ di_hueco φ j := fun e => by
        have := congrArg Fin.val e
        change 2 = (j:ℕ) at this
        omega
      change (Pi.single (Sum.inr l) 1 : di_V (di_carta φ ρ) → ℤ) (.inl j) = di_e (di_hueco φ j) 2
      simp [di_e,this]
    · have := (h.una hu).elim l' l
      subst this
      change (Pi.single (Sum.inr l') 1 : di_V (di_carta φ ρ) → ℤ) (.inr l') = di_e 2 2
      simp [di_e]

/-- La línea de cada puerto es un eje. -/
theorem di_puertoEje (hv : D.Valido) {p : Puerto} (hp : p ∈ D.Puertos) :
    (∃ i, di_EsEje φ ρ (di_raya (di_carta φ ρ) p) (ρ i)) ∨
      ∃ l : di_L D, (di_raya (di_carta φ ρ) p).fam = di_famL l ∧ di_EsEje φ ρ (di_raya (di_carta φ ρ) p) 1 := by
  rcases di_clase hv (K := di_carta φ ρ) hp with ⟨i,F,e⟩ | ⟨l,e⟩
  · exact Or.inl ⟨i,by rw [e]; exact di_ejeSitio h i F⟩
  · exact Or.inr ⟨l,by rw [e],by rw [e]; exact di_ejeSola h l⟩

/-- Con las casillas y la etiqueta libre movidas un número par, las líneas oblicuas se mueven un número par. -/
theorem di_okPar (hv : D.Valido) {w : Fin 4 → ℤ} (hw : di_ok φ w) {p : Puerto} (hp : p ∈ D.Puertos) :
    (di_raya (di_carta φ ρ) p).par (di_ext φ ρ w) := by
  intro ho
  rcases di_puertoEje h hv hp with ⟨i,e⟩ | ⟨l,-,e⟩
  · rw [e.1,di_ejeRaiz h]
    have := hw.1 (ρ i) (h.menor i)
    rcases ho with o | o <;> rw [o] <;> simp only [idx] <;> omega
  · rw [e.1]
    have hu := di_unaDe h l
    have := hw.2 hu
    change (2:ℤ) ∣ if φ = .una ∧ 1 = 1 then w 2 else _
    rw [if_pos ⟨hu,rfl⟩]
    omega

/-! ## 4. Las caras de los sitios, del rango y de los cruces -/

theorem di_vistaSitio (i : Fin D.q) {F : Cara Bool} (hF : F ∈ (redCasilla []).caras) :
    ∃ a ∈ di_deRaiz φ (ρ i), di_EsVista φ ρ (F.trae (di_sitio (di_carta φ ρ) i)) a := by
  have e : F.trae (di_sitio (di_carta φ ρ) i) = co_trae 0 (di_sitio (di_carta φ ρ) i) F := by
    simp [Cara.trae,co_trae]
  rw [e]
  refine di_vistaCasilla (c := 1) (by simp) (fun w => ?_) (fun w => ?_) (fun v => ?_) (fun v => ?_) hF
  · rw [di_sitioVale,di_baseExt h]; simp
  · rw [di_sitioVale,di_baseExt h]; simp
  · rcases v with j | l
    · simp [di_sitio,di_carta,di_ind]
    · change 0 = 1 * (φ.casilla (ρ i) (di_e 2)).1
      rw [di_casLibre h i l]; rfl
  · rcases v with j | l
    · simp [di_sitio,di_carta,di_ind]
    · change 0 = 1 * (φ.casilla (ρ i) (di_e 2)).2
      rw [di_casLibre h i l]; rfl

theorem di_vistaRango (l : di_L D) {C : Cara (di_V (di_carta φ ρ))} (hC : C ∈ rangoCaras (di_famL l) (.inr l)) :
    ∃ a ∈ di_deRango (di_famL l), di_EsVista φ ρ C a := by
  have hu := di_unaDe h l
  have e (k : ℤ) (c : di_V (di_carta φ ρ) → ℤ) (h1 : c (.inr l) = k) (h2 : ∀ u ≠ Sum.inr l, c u = 0)
      (v : di_V (di_carta φ ρ)) : c v = k * di_e (di_ind φ ρ v) 2 := by
    rcases v with j | l'
    · have hj : (j:ℕ) < 2 := by have := j.isLt; subst hu; exact this
      have : (2 : Fin 4) ≠ di_hueco φ j := fun e => by
        have := congrArg Fin.val e
        change 2 = (j:ℕ) at this
        omega
      rw [h2 _ (by simp)]
      change 0 = k * di_e (di_hueco φ j) 2
      simp [di_e,this]
    · have := (h.una hu).elim l' l
      subst this
      rw [h1]
      change k = k * di_e 2 2
      simp [di_e]
  have u (w) : di_ext φ ρ w (.inr l) = w 2 := rfl
  have fin {C : Cara (di_V (di_carta φ ρ))} (k δ : ℤ) (h1 : C.c (.inr l) = k) (h2 : ∀ u ≠ Sum.inr l, C.c u = 0)
      (hδ : k*δ + 2*C.a = 0) : di_EsVista φ ρ C (fun w => w 2,δ) :=
    ⟨⟨k,e k _ h1 h2⟩,fun w hw => by
      unfold Cara.sube
      rw [sum_eq_single (Sum.inr l) (fun u _ hu => by rw [h2 u hu,zero_mul]) (by simp),h1,u]
      dsimp only at hw
      rw [hw]; exact hδ⟩
  generalize di_famL l = G at hC ⊢
  cases G <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;> rcases hC with rfl | rfl
  · exact ⟨(fun w => w 2,0),by simp [di_deRango],
      fin 1 _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,2),by simp [di_deRango],
      fin (-1) _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,0),by simp [di_deRango],
      fin 1 _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,2),by simp [di_deRango],
      fin (-1) _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,-2),by simp [di_deRango],
      fin 1 _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,2),by simp [di_deRango],
      fin (-1) _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,0),by simp [di_deRango],
      fin 1 _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩
  · exact ⟨(fun w => w 2,4),by simp [di_deRango],
      fin (-1) _ (di_dentroDe _ _) (fun _ hu => di_fuera hu _) (by norm_num)⟩

end Forma

end
end ReinasTercero
