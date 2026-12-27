import ReinasTercero.Diagramas3N

/-! # Los diagramas como armazones, 15: los diagramas con sitios

Todo diagrama de coste uno con sitios que no sea una de las doce parejas es una constante por un armazón
móvil. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama} {F : Fam} {ρ : Fin D.q → ℕ} {T : ∀ n, Fin n → Fin n → ℝ} {ma : List (Cara Bool)}

/-- El enlace da el cruce de X con Y entre las dos raíces, o ninguno si X = Y. -/
def di_Une (F : Fam) (ρ : Fin D.q → ℕ)
    (p : Raya (di_V (di_carta (.linea F) ρ)) × Raya (di_V (di_carta (.linea F) ρ))) (X Y : Fam) : Prop :=
  (X = Y ∧ p.1.fam = p.2.fam) ∨ (X ≠ Y ∧ di_Cruza (.linea F) ρ p X Y)

/-- Dos parejas de líneas entre dos raíces de una línea, que no son de las doce. -/
theorem di_movilDosUniones (h : di_DeForma D (.linea F) ρ) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1)
    {X Y X' Y' : Fam} (hb : Bueno F X Y X' Y') (hno : ¬ di_enDoce F X Y X' Y')
    (hp : ∀ p : {p // p ∈ di_campos D}, di_Une F ρ (di_enlace (di_carta (.linea F) ρ) p.1) X Y ∨
      di_Une F ρ (di_enlace (di_carta (.linea F) ρ) p.1) X' Y') :
    (di_armazon (di_carta (.linea F) ρ) T ma).Movil := by
  have cub {p : Raya (di_V (di_carta (.linea F) ρ)) × Raya (di_V (di_carta (.linea F) ρ))} {X Y : Fam}
      (hu : di_Une F ρ p X Y) : di_Cubre (.linea F) ρ [(X,Y)] p := by
    rcases hu with ⟨-,e⟩ | ⟨-,e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inr ⟨X,Y,List.mem_singleton.mpr rfl,e⟩)
  have igual {p : Raya (di_V (di_carta (.linea F) ρ)) × Raya (di_V (di_carta (.linea F) ρ))} {X Y X₀ Y₀ : Fam}
      (hu : di_Une F ρ p X Y) (e : X = Y) : di_Cubre (.linea F) ρ [(X₀,Y₀)] p :=
    hu.elim (fun a => Or.inl a.2) fun a => absurd e a.1
  by_cases e : X = Y
  · exact (di_firmeLinea h hv X' Y' fun p _ => (hp p).elim (fun a => igual a e) cub).movil
  by_cases e' : X' = Y'
  · exact (di_firmeLinea h hv X Y fun p _ => (hp p).elim cub fun a => igual a e').movil
  intro S
  by_cases hS : S = univ
  · rw [hS]
    exact di_mueveDos h hv hb e e' hno fun p => (hp p).imp (fun a => (a.resolve_left fun k => e k.1).2)
      fun a => (a.resolve_left fun k => e' k.1).2
  · exact di_casiMovil h hv hc h1 S hS

/-- La raya de un puerto de sitio. -/
theorem di_rayaSitio (K : di_Carta D) (i : Fin D.q) (G : Fam) : di_raya K (.sitio i G) = ⟨G,di_lin K i G⟩ := by
  unfold di_raya
  rw [di_puertoSitio]
  rfl

theorem di_enlaceSitios (K : di_Carta D) {i j : Fin D.q} {G H : Fam} (e : D.par (.sitio i G) = .sitio j H) :
    di_enlace K (.sitio i G) = (⟨G,di_lin K i G⟩,⟨H,di_lin K j H⟩) := by
  unfold di_enlace
  rw [if_neg (by simp [Puerto.esNudo]),e,di_rayaSitio,di_rayaSitio]

/-- Los enlaces de `cruzado` salen del primer sitio. -/
theorem di_camposCruzado {X Y X' Y' : Fam} {p : Puerto} (hp : p ∈ di_campos (cruzado F X Y X' Y'))
    (hb : Bueno F X Y X' Y') : (p = .sitio 0 X ∧ (cruzado F X Y X' Y').par p = .sitio 1 Y) ∨
      (p = .sitio 0 X' ∧ (cruzado F X Y X' Y').par p = .sitio 1 Y') := by
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := hb
  obtain ⟨h1,ht⟩ := mem_filter.mp hp
  obtain ⟨hp,ho⟩ := mem_filter.mp h1
  rcases (enPuertos p).mp hp with ⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩
  · rcases hG with rfl | rfl | rfl
    · rw [cTipo0,if_neg (by simp [n1,n2])] at ht; cases ht
    · exact Or.inl ⟨rfl,by rw [cPar0,if_neg n1.symm,if_pos rfl]⟩
    · exact Or.inr ⟨rfl,by rw [cPar0,if_neg n2.symm,if_neg n3.symm,if_pos rfl]⟩
  · exfalso
    have key (G H : Fam) : ¬ (Puerto.orden (.sitio 1 G) < Puerto.orden (.sitio 0 H)) := by
      cases G <;> cases H <;> decide
    rcases hG with rfl | rfl | rfl
    · rw [cPar1,if_pos rfl] at ho; exact key _ _ ho
    · rw [cPar1,if_neg n4.symm,if_pos rfl] at ho; exact key _ _ ho
    · rw [cPar1,if_neg n5.symm,if_neg n6.symm,if_pos rfl] at ho; exact key _ _ ho

/-- Con dos raíces en una línea, el armazón es móvil si el diagrama no es una de las doce parejas. -/
theorem di_movilDeLinea (h : di_DeForma D (.linea F) ρ) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1)
    (h2 : D.k = 2 → D.q = 2 ∧ D.m = 0 ∧ ∀ i < 2, (D.dirs i).card = 3) (hm : D.marca = none)
    (hno : ∀ i, D ≠ doce i) : (di_armazon (di_carta (.linea F) ρ) T ma).Movil := by
  by_cases hk : D.k = 2
  · obtain ⟨hq,hm0,h3⟩ := h2 hk
    have d := di_dobleDe h hk hq hm0 hm h3
    rcases di_dosCasos hv d with hA | ⟨X,Y,X',Y',hb,rfl⟩
    · -- cada enlace en su sitio
      refine (di_firmeLinea h hv .R .R fun p _ => ?_).movil
      obtain ⟨hp,ht⟩ := di_enCampos p.2
      obtain ⟨i,hi,G,hG,e⟩ := (di_puertosDoble hv d).mp hp
      have hGF : G ≠ F := by rintro rfl; rw [e,(di_comunDoble hv d hi).2.1] at ht; cases ht
      obtain ⟨H,eH⟩ := hA i hi G hG hGF
      have hi' : i < D.q := by rw [hq]; exact hi
      rw [e,di_enlaceSitios _ (i := ⟨i,hi'⟩) (j := ⟨i,hi'⟩) eH]
      exact Or.inr (Or.inl ⟨ρ ⟨i,hi'⟩,h.menor _,by simp,di_ejeSitio h _ _,di_ejeSitio h _ _⟩)
    · -- `cruzado`
      have hno' := di_noDoce hb hno
      let s0 : Fin (cruzado F X Y X' Y').q := (0 : Fin 2)
      let s1 : Fin (cruzado F X Y X' Y').q := (1 : Fin 2)
      have hs (i : Fin (cruzado F X Y X' Y').q) : i = s0 ∨ i = s1 := by
        have : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
        exact this i
      have a0 := h.menor s0
      have a1 := h.menor s1
      obtain ⟨r0,b0⟩ := h.todas 0 (by simp [Forma.raices])
      obtain ⟨r1,b1⟩ := h.todas 1 (by simp [Forma.raices])
      simp only [Forma.raices] at a0 a1
      have r01 : (ρ s0 = 0 ∧ ρ s1 = 1) ∨ (ρ s0 = 1 ∧ ρ s1 = 0) := by
        rcases hs r0 with rfl | rfl <;> rcases hs r1 with rfl | rfl <;> omega
      have en (p : {p // p ∈ di_campos (cruzado F X Y X' Y')}) :
          di_enlace (di_carta (.linea F) ρ) p.1 = (⟨X,di_lin _ s0 X⟩,⟨Y,di_lin _ s1 Y⟩) ∨
            di_enlace (di_carta (.linea F) ρ) p.1 = (⟨X',di_lin _ s0 X'⟩,⟨Y',di_lin _ s1 Y'⟩) := by
        rcases di_camposCruzado p.2 hb with ⟨e,e'⟩ | ⟨e,e'⟩
        · left; rw [e] at e' ⊢; exact di_enlaceSitios _ (i := s0) (j := s1) e'
        · right; rw [e] at e' ⊢; exact di_enlaceSitios _ (i := s0) (j := s1) e'
      have x0 (G : Fam) := di_ejeSitio h s0 G
      have x1 (G : Fam) := di_ejeSitio h s1 G
      rcases r01 with ⟨c0,c1⟩ | ⟨c0,c1⟩ <;> rw [c0] at x0 <;> rw [c1] at x1
      · have une (G H : Fam) : di_Une F ρ (⟨G,di_lin _ s0 G⟩,⟨H,di_lin _ s1 H⟩) G H := by
          by_cases e : G = H
          · exact Or.inl ⟨e,e⟩
          · exact Or.inr ⟨e,e,(fun hu => by cases hu),Or.inl ⟨rfl,rfl,x0 G,x1 H⟩⟩
        refine di_movilDosUniones h hv hc h1 hb hno' fun p => ?_
        rcases en p with e | e <;> rw [e]
        · exact Or.inl (une X Y)
        · exact Or.inr (une X' Y')
      · have une (G H : Fam) : di_Une F ρ (⟨G,di_lin _ s0 G⟩,⟨H,di_lin _ s1 H⟩) H G := by
          by_cases e : H = G
          · exact Or.inl ⟨e,e.symm⟩
          · exact Or.inr ⟨e,e,(fun hu => by cases hu),Or.inr ⟨rfl,rfl,x0 G,x1 H⟩⟩
        obtain ⟨n1,n2,n3,n4,n5,n6⟩ := hb
        refine di_movilDosUniones h hv hc h1 (X := Y) (Y := X) (X' := Y') (Y' := X') ⟨n4,n5,n6,n1,n2,n3⟩
          (fun e => hno' (di_doceVuelta _ _ _ _ _ e)) fun p => ?_
        rcases en p with e | e <;> rw [e]
        · exact Or.inl (une X Y)
        · exact Or.inr (une X' Y')
  · have hk' := di_enlacesLinea h hv hc h1
    intro S
    have e : Fintype.card {p // p ∈ di_campos D} = D.k := by rw [Fintype.card_coe,di_camposCuantos]
    have a : S.card ≤ Fintype.card {p // p ∈ di_campos D} := card_le_univ S
    exact (di_firmeSolo h hv (by omega)).mueve (Subset.refl _)

/-! ## 2. El valor de un diagrama es una constante por su armazón -/

/-- El campo de la raíz. -/
def di_campoRaiz (n : ℕ) : Fam × ℤ → Fam × ℤ → ℝ := campoFis n fun i j => tablaRaiz n i j/n

/-- El primer valor normalizado es la constante del diagrama por el armazón. -/
theorem di_valorTotal {K : di_Carta D} (hv : D.Valido) (hK : K.Buena)
    (hex : D.q + D.k + (if D.marca.isSome then 1 else 0) = Fintype.card (di_V K) + 1) {n : ℕ} (hn : 0 < n) :
    valorN 1 D n = di_cte D * (di_armazon K tablaRaiz ma).total n := by
  unfold valorN
  rw [pow_one]
  exact di_cuenta hv hK ma hex hn di_campoRaiz

/-- Los diagramas con sitios que no son de las doce sólo ven la paridad. -/
theorem di_conSitios (hA : LeyArmazon) (hM : LeyMasasRegular) (hF : LeyForma) (hv : D.Valido) (hc : D.Conexo)
    (h1 : D.coste = 1) (hq : 0 < D.q) (hno : ∀ i, D ≠ doce i) : Pares 3 (valorN 1 D) := by
  obtain ⟨φ,ρ,h,h4,h5,h6⟩ := di_deForma hF hv hc h1 hq
  obtain ⟨ma,hma,hR⟩ := hM
  have hmov : (di_armazon (di_carta φ ρ) tablaRaiz ma).Movil := by
    cases φ with
    | una => exact (di_firmeUna h hv univ).movil
    | dos => exact (di_firmeDos h hv univ).movil
    | linea F => exact di_movilDeLinea h hv hc h1 (h5 ⟨F,rfl⟩) (h6 (by simp)) hno
    | cuatro t => exact (di_firmeCuatro h hv (h4 ⟨t,rfl⟩) univ).movil
  have hb := di_bien hv (di_cartaBuena h) hma hR (di_alcanza h hv h4)
  exact ((hA.1 _ hb hmov).escala (di_cte D)).desde (N := 1) fun n hn =>
    di_valorTotal hv (di_cartaBuena h) (di_exponente h hv hc h1 hq) hn

end
end ReinasTercero
#print axioms ReinasTercero.di_conSitios
