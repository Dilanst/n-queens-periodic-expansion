import ReinasTercero.TerceroMeta
import ReinasCoste.Final

/-! # Las doce parejas son diagramas válidos, conexos, sin marca, de coste uno y distintos dos a dos -/
namespace ReinasTercero
open Finset ReinasCoste Diagrama
noncomputable section

variable {F X Y X' Y' : Fam}

/-- Las tres familias de cada sitio son distintas. -/
def Bueno (F X Y X' Y' : Fam) : Prop := F ≠ X ∧ F ≠ X' ∧ X ≠ X' ∧ F ≠ Y ∧ F ≠ Y' ∧ Y ≠ Y'

instance : Decidable (Bueno F X Y X' Y') := by unfold Bueno; infer_instance

theorem buenosDoce : ∀ i, let d := datosDoce i; Bueno d.1 d.2.1.1 d.2.1.2 d.2.2.1 d.2.2.2 := by decide

theorem cPar0 (G : Fam) : (cruzado F X Y X' Y').par (.sitio 0 G) =
    if G = F then .sitio 1 F else if G = X then .sitio 1 Y else if G = X' then .sitio 1 Y' else
      .sitio 0 G := rfl
theorem cPar1 (G : Fam) : (cruzado F X Y X' Y').par (.sitio 1 G) =
    if G = F then .sitio 0 F else if G = Y then .sitio 0 X else if G = Y' then .sitio 0 X' else
      .sitio 1 G := rfl
theorem cTipo0 (G : Fam) : (cruzado F X Y X' Y').tipo (.sitio 0 G) =
    if G = X ∨ G = X' then .campo else .identidad := rfl
theorem cTipo1 (G : Fam) : (cruzado F X Y X' Y').tipo (.sitio 1 G) =
    if G = Y ∨ G = Y' then .campo else .identidad := rfl

theorem enPuertos (p : Puerto) : p ∈ (cruzado F X Y X' Y').Puertos ↔
    (∃ G, (G = F ∨ G = X ∨ G = X') ∧ p = .sitio 0 G) ∨ (∃ G, (G = F ∨ G = Y ∨ G = Y') ∧ p = .sitio 1 G) := by
  have h2 : (cruzado F X Y X' Y').q = 2 := rfl
  have h0 : (cruzado F X Y X' Y').dirs 0 = {F,X,X'} := rfl
  have h1 : (cruzado F X Y X' Y').dirs 1 = {F,Y,Y'} := rfl
  have hm : (cruzado F X Y X' Y').m = 0 := rfl
  have hk : (cruzado F X Y X' Y').marca = none := rfl
  unfold Puertos puertosSitio puertosNudo puertosMarca
  rw [h2,hm,hk]
  simp only [mem_union,mem_biUnion,mem_range,mem_image,range_zero,biUnion_empty,not_mem_empty,or_false,
    Option.isSome_none,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨i,hi,G,hG,rfl⟩
    interval_cases i
    · rw [h0] at hG; exact Or.inl ⟨G,by simpa using hG,rfl⟩
    · rw [h1] at hG; exact Or.inr ⟨G,by simpa using hG,rfl⟩
  · rintro (⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩)
    · exact ⟨0,by decide,G,by rw [h0]; simpa using hG,rfl⟩
    · exact ⟨1,by decide,G,by rw [h1]; simpa using hG,rfl⟩

theorem validoCruzado (h : Bueno F X Y X' Y') : (cruzado F X Y X' Y').Valido := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun κ hκ => absurd hκ (Nat.not_lt_zero _),fun κ _ => ⟨rfl,rfl⟩,
    fun G (hG : none = some G) => absurd hG (by simp),fun p hp => ?_,fun p hp => ?_,fun p hp ht => ?_⟩
  · have hi' : i < 2 := hi
    interval_cases i
    · left; change ({F,X,X'} : Finset Fam).card = 3
      rw [card_insert_of_not_mem (by simp [h1,h2]),card_insert_of_not_mem (by simp [h3]),card_singleton]
    · left; change ({F,Y,Y'} : Finset Fam).card = 3
      rw [card_insert_of_not_mem (by simp [h4,h5]),card_insert_of_not_mem (by simp [h6]),card_singleton]
  · have hi' : 2 ≤ i := hi
    change (if i = 0 then _ else if i = 1 then _ else ∅) = ∅
    rw [if_neg (by omega),if_neg (by omega)]
  · rw [enPuertos] at hp
    rcases hp with ⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩
    · rcases hG with rfl | rfl | rfl <;>
        simp [cPar0,cPar1,cTipo0,cTipo1,enPuertos,h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,
          h6.symm]
    · rcases hG with rfl | rfl | rfl <;>
        simp [cPar0,cPar1,cTipo0,cTipo1,enPuertos,h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,
          h6.symm]
  · rw [enPuertos] at hp
    push_neg at hp
    rcases p with ⟨i,G⟩ | _ | _
    · match i with
      | 0 =>
        have : ¬ (G = F ∨ G = X ∨ G = X') := fun hg => hp.1 G hg rfl
        push_neg at this
        simp [cruzado,this.1,this.2.1,this.2.2]
      | 1 =>
        have : ¬ (G = F ∨ G = Y ∨ G = Y') := fun hg => hp.2 G hg rfl
        push_neg at this
        simp [cruzado,this.1,this.2.1,this.2.2]
      | i+2 => exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · rw [enPuertos] at hp
    rcases hp with ⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩
    · rcases hG with rfl | rfl | rfl
      · simp [cruzado,famP,Puerto.esNudo]
      · simp [cruzado] at ht
      · simp [cruzado] at ht
    · rcases hG with rfl | rfl | rfl
      · simp [cruzado,famP,Puerto.esNudo]
      · simp [cruzado] at ht
      · simp [cruzado] at ht

theorem conexoCruzado (F X Y X' Y' : Fam) : (cruzado F X Y X' Y').Conexo := by
  refine ⟨⟨.sitio 0 F,(enPuertos _).mpr (Or.inl ⟨F,Or.inl rfl,rfl⟩)⟩,fun T hT ⟨p,hp,hpT⟩ q hq => ?_⟩
  have m0 : Puerto.sitio 0 F ∈ (cruzado F X Y X' Y').Puertos := (enPuertos _).mpr (Or.inl ⟨F,Or.inl rfl,rfl⟩)
  have m1 : Puerto.sitio 1 F ∈ (cruzado F X Y X' Y').Puertos := (enPuertos _).mpr (Or.inr ⟨F,Or.inl rfl,rfl⟩)
  have e0 : (cruzado F X Y X' Y').par (.sitio 0 F) = .sitio 1 F := by simp [cruzado]
  have e1 : (cruzado F X Y X' Y').par (.sitio 1 F) = .sitio 0 F := by simp [cruzado]
  have a : Vertice.sitio 0 ∈ T ↔ Vertice.sitio 1 ∈ T := by
    constructor
    · intro h0; have := hT _ m0 h0; rwa [e0] at this
    · intro h0; have := hT _ m1 h0; rwa [e1] at this
  have b : Vertice.sitio 0 ∈ T := by
    rcases (enPuertos _).mp hp with ⟨G,_,rfl⟩ | ⟨G,_,rfl⟩
    · exact hpT
    · exact a.mpr hpT
  rcases (enPuertos _).mp hq with ⟨G,_,rfl⟩ | ⟨G,_,rfl⟩
  · exact b
  · exact a.mp b

private def i0 : Fin (cruzado F X Y X' Y').q := (0 : Fin 2)
private def i1 : Fin (cruzado F X Y X' Y').q := (1 : Fin 2)

theorem unidoCruzado (h : Bueno F X Y X' Y') {G : Fam} {i j : ℕ} :
    (cruzado F X Y X' Y').Unido G i j ↔ G = F ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  constructor
  · rintro ⟨hi,hj,a,b,c,d,e⟩
    have hi' : i < 2 := hi
    have hj' : j < 2 := hj
    have e' : (cruzado F X Y X' Y').par (.sitio i G) = .sitio j G := by
      rcases e with e | ⟨κ,t,t',e,_⟩
      · exact e
      · exfalso
        interval_cases i <;> simp only [cruzado] at e <;> split_ifs at e
    interval_cases i
    · have g : G = F := by
        have a' : G = F ∨ G = X ∨ G = X' := by simpa [cruzado] using a
        rcases a' with g | g | g
        · exact g
        · subst g; simp [cruzado] at c
        · subst g; simp [cruzado] at c
      subst g
      simp only [cruzado,if_true,Puerto.sitio.injEq] at e'
      exact ⟨rfl,Or.inl ⟨rfl,e'.1.symm⟩⟩
    · have g : G = F := by
        have a' : G = F ∨ G = Y ∨ G = Y' := by simpa [cruzado] using a
        rcases a' with g | g | g
        · exact g
        · subst g; simp [cruzado] at c
        · subst g; simp [cruzado] at c
      subst g
      simp only [cruzado,if_true,Puerto.sitio.injEq] at e'
      exact ⟨rfl,Or.inr ⟨rfl,e'.1.symm⟩⟩
  · rintro ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · refine ⟨show (0:ℕ) < 2 by decide,show (1:ℕ) < 2 by decide,?_,?_,?_,?_,Or.inl ?_⟩ <;>
        simp [cruzado,h1,h2,h4,h5]
    · refine ⟨show (1:ℕ) < 2 by decide,show (0:ℕ) < 2 by decide,?_,?_,?_,?_,Or.inl ?_⟩ <;>
        simp [cruzado,h1,h2,h4,h5]

theorem rangoCruzado (h : Bueno F X Y X' Y') : (cruzado F X Y X' Y').rango = 1 := by
  let D := cruzado F X Y X' Y'
  let v : D.Coord → ℝ := ecu D F i0 i1
  have hv : v ≠ 0 := by
    intro hz
    have a := congrFun hz (i0,0)
    have b := congrFun hz (i0,1)
    simp only [v,ecu,Pi.zero_apply] at a b
    have n01 : (i0 : Fin D.q) ≠ i1 := show (0 : Fin 2) ≠ 1 by decide
    rw [if_pos trivial,if_neg n01,sub_zero] at a b
    cases F <;> simp [cf] at a b
  have e : D.Ecu = {v,-v} := by
    ext w
    constructor
    · rintro ⟨G,i,j,hu,rfl⟩
      obtain ⟨rfl,⟨hi,hj⟩ | ⟨hi,hj⟩⟩ := (unidoCruzado h).mp hu
      · left
        have a : i = i0 := Fin.ext hi
        have b : j = i1 := Fin.ext hj
        rw [a,b]
      · right
        have a : i = i1 := Fin.ext hi
        have b : j = i0 := Fin.ext hj
        rw [Set.mem_singleton_iff,a,b]
        funext c; simp only [v,ecu,Pi.neg_apply]; ring
    · rintro (rfl | hw)
      · exact ⟨F,i0,i1,(unidoCruzado h).mpr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
      · rw [Set.mem_singleton_iff] at hw
        refine ⟨F,i1,i0,(unidoCruzado h).mpr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩,?_⟩
        rw [hw]; funext c; simp only [v,ecu,Pi.neg_apply]; ring
  change Module.finrank ℝ (Submodule.span ℝ D.Ecu) = 1
  have s : Submodule.span ℝ D.Ecu = Submodule.span ℝ {v} := by
    rw [e]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (by simp))
    rintro w (rfl | hw)
    · exact Submodule.mem_span_singleton_self _
    · rw [Set.mem_singleton_iff.mp hw]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  rw [s,finrank_span_singleton hv]

theorem enlacesCruzado (h : Bueno F X Y X' Y') : (cruzado F X Y X' Y').k = 2 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have e : ((cruzado F X Y X' Y').Puertos.filter fun p =>
      (cruzado F X Y X' Y').tipo p = .campo ∧ p.orden < ((cruzado F X Y X' Y').par p).orden) =
      {.sitio 0 X,.sitio 0 X'} := by
    ext p
    rw [mem_filter,enPuertos,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩,ht,ho⟩
      · rcases hG with rfl | rfl | rfl
        · simp [cruzado,h1,h2] at ht
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exfalso
        have key (G H : Fam) : ¬ (Puerto.orden (.sitio 1 G) < Puerto.orden (.sitio 0 H)) := by
          cases G <;> cases H <;> decide
        rcases hG with rfl | rfl | rfl
        · simp [cruzado,h4,h5] at ht
        · simp only [cruzado,h4.symm,if_true,if_false] at ho
          exact key _ _ ho
        · simp only [cruzado,h5.symm,h6.symm,if_true,if_false] at ho
          exact key _ _ ho
    · have key (G H : Fam) : Puerto.orden (.sitio 0 G) < Puerto.orden (.sitio 1 H) := by
        cases G <;> cases H <;> decide
      rintro (rfl | rfl)
      · refine ⟨Or.inl ⟨X,by simp,rfl⟩,by simp [cruzado],?_⟩
        simp only [cruzado,h1.symm,if_true,if_false]; exact key _ _
      · refine ⟨Or.inl ⟨X',by simp,rfl⟩,by simp [cruzado],?_⟩
        simp only [cruzado,h2.symm,h3.symm,if_true,if_false]; exact key _ _
  unfold Diagrama.k
  convert congrArg card e using 1
  rw [card_pair (by simpa using h3)]

theorem costeCruzado (h : Bueno F X Y X' Y') : (cruzado F X Y X' Y').coste = 1 := by
  have hf : (cruzado F X Y X' Y').f = 0 := by unfold Diagrama.f; simp [cruzado]
  have hx := xb_xd_none (D := cruzado F X Y X' Y') rfl
  have hq : (cruzado F X Y X' Y').q = 2 := rfl
  unfold Diagrama.coste
  rw [rangoCruzado h,enlacesCruzado h,hf,hx.1,hq]
  norm_num

/-- Las doce parejas están en la lista de U₁. -/
theorem doceBien (i : Fin 12) : (doce i).Valido ∧ (doce i).Conexo ∧ (doce i).marca = none ∧
  (doce i).coste = 1 :=
  ⟨validoCruzado (buenosDoce i),conexoCruzado _ _ _ _ _,rfl,costeCruzado (buenosDoce i)⟩

theorem paresDoce : ∀ i j : Fin 12, (∀ G : Fam, (doce i).par (.sitio 0 G) = (doce j).par (.sitio 0 G)) →
    (∀ G : Fam, (doce i).tipo (.sitio 0 G) = (doce j).tipo (.sitio 0 G)) → i = j := by decide

theorem doceInyectiva : Function.Injective doce := fun i j h =>
  paresDoce i j (fun G => by rw [h]) (fun G => by rw [h])

end
end ReinasTercero
