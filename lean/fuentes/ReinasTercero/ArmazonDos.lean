import ReinasTercero.ArmazonHilo

/-! # Armazones, 6: los dos cruces por una línea intermedia, como hilo

La suma (1/n) Σ_p M(l,p) M(p,m) en las líneas p de una familia G′ distinta de las dos es el valor de un hilo con
una etiqueta interior. Sus caras son las de las dos casillas que dependen de p. No es suelto, pero cumple
`ar_Buen`: dos caras de la misma dirección y casillas distintas piden mover un extremo. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. El hilo -/

/-- La familia de cada extremo. -/
def ar_fam (F G : Fam) (b : Bool) : Fam := if b then G else F

/-- La línea del extremo b (`false`) y la intermedia (`true`). -/
def ar_lado (b : Bool) : Bool → Bool ⊕ Unit → ℤ := fun e =>
  if e then Pi.single (.inr ()) 1 else Pi.single (.inl b) 1

theorem ar_ladoF (b : Bool) (z : Bool ⊕ Unit → ℤ) : co_val (ar_lado b false) z = z (.inl b) := by
  simp [co_val,ar_lado,Pi.single_apply]

theorem ar_ladoT (b : Bool) (z : Bool ⊕ Unit → ℤ) : co_val (ar_lado b true) z = z (.inr ()) := by
  simp [co_val,ar_lado,Pi.single_apply]

/-- La casilla del extremo b con la línea intermedia. -/
def ar_casilla (c : Bool → ℕ × Cambio Bool Bool) (L : List (Cara Bool)) (b : Bool) : Red (Bool ⊕ Unit) :=
  co_redCruce (c b).1 (c b).2 (ar_lado b) L

/-- El hilo de los dos cruces, con signo menos. -/
def ar_hiloDos (F G G' : Fam) (c : Bool → ℕ × Cambio Bool Bool) (L : List (Cara Bool)) : Hilo F G where
  Y := Unit
  red := let Q := ar_une (ar_casilla c L false) [ar_casilla c L true]
    { Q with caras := Q.caras.filter fun C => C.c (.inr ()) ≠ 0 }
  radio := 2
  peso := fun n z => -(cruceM tablaRaiz n (F,z (.inl false)) (G',z (.inr ())) *
    cruceM tablaRaiz n (G,z (.inl true)) (G',z (.inr ())))
  fila := fun _ => sigue G' 1 0
  columna := fun _ => sigue G' 0 1

section Hilo
variable {F G G' : Fam} {c : Bool → ℕ × Cambio Bool Bool} {L : List (Cara Bool)}

theorem ar_dosCaras {C : Cara (Bool ⊕ Unit)} : C ∈ (ar_hiloDos F G G' c L).red.caras ↔
    (∃ b e t, C = ar_cara (c b).1 (co_formas (c b).2 (ar_lado b) e) t) ∧ C.c (.inr ()) ≠ 0 := by
  simp only [ar_hiloDos,ar_une,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_filter,
    List.mem_append,ar_casilla,ar_carasCelda,decide_eq_true_eq,Bool.exists_bool (p := fun b => ∃ e t, _)]

theorem ar_dosMuros {U : Cara (Bool ⊕ Unit)} : U ∈ (ar_hiloDos F G G' c L).red.muros ↔
    ∃ b, U ∈ (ar_casilla c L b).muros := by
  simp only [ar_hiloDos,ar_une,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    Bool.exists_bool]

theorem ar_dosMallas {U : Cara (Bool ⊕ Unit)} : U ∈ (ar_hiloDos F G G' c L).red.mallas ↔
    ∃ b, U ∈ (ar_casilla c L b).mallas := by
  simp only [ar_hiloDos,ar_une,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    Bool.exists_bool]

theorem ar_dosLicito (z : Bool ⊕ Unit → ℤ) : (ar_hiloDos F G G' c L).red.licito z ↔
    ∀ b, (ar_casilla c L b).licito z := by
  have := ar_uneLicito (ar_casilla c L false) [ar_casilla c L true] z
  simp only [List.mem_singleton,forall_eq] at this
  rw [Bool.forall_bool,← this]
  rfl

/-- El coeficiente de la línea intermedia y el del extremo en cada forma. -/
theorem ar_formaLado (s : Cambio Bool Bool) (b e : Bool) (z : Bool ⊕ Unit → ℤ) :
    co_val (co_formas s (ar_lado b) e) z = s.c e true * z (.inr ()) + s.c e false * z (.inl b) := by
  rw [ar_valForma,ar_ladoF,ar_ladoT]

theorem ar_formaMedia (s : Cambio Bool Bool) (b e : Bool) :
    co_formas s (ar_lado b) e (.inr ()) = s.c e true := by
  simp [co_formas,Fintype.sum_bool,ar_lado]

theorem ar_dosGlobal (a b : ℤ) : (∀ e, (ar_hiloDos F G G' c L).global a b (.inl e) = sigue (ar_fam F G e) a b) ∧
    (ar_hiloDos F G G' c L).global a b (.inr ()) = sigue G' a b := by
  refine ⟨fun e => by cases e <;> rfl,?_⟩
  change a * sigue G' 1 0 + b * sigue G' 0 1 = _
  cases G' <;> simp [sigue]
  ring

/-- Una cara y sus datos: el coeficiente de la línea intermedia es 1 o −1. -/
theorem ar_dosUno (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) {b e t : Bool}
    (h : (ar_cara (c b).1 (co_formas (c b).2 (ar_lado b) e) t).c (.inr ()) ≠ 0) :
    (c b).2.c e true = 1 ∨ (c b).2.c e true = -1 := by
  rw [ar_caraC,ar_formaMedia] at h
  rcases (ar_cruzaFormas (hc b) e).1 with a | a | a
  · rw [a] at h; simp at h
  · exact Or.inl a
  · exact Or.inr a

/-- Resolver β w + α x = T en w, con todo par. -/
theorem ar_resuelve {β α x T : ℤ} (hβ : β = 1 ∨ β = -1) (hx : (2:ℤ) ∣ x) (hT : (2:ℤ) ∣ T) :
    ∃ w, (2:ℤ) ∣ w ∧ β * w + α * x = T := by
  refine ⟨β * (T - α * x),(dvd_sub hT (hx.mul_left _)).mul_left _,?_⟩
  rcases hβ with rfl | rfl <;> ring

/-- Lo que tiene que valer una forma en un paso para que su cara no se mueva. -/
def ar_meta (m : ℕ) (t : Bool) : ℤ := if t then 2*((m:ℤ)+1) else 0

theorem ar_metaPar (m : ℕ) (t : Bool) : (2:ℤ) ∣ ar_meta m t := by
  cases t
  · exact dvd_zero _
  · exact Dvd.intro _ rfl

theorem ar_quieta (m : ℕ) (f : Bool ⊕ Unit → ℤ) (t : Bool) (z : Bool ⊕ Unit → ℤ) :
    (ar_cara m f t).sube z = 0 ↔ co_val f z = ar_meta m t := by
  rw [ar_caraSube]
  cases t
  · simp [ar_meta]
  · simp only [if_true,ar_meta]
    exact ⟨fun h => by linarith,fun h => by linarith⟩

/-! ## 2. Las condiciones de los pasos -/

/-- Un paso de entradas pares, con sus extremos. -/
theorem ar_dosCon {z : Bool ⊕ Unit → ℤ} (hz : ∀ v, (2:ℤ) ∣ z v) :
    ∃ u v, (ar_hiloDos F G G' c L).Con z u v := by
  obtain ⟨u,hu⟩ := hz (.inl false)
  obtain ⟨v,hv⟩ := hz (.inl true)
  exact ⟨u,v,ar_todoPar _ hz,hu,hv⟩

theorem ar_dosUna (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) {C : Cara (Bool ⊕ Unit)}
    (hC : C ∈ (ar_hiloDos F G G' c L).red.caras) (u v : ℤ) :
    ∃ s, (ar_hiloDos F G G' c L).Con s u v ∧ C.sube s = 0 := by
  obtain ⟨⟨b,e,t,rfl⟩,h⟩ := ar_dosCaras.mp hC
  let x : Bool → ℤ := fun b => if b then 2*v else 2*u
  have hx (b : Bool) : (2:ℤ) ∣ x b := by cases b <;> exact Dvd.intro _ rfl
  obtain ⟨w,hw,k⟩ := ar_resuelve (α := (c b).2.c e false) (ar_dosUno hc h) (hx b) (ar_metaPar (c b).1 t)
  refine ⟨Sum.elim x fun _ => w,⟨ar_todoPar _ fun v => ?_,rfl,rfl⟩,(ar_quieta _ _ _ _).mpr ?_⟩
  · rcases v with b | y
    · exact hx b
    · exact hw
  · rw [ar_formaLado]; exact k

/-- En bloque, la fila sube a y la columna b, por m + 1. -/
theorem ar_dosBloque (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) (a₀ b₀ : ℤ) (b e t : Bool)
    (h : (if e then b₀ else a₀) = if t then 2 else 0) :
    (ar_cara (c b).1 (co_formas (c b).2 (ar_lado b) e) t).sube ((ar_hiloDos F G G' c L).global a₀ b₀) = 0 := by
  obtain ⟨g1,g2⟩ := ar_dosGlobal (F := F) (G := G) (G' := G') (c := c) (L := L) a₀ b₀
  rw [ar_quieta,ar_formaBloque (hc b) (a := a₀) (b := b₀) (by rw [ar_ladoF]; exact g1 b)
    (by rw [ar_ladoT]; exact g2),h]
  cases t <;> simp [ar_meta]
  ring

theorem ar_dosDos (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) {C C' : Cara (Bool ⊕ Unit)}
    (hC : C ∈ (ar_hiloDos F G G' c L).red.caras) (hC' : C' ∈ (ar_hiloDos F G G' c L).red.caras)
    (l : Libres C C') :
    (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube ((ar_hiloDos F G G' c L).global a b) = 0 ∧
      C'.sube ((ar_hiloDos F G G' c L).global a b) = 0) ∨
    (∃ u v s, (ar_hiloDos F G G' c L).Con s u v ∧ C.sube s = 0 ∧ C'.sube s = 0) ∧
      (F = G → ∀ {W : Type} [Fintype W] (σ : Bool ⊕ Unit → W → ℤ), σ (.inl false) = σ (.inl true) →
        ¬ Libres (C.trae σ) (C'.trae σ)) := by
  obtain ⟨⟨b,e,t,rfl⟩,h⟩ := ar_dosCaras.mp hC
  obtain ⟨⟨b',e',t',rfl⟩,h'⟩ := ar_dosCaras.mp hC'
  have dos (t : Bool) : (if t then 2 else 0 : ℤ) ∈ ({0,2} : Set ℤ) := by cases t <;> simp
  by_cases q : e = e' ∧ t ≠ t'
  · -- la misma dirección y caras opuestas: hay que mover un extremo
    obtain ⟨rfl,q⟩ := q
    have hb : b ≠ b' := by
      rintro rfl
      refine ar_noLibres (k := -1) (fun v => ?_) l
      rw [ar_caraC,ar_caraC]
      cases t <;> cases t' <;> simp at q ⊢
    refine Or.inr ⟨?_,fun e1 W _ σ hσ => ?_⟩
    · have hβ := ar_dosUno hc h
      have hβ' := ar_dosUno hc h'
      -- un extremo que entra en su forma
      have entra : (c b).2.c e false ≠ 0 ∨ (c b').2.c e false ≠ 0 := by
        by_contra a
        push_neg at a
        obtain ⟨a1,a2⟩ := a
        have f (b : Bool) (a : (c b).2.c e false = 0) (v : Bool ⊕ Unit) :
            co_formas (c b).2 (ar_lado b) e v = (c b).2.c e true * ar_lado b true v := by
          simp only [co_formas,Fintype.sum_bool,a,zero_mul,add_zero]
        have g (v : Bool ⊕ Unit) : ar_lado b true v = ar_lado b' true v := rfl
        refine ar_noLibres (k := (if t then -1 else 1) * (if t' then -1 else 1) *
          ((c b).2.c e true * (c b').2.c e true)) (fun v => ?_) l
        rw [ar_caraC,ar_caraC,f b a1,f b' a2,g]
        rcases hβ with x | x <;> rcases hβ' with x' | x' <;> rw [x,x'] <;> cases t <;> cases t' <;> simp
      -- con x en el extremo b₁, cero en el otro y w en medio
      have pon (b₁ b₂ t₁ t₂ : Bool) (hb : b₁ ≠ b₂) (h1 : (c b₁).2.c e true = 1 ∨ (c b₁).2.c e true = -1)
          (h2 : (c b₂).2.c e true = 1 ∨ (c b₂).2.c e true = -1) (h3 : (c b₁).2.c e false ≠ 0) :
          ∃ u v s, (ar_hiloDos F G G' c L).Con s u v ∧
            (ar_cara (c b₁).1 (co_formas (c b₁).2 (ar_lado b₁) e) t₁).sube s = 0 ∧
            (ar_cara (c b₂).1 (co_formas (c b₂).2 (ar_lado b₂) e) t₂).sube s = 0 := by
        obtain ⟨w,hw,k2⟩ := ar_resuelve (α := (c b₂).2.c e false) (x := 0) h2 (dvd_zero _)
          (ar_metaPar (c b₂).1 t₂)
        obtain ⟨x,hx,k1⟩ := ar_resuelve (α := (c b₁).2.c e true) (x := w)
          ((ar_cruzaFormas (hc b₁) e).2.1.resolve_left h3) hw (ar_metaPar (c b₁).1 t₁)
        let z : Bool ⊕ Unit → ℤ := Sum.elim (fun b => if b = b₁ then x else 0) fun _ => w
        have hz (v : Bool ⊕ Unit) : (2:ℤ) ∣ z v := by
          rcases v with b | y
          · change (2:ℤ) ∣ if b = b₁ then x else 0
            split_ifs
            · exact hx
            · exact dvd_zero _
          · exact hw
        obtain ⟨u,v,huv⟩ := ar_dosCon (F := F) (G := G) (G' := G') (c := c) (L := L) hz
        refine ⟨u,v,z,huv,(ar_quieta _ _ _ _).mpr ?_,(ar_quieta _ _ _ _).mpr ?_⟩
        · rw [ar_formaLado,← k1]
          have z1 : z (.inl b₁) = x := if_pos rfl
          have z2 : z (.inr ()) = w := rfl
          rw [z1,z2]; ring
        · rw [ar_formaLado,← k2]
          have z1 : z (.inl b₂) = 0 := if_neg hb.symm
          have z2 : z (.inr ()) = w := rfl
          rw [z1,z2]
      rcases entra with a | a
      · exact pon b b' t t' hb hβ hβ' a
      · obtain ⟨u,v,s,k1,k2,k3⟩ := pon b' b t' t hb.symm hβ' hβ a
        exact ⟨u,v,s,k1,k3,k2⟩
    · -- con los dos extremos en la misma raya las dos casillas son la misma
      have hf : ar_fam F G b = ar_fam F G b' := by
        subst e1; unfold ar_fam; simp
      have hcc : c b = c b' := Option.some.inj (by rw [← hc b,← hc b',hf])
      have hs (b : Bool) : σ (.inl b) = σ (.inl false) := by cases b <;> simp [hσ]
      have f (b : Bool) (w : W) : ∑ v, co_formas (c b).2 (ar_lado b) e v * σ v w =
          (c b).2.c e true * σ (.inr ()) w + (c b).2.c e false * σ (.inl false) w := by
        have := ar_formaLado (c b).2 b e fun v => σ v w
        rw [hs b] at this
        exact this
      refine ar_noLibres (k := -1) fun w => ?_
      simp only [Cara.trae,ar_caraC]
      have g (b t : Bool) : (∑ v, (if t then -co_formas (c b).2 (ar_lado b) e v else
          co_formas (c b).2 (ar_lado b) e v) * σ v w) =
          (if t then -1 else 1) * ∑ v, co_formas (c b).2 (ar_lado b) e v * σ v w := by
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [g,g,f,f,hcc]
      cases t <;> cases t' <;> simp at q ⊢
  · -- en bloque
    refine Or.inl ⟨if e = false then (if t then 2 else 0) else if t' then 2 else 0,?_,
      if e = true then (if t then 2 else 0) else if t' then 2 else 0,?_,?_,?_⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
    · exact ar_dosBloque hc _ _ b e t (by cases e <;> simp)
    · refine ar_dosBloque hc _ _ b' e' t' ?_
      by_cases a : e = e'
      · have : t = t' := by
          by_contra a'
          exact q ⟨a,a'⟩
        subst this
        split_ifs <;> rfl
      · cases e <;> cases e' <;> simp at a ⊢

end Hilo

end
end ReinasTercero
