import ReinasTercero.ArmazonMeta

/-! # Armazones de etiquetas libres

Cada etiqueta es una línea entera, con su familia, y no hay sitios. Las caras son las de las casillas donde se
cortan ciertas parejas de etiquetas y el rango de las que no se cortan con ninguna. Son los diagramas sin sitios
y las trazas cerradas de la inversa. Aquí se comprueba de una vez todo lo combinatorio: están bien formados si
el peso es regular, y son móviles, porque cada cara se resuelve con una etiqueta suya. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V I : Type} [Fintype V] [Fintype I]

/-- La etiqueta v como raya. -/
def al_raya (fam : V → Fam) (v : V) : Raya V := ⟨fam v,Pi.single v 1⟩

/-- La red mínima del cruce de dos rayas: caras, paridad y muros de la casilla. -/
def al_cruce (p : Raya V × Raya V) : Red V :=
  match cruza p.1.fam p.2.fam with
  | some (m,s) => co_redCruce m s (fun b => if b then p.2.c else p.1.c) []
  | none => ⟨[],[],[],[]⟩

/-- La red: las casillas de `cr`, el rango de las etiquetas `su`, los muros de unas y otras, y unas mallas. -/
def al_red (fam : V → Fam) (cr : List (V × V)) (su : List V) (ma : List (Cara V)) : Red V :=
  ⟨(cr.flatMap fun p => (al_cruce (al_raya fam p.1,al_raya fam p.2)).caras) ++
      su.flatMap fun v => rangoCaras (fam v) v,
    cr.flatMap fun p => (al_cruce (al_raya fam p.1,al_raya fam p.2)).pares,
    (cr.flatMap fun p => (al_cruce (al_raya fam p.1,al_raya fam p.2)).muros) ++
      (univ : Finset V).toList.flatMap fun v => rangoMuros (fam v) v,ma⟩

/-- El armazón, con un peso y un enlace del campo por cada índice de I. -/
def al_armazon (fam : V → Fam) (cr : List (V × V)) (su : List V) (ma : List (Cara V)) (en : I → V × V)
    (peso : ℕ → (V → ℤ) → ℝ) : Armazon where
  V := V
  I := I
  red := al_red fam cr su ma
  radio := 2
  peso := peso
  enlace := fun i => (al_raya fam (en i).1,al_raya fam (en i).2)
  fila := fun v => sigue (fam v) 1 0
  columna := fun v => sigue (fam v) 0 1

theorem al_val (v : V) (x : V → ℤ) : co_val (Pi.single v 1) x = x v := by
  simp [co_val,Pi.single_apply]

theorem al_carasCruce (p : Raya V × Raya V) : carasCruce p = (al_cruce p).caras := by
  unfold carasCruce al_cruce
  cases cruza p.1.fam p.2.fam with
  | none => rfl
  | some q => rfl

/-- La etiqueta v sube `sigue (fam v) a b` en el desplazamiento en bloque. -/
theorem al_bloque (F : Fam) (a b : ℤ) : a * sigue F 1 0 + b * sigue F 0 1 = sigue F a b := by
  cases F <;> simp only [sigue] <;> ring

/-! ## 1. La casilla de un cruce sube en bloque -/

/-- Las dos formas de la casilla, por m + 1, cuando las líneas valen x e y. -/
theorem al_formas (s : Cambio Bool Bool) (hs : ∀ b, s.a b = 0 ∧ s.b b = 0) (p : Raya V × Raya V) (z : V → ℤ)
    (t : Bool) : lleva (co_formas s fun b => if b then p.2.c else p.1.c) z t =
      s.c t false * co_val p.1.c z + s.c t true * co_val p.2.c z := by
  rw [co_formasVale s hs _ 0]
  unfold Cambio.forma afin
  obtain ⟨h1,h2⟩ := hs t
  rw [h1,h2,Fintype.sum_bool]
  simp only [if_true,Bool.false_eq_true,if_false,zero_mul,add_zero]
  ring

/-- Si las líneas suben en bloque, la casilla sube (a, b). -/
theorem al_casilla {F G : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F G = some (m,s)) (a b : ℤ)
    (t : Bool) : s.c t false * sigue F a b + s.c t true * sigue G a b = ((m:ℤ)+1) * if t then b else a := by
  cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> cases t <;> simp [lee1,sigue] <;> ring

/-- Una cara, muro o malla de la casilla, en función de lo que suben las dos líneas. -/
theorem al_sube {m : ℕ} {s : Cambio Bool Bool} (hs : ∀ b, s.a b = 0 ∧ s.b b = 0) (p : Raya V × Raya V)
    (C : Cara Bool) (z : V → ℤ) : (co_trae m (co_formas s fun b => if b then p.2.c else p.1.c) C).sube z =
      C.c false * (s.c false false * co_val p.1.c z + s.c false true * co_val p.2.c z) +
        C.c true * (s.c true false * co_val p.1.c z + s.c true true * co_val p.2.c z) +
          2 * (((m:ℤ)+1) * C.a) := by
  unfold Cara.sube co_trae
  rw [traeSuma,Fintype.sum_bool,al_formas s hs p z false,al_formas s hs p z true]
  ring

/-- En bloque. -/
theorem al_subeBloque {p : Raya V × Raya V} {m : ℕ} {s : Cambio Bool Bool}
    (h : cruza p.1.fam p.2.fam = some (m,s)) (C : Cara Bool) {z : V → ℤ} {a b : ℤ}
    (h1 : co_val p.1.c z = sigue p.1.fam a b)
    (h2 : co_val p.2.c z = sigue p.2.fam a b) :
    (co_trae m (co_formas s fun b => if b then p.2.c else p.1.c) C).sube z =
      ((m:ℤ)+1) * (C.c false * a + C.c true * b + 2 * C.a) := by
  rw [al_sube (co_cruzaCero h) p C z,h1,h2,al_casilla h a b false,al_casilla h a b true]
  simp only [Bool.false_eq_true,if_false,if_true]
  ring

/-- Las cuatro caras y los seis muros de una casilla se dejan quietos en bloque. -/
theorem al_quietaCaras {C : Cara Bool} (hC : C ∈ (redCasilla []).caras) :
    ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.c false * a + C.c true * b + 2 * C.a = 0 := by
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ⟨0,by simp,0,by simp,by simp⟩
  · exact ⟨2,by simp,0,by simp,by simp⟩
  · exact ⟨0,by simp,0,by simp,by simp⟩
  · exact ⟨0,by simp,2,by simp,by simp⟩

theorem al_quietaMuros {C : Cara Bool} (hC : C ∈ (redCasilla []).muros) :
    (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.c false * a + C.c true * b + 2 * C.a = 0) ∧
      C.c false = 1 := by
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨0,by simp,0,by simp,by simp⟩,by simp⟩
  · exact ⟨⟨2,by simp,0,by simp,by simp⟩,by simp⟩
  · exact ⟨⟨0,by simp,2,by simp,by simp⟩,by simp⟩
  · exact ⟨⟨2,by simp,0,by simp,by simp⟩,by simp⟩
  · exact ⟨⟨0,by simp,0,by simp,by simp⟩,by simp⟩
  · exact ⟨⟨2,by simp,2,by simp,by simp⟩,by simp⟩

/-- Para cualquier pareja de rayas que suba en bloque: sus caras y sus muros se dejan quietos, y ningún muro
tiene forma nula. -/
theorem al_cruceBloque (p : Raya V × Raya V) (z : ℤ → ℤ → V → ℤ)
    (h1 : ∀ a b, co_val p.1.c (z a b) = sigue p.1.fam a b)
    (h2 : ∀ a b, co_val p.2.c (z a b) = sigue p.2.fam a b) :
    (∀ C ∈ (al_cruce p).caras, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (z a b) = 0) ∧
    ∀ W ∈ (al_cruce p).muros, (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), W.sube (z a b) = 0) ∧ W.c ≠ 0 := by
  unfold al_cruce
  cases h : cruza p.1.fam p.2.fam with
  | none => exact ⟨fun C hC => absurd hC List.not_mem_nil,fun C hC => absurd hC List.not_mem_nil⟩
  | some q =>
    obtain ⟨m,s⟩ := q
    have hq : ((m:ℤ)+1) ≠ 0 := by positivity
    refine ⟨fun C hC => ?_,fun W hW => ?_⟩
    · obtain ⟨C₀,hC₀,rfl⟩ := List.mem_map.mp hC
      obtain ⟨a,ha,b,hb,e⟩ := al_quietaCaras hC₀
      exact ⟨a,ha,b,hb,by rw [al_subeBloque h C₀ (h1 a b) (h2 a b),e,mul_zero]⟩
    · obtain ⟨C₀,hC₀,rfl⟩ := List.mem_map.mp hW
      obtain ⟨⟨a,ha,b,hb,e⟩,k⟩ := al_quietaMuros hC₀
      refine ⟨⟨a,ha,b,hb,by rw [al_subeBloque h C₀ (h1 a b) (h2 a b),e,mul_zero]⟩,fun z0 => hq ?_⟩
      have e1 := al_subeBloque h C₀ (h1 1 0) (h2 1 0)
      unfold Cara.sube at e1
      rw [z0] at e1
      simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_add,k,co_trae] at e1
      linarith

/-! ## 2. Dos caras de etiquetas libres se dejan quietas a la vez -/

variable (fam : V → Fam)

/-- El signo relativo de las dos etiquetas en la única forma mixta de un cruce que no es de dos oblicuas. -/
def al_signo : Fam → Fam → ℤ
  | .C, .D => 1
  | .D, .C => 1
  | _, _ => -1

/-- Una cara con una o dos etiquetas y coeficientes 1 o −1. Si tiene dos, o son las dos oblicuas y el término en
n es par, o el producto de los signos sólo depende de las familias. -/
def al_Simple (C : Cara V) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ v, v ≠ a → v ≠ b → C.c v = 0) ∧ (C.c a = 0 ∨ C.c a = 1 ∨ C.c a = -1) ∧
    (C.c b = 0 ∨ C.c b = 1 ∨ C.c b = -1) ∧ (C.c a ≠ 0 → C.c b ≠ 0 →
      (Oblicua (fam a) ∧ Oblicua (fam b) ∧ (2:ℤ) ∣ C.a) ∨
        (¬(Oblicua (fam a) ∧ Oblicua (fam b)) ∧ C.c a * C.c b = al_signo (fam a) (fam b)))

/-- La cara sólo depende de dos etiquetas. -/
theorem al_subeDos {C : Cara V} {a b : V} (hab : a ≠ b) (h : ∀ v, v ≠ a → v ≠ b → C.c v = 0) (s : V → ℤ) :
    C.sube s = C.c a * s a + C.c b * s b + 2 * C.a := by
  unfold Cara.sube
  rw [← sum_subset (subset_univ {a,b}) fun v _ hv => ?_,sum_pair hab]
  simp only [mem_insert,mem_singleton,not_or] at hv
  rw [h v hv.1 hv.2,zero_mul]

/-- Las caras de un cruce son simples. -/
theorem al_simpleCruce {a b : V} (hab : a ≠ b) {C : Cara V}
    (hC : C ∈ (al_cruce (al_raya fam a,al_raya fam b)).caras) : al_Simple fam C := by
  unfold al_cruce al_raya at hC
  dsimp only at hC
  cases h : cruza (fam a) (fam b) with
  | none => rw [h] at hC; exact absurd hC List.not_mem_nil
  | some q =>
    obtain ⟨m,s⟩ := q
    rw [h] at hC
    obtain ⟨C₀,hC₀,rfl⟩ := List.mem_map.mp hC
    have e (v : V) : (co_trae m (co_formas s fun b' => if b' then Pi.single b 1 else Pi.single a 1) C₀).c v =
        (if v = a then C₀.c false * s.c false false + C₀.c true * s.c true false else 0) +
          if v = b then C₀.c false * s.c false true + C₀.c true * s.c true true else 0 := by
      simp only [co_trae,co_formas,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,Pi.single_apply]
      split_ifs <;> ring
    refine ⟨a,b,hab,fun v h1 h2 => by rw [e,if_neg h1,if_neg h2,add_zero],?_⟩
    rw [e a,e b,if_pos rfl,if_neg hab,if_neg hab.symm,if_pos rfl,add_zero,zero_add]
    simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC₀
    generalize fam a = F at h ⊢
    generalize fam b = G at h ⊢
    cases F <;> cases G <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> rcases hC₀ with rfl | rfl | rfl | rfl <;>
      simp [lee1,co_trae,Oblicua,al_signo]

/-- Las del rango de una etiqueta, también. Hace falta otra etiqueta que haga de segunda. -/
theorem al_simpleRango {a b : V} (hab : a ≠ b) {C : Cara V} (hC : C ∈ rangoCaras (fam a) a) :
    al_Simple fam C := by
  have hb : b ≠ a := hab.symm
  refine ⟨a,b,hab,?_⟩
  generalize fam a = F at hC ⊢
  cases F <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;>
    rcases hC with rfl | rfl <;> refine ⟨fun v h1 _ => by simp [Pi.single_apply,h1],?_,?_,?_⟩ <;>
      simp [Pi.single_apply,hb]

/-- Resolver una cara con una etiqueta suya, sin tocar las demás. -/
theorem al_resuelve {C : Cara V} (h : al_Simple fam C) {d : V} (hd : C.c d ≠ 0) {s : V → ℤ}
    (hs : ∀ v, (2:ℤ) ∣ s v) : ∃ t : ℤ, (2:ℤ) ∣ t ∧ C.sube (fun v => if v = d then t else s v) = 0 := by
  obtain ⟨a,b,hab,h0,ha,hb,_⟩ := h
  have k (x y e : ℤ) (hx : x = 1 ∨ x = -1) (hy : (2:ℤ) ∣ y) :
      (2:ℤ) ∣ -x*(y+2*e) ∧ x*(-x*(y+2*e)) + y + 2*e = 0 := by
    obtain ⟨w,rfl⟩ := hy
    rcases hx with rfl | rfl
    · exact ⟨⟨-(w+e),by ring⟩,by ring⟩
    · exact ⟨⟨w+e,by ring⟩,by ring⟩
  by_cases h1 : d = a
  · subst h1
    obtain ⟨k1,k2⟩ := k (C.c d) (C.c b * s b) C.a (ha.resolve_left hd) (Dvd.dvd.mul_left (hs b) _)
    refine ⟨_,k1,?_⟩
    rw [al_subeDos hab h0,if_pos rfl,if_neg hab.symm]; linarith
  by_cases h2 : d = b
  · subst h2
    obtain ⟨k1,k2⟩ := k (C.c d) (C.c a * s a) C.a (hb.resolve_left hd) (Dvd.dvd.mul_left (hs a) _)
    refine ⟨_,k1,?_⟩
    rw [al_subeDos hab h0,if_neg hab,if_pos rfl]; linarith
  · exact absurd (h0 d h1 h2) hd

/-- Cambiar una etiqueta que no está en la cara no la mueve. -/
theorem al_noToca {C : Cara V} {d : V} (hd : C.c d = 0) (s : V → ℤ) (t : ℤ) :
    C.sube (fun v => if v = d then t else s v) = C.sube s := by
  unfold Cara.sube
  congr 1
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v = d
  · rw [h,hd,zero_mul,zero_mul]
  · simp only [if_neg h]

/-- Si una cara tiene una etiqueta que la otra no tiene, se resuelven una detrás de otra. -/
theorem al_unaTrasOtra {C C' : Cara V} (h : al_Simple fam C) (h' : al_Simple fam C') {e d : V} (he : C.c e ≠ 0)
    (hd : C'.c d ≠ 0) (hn : C.c d = 0) : ∃ s : V → ℤ, (∀ v, (2:ℤ) ∣ s v) ∧ C.sube s = 0 ∧ C'.sube s = 0 := by
  obtain ⟨t,ht,r⟩ := al_resuelve fam h he (s := fun _ => 0) fun _ => dvd_zero _
  have hs (v : V) : (2:ℤ) ∣ (fun v => if v = e then t else 0) v := by dsimp only; split_ifs <;> simp [ht]
  obtain ⟨t',ht',r'⟩ := al_resuelve fam h' hd hs
  refine ⟨_,fun v => ?_,?_,r'⟩
  · by_cases k : v = d
    · rw [if_pos k]; exact ht'
    · rw [if_neg k]; exact hs v
  · rw [al_noToca hn]; exact r

theorem al_dosCaras {C C' : Cara V} (h : al_Simple fam C) (h' : al_Simple fam C') (hl : Libres C C') :
    ∃ s : V → ℤ, (∀ v, (2:ℤ) ∣ s v) ∧ C.sube s = 0 ∧ C'.sube s = 0 := by
  have uno {C C' : Cara V} (hl : Libres C C') : ∃ e, C.c e ≠ 0 := by
    obtain ⟨v,w,hl⟩ := hl
    by_contra k
    push_neg at k
    exact hl (by rw [k v,k w,zero_mul,zero_mul])
  have hl' : Libres C' C := by obtain ⟨v,w,k⟩ := hl; exact ⟨w,v,fun r => k (by linarith)⟩
  obtain ⟨e,he⟩ := uno hl
  obtain ⟨e',he'⟩ := uno hl'
  by_cases h1 : ∃ d, C'.c d ≠ 0 ∧ C.c d = 0
  · obtain ⟨d,hd,hn⟩ := h1
    exact al_unaTrasOtra fam h h' he hd hn
  by_cases h2 : ∃ d, C.c d ≠ 0 ∧ C'.c d = 0
  · obtain ⟨d,hd,hn⟩ := h2
    obtain ⟨s,a,b,c⟩ := al_unaTrasOtra fam h' h he' hd hn
    exact ⟨s,a,c,b⟩
  push_neg at h1 h2
  -- las dos tienen las mismas etiquetas
  obtain ⟨a,b,hab,h0,ha,hb,hx⟩ := h
  obtain ⟨a',b',hab',h0',ha',hb',hx'⟩ := h'
  have n0' (v : V) (p : v ≠ a) (q : v ≠ b) : C'.c v = 0 := by
    by_contra k; exact h1 v k (h0 v p q)
  have key (v w : V) (p : C.c v * C'.c w ≠ C.c w * C'.c v) : C.c a * C'.c b ≠ C.c b * C'.c a := by
    intro r
    have r' : C.c b * C'.c a = C.c a * C'.c b := r.symm
    by_cases v1 : v = a
    · by_cases w1 : w = a
      · exact p (by rw [v1,w1])
      by_cases w2 : w = b
      · exact p (by rw [v1,w2]; linarith)
      · exact p (by rw [h0 w w1 w2,n0' w w1 w2]; ring)
    by_cases v2 : v = b
    · by_cases w1 : w = a
      · exact p (by rw [v2,w1]; linarith)
      by_cases w2 : w = b
      · exact p (by rw [v2,w2])
      · exact p (by rw [h0 w w1 w2,n0' w w1 w2]; ring)
    · exact p (by rw [h0 v v1 v2,n0' v v1 v2]; ring)
  obtain ⟨v,w,hl⟩ := hl
  have hd := key v w hl
  have na : C.c a ≠ 0 := by
    intro k
    have : C'.c a = 0 := by by_contra q; exact h1 a q k
    exact hd (by rw [k,this]; ring)
  have nb : C.c b ≠ 0 := by
    intro k
    have : C'.c b = 0 := by by_contra q; exact h1 b q k
    exact hd (by rw [k,this]; ring)
  have na' : C'.c a ≠ 0 := h2 a na
  have nb' : C'.c b ≠ 0 := h2 b nb
  -- las etiquetas de C' son las mismas dos
  have par : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
    have k1 : a = a' ∨ a = b' := by by_contra k; push_neg at k; exact na' (h0' a k.1 k.2)
    have k2 : b = a' ∨ b = b' := by by_contra k; push_neg at k; exact nb' (h0' b k.1 k.2)
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact absurd rfl hab
  have sim (F G : Fam) : al_signo F G = al_signo G F := by cases F <;> cases G <;> rfl
  have k1 := hx na nb
  have k2 : (Oblicua (fam a) ∧ Oblicua (fam b) ∧ (2:ℤ) ∣ C'.a) ∨
      (¬(Oblicua (fam a) ∧ Oblicua (fam b)) ∧ C'.c a * C'.c b = al_signo (fam a) (fam b)) := by
    rcases par with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hx' na' nb'
    · rcases hx' nb' na' with ⟨p,q,r⟩ | ⟨p,q⟩
      · exact Or.inl ⟨q,p,r⟩
      · exact Or.inr ⟨fun k => p k.symm,by rw [sim]; linarith⟩
  have ua := ha.resolve_left na
  have ub := hb.resolve_left nb
  have ua' : C'.c a = 1 ∨ C'.c a = -1 := by
    rcases par with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha'.resolve_left na'
    · exact hb'.resolve_left na'
  have ub' : C'.c b = 1 ∨ C'.c b = -1 := by
    rcases par with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hb'.resolve_left nb'
    · exact ha'.resolve_left nb'
  rcases k1 with ⟨oa,ob,x,hx1⟩ | ⟨no,s1⟩
  · rcases k2 with ⟨_,_,y,hy1⟩ | ⟨no,_⟩
    · -- las dos oblicuas: se despeja
      have e1 := al_subeDos (C := C) hab h0
      have e2 := al_subeDos (C := C') hab n0'
      have fin (sa sb : ℤ) (pa : (2:ℤ) ∣ sa) (pb : (2:ℤ) ∣ sb) (r1 : C.c a * sa + C.c b * sb + 2*C.a = 0)
          (r2 : C'.c a * sa + C'.c b * sb + 2*C'.a = 0) :
          ∃ s : V → ℤ, (∀ v, (2:ℤ) ∣ s v) ∧ C.sube s = 0 ∧ C'.sube s = 0 := by
        refine ⟨fun v => if v = a then sa else if v = b then sb else 0,fun v => ?_,?_,?_⟩
        · dsimp only; split_ifs <;> simp [pa,pb]
        · rw [e1,if_pos rfl,if_neg hab.symm,if_pos rfl]; exact r1
        · rw [e2,if_pos rfl,if_neg hab.symm,if_pos rfl]; exact r2
      rw [hx1] at fin
      rw [hy1] at fin
      have dt : C.c a * C'.c b + C.c b * C'.c a = 0 := by
        rcases ua with p | p <;> rcases ub with q | q <;> rcases ua' with p' | p' <;>
          rcases ub' with q' | q' <;> rw [p,q,p',q'] at hd ⊢ <;> revert hd <;> decide
      have sq : (C.c a * C'.c b)^2 = 1 := by
        rcases ua with p | p <;> rcases ub' with q | q <;> rw [p,q] <;> norm_num
      generalize C.c a = p at *
      generalize C.c b = q at *
      generalize C'.c a = p' at *
      generalize C'.c b = q' at *
      exact fin (2*((-x*q'+y*q)*(p*q'))) (2*((-y*p+x*p')*(p*q'))) (dvd_mul_right _ _) (dvd_mul_right _ _)
        (by linear_combination (-4*x)*sq + 2*x*(p*q')*dt) (by linear_combination (-4*y)*sq + 2*y*(p*q')*dt)
    · exact absurd ⟨oa,ob⟩ no
  · rcases k2 with ⟨oa,ob,_⟩ | ⟨_,s2⟩
    · exact absurd ⟨oa,ob⟩ no
    · exfalso
      refine hd ?_
      rw [← s2] at s1
      rcases ua with p | p <;> rcases ub with q | q <;> rcases ua' with p' | p' <;> rcases ub' with q' | q' <;>
        rw [p,q,p',q'] at s1 ⊢ <;> norm_num at s1 ⊢

/-! ## 3. La región -/

section Region
variable {fam} {cr : List (V × V)} {su : List V} {ma : List (Cara V)} {en : I → V × V}
variable {peso : ℕ → (V → ℤ) → ℝ} {n : ℕ} {x : V → ℤ}

theorem al_rangoIff (F : Fam) (v : V) (n : ℕ) (x : V → ℤ) :
    (∀ C ∈ rangoCaras F v, 0 ≤ C.en n x) ↔ x v ∈ lineasFis n F := by
  cases F <;>
  · simp only [rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Cara.en,
      afin,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,lineasFis,mem_Ico,mem_Ioo]
    generalize x v = y
    omega

/-- La región: los cruces de `cr` caen en el tablero y las etiquetas de `su` son líneas suyas. -/
theorem al_dentro : (al_red fam cr su ma).dentro n x ↔
    (∀ p ∈ cr, (al_cruce (al_raya fam p.1,al_raya fam p.2)).dentro n x) ∧
      ∀ v ∈ su, x v ∈ lineasFis n (fam v) := by
  unfold Red.dentro al_red
  simp only [List.forall_mem_append,List.forall_mem_flatMap,al_rangoIff]
  constructor
  · exact fun a => ⟨fun p hp => ⟨a.1.1 p hp,a.2 p hp⟩,a.1.2⟩
  · exact fun a => ⟨⟨fun p hp => (a.1 p hp).1,a.2⟩,fun p hp => (a.1 p hp).2⟩

/-- Si el cruce cae en el tablero, las dos etiquetas son líneas del tablero. -/
theorem al_rangoCruce {a b : V} (h : fam a ≠ fam b)
    (hd : (al_cruce (al_raya fam a,al_raya fam b)).dentro n x) :
    x a ∈ lineasFis n (fam a) ∧ x b ∈ lineasFis n (fam b) := by
  unfold al_cruce al_raya at hd
  dsimp only at hd
  cases k : cruza (fam a) (fam b) with
  | none => exact absurd (cruzaNada.mp k) h
  | some q =>
    obtain ⟨m,s⟩ := q
    rw [k] at hd
    obtain ⟨h1,h2⟩ := (co_redCruceDentro k _ [] n x).mp hd
    rw [dentroCasilla] at h2
    have e (t : Bool) := (co_parteVale h1 t).trans (co_formasVale s (co_cruzaCero k) _ n x t)
    have r := (cruzaPunto k n _ _ _).mpr ⟨e false,e true⟩
    simp only [if_true,Bool.false_eq_true,if_false,al_val] at r
    rw [r.1,r.2]
    generalize co_parte m _ x false = i at h2 ⊢
    generalize co_parte m _ x true = j at h2 ⊢
    have t (F : Fam) : idx F i j ∈ lineasFis n F := by
      cases F <;> simp only [lineasFis,idx,mem_Ico,mem_Ioo] <;> omega
    exact ⟨t _,t _⟩

theorem al_rango (hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2) (hcu : ∀ v, v ∈ su ∨ ∃ p ∈ cr, v = p.1 ∨ v = p.2)
    (h : (al_red fam cr su ma).dentro n x) (v : V) : x v ∈ lineasFis n (fam v) := by
  obtain ⟨h1,h2⟩ := al_dentro.mp h
  rcases hcu v with k | ⟨p,hp,k⟩
  · exact h2 v k
  · have := al_rangoCruce (hcr p hp) (h1 p hp)
    rcases k with rfl | rfl
    · exact this.1
    · exact this.2

/-- Fuera de la casilla el cruce es cero. -/
theorem al_cruceFuera {a b : V} (T : ∀ n, Fin n → Fin n → ℝ) (hn : 0 < n)
    (hd : ¬ (al_cruce (al_raya fam a,al_raya fam b)).dentro n x) :
    cruceM T n (fam a,x a) (fam b,x b) = 0 := by
  unfold al_cruce al_raya at hd
  dsimp only at hd
  cases k : cruza (fam a) (fam b) with
  | none => rw [cruzaNada.mp k]; exact co_cruceMisma _ _ _
  | some q =>
    obtain ⟨m,s⟩ := q
    rw [k] at hd
    have := co_cruceFuera (T := T) k hn (fun b' => if b' then Pi.single b 1 else Pi.single a 1) [] x hd
    simpa only [if_true,Bool.false_eq_true,if_false,al_val] using this

/-! ## 4. Bien formado y móvil -/

theorem al_paso (a b : ℤ) (v : V) : (al_armazon fam cr su ma en peso).bloque a b v = sigue (fam v) a b :=
  al_bloque (fam v) a b

theorem al_par {s : V → ℤ} (hs : ∀ v, (2:ℤ) ∣ s v) (v : V) : (al_raya fam v).par s := fun _ => by
  change (2:ℤ) ∣ co_val (Pi.single v 1) s
  rw [al_val]; exact hs v

/-- Todo desplazamiento par es lícito. -/
theorem al_licito {s : V → ℤ} (hs : ∀ v, (2:ℤ) ∣ s v) : (al_red fam cr su ma).licito s := by
  intro π hπ
  obtain ⟨p,_,hπ⟩ := List.mem_flatMap.mp hπ
  unfold al_cruce at hπ
  cases k : cruza (al_raya fam p.1).fam (al_raya fam p.2).fam with
  | none => rw [k] at hπ; exact absurd hπ List.not_mem_nil
  | some q =>
    obtain ⟨m,s'⟩ := q
    rw [k] at hπ
    unfold co_redCruce at hπ
    dsimp only at hπ
    by_cases hm : m = 0
    · rw [if_pos hm] at hπ; exact absurd hπ List.not_mem_nil
    · rw [if_neg hm] at hπ
      rw [List.mem_singleton.mp hπ]
      have e : ∑ v, ((al_raya fam p.1).c v + (al_raya fam p.2).c v) * s v = s p.1 + s p.2 := by
        simp only [add_mul,sum_add_distrib]
        exact congrArg₂ _ (al_val p.1 s) (al_val p.2 s)
      change (2:ℤ) ∣ ∑ v, ((al_raya fam p.1).c v + (al_raya fam p.2).c v) * s v
      rw [e]; exact dvd_add (hs _) (hs _)

theorem al_sigueDos (F : Fam) {a b : ℤ} (ha : a ∈ ({0,2} : Set ℤ)) (hb : b ∈ ({0,2} : Set ℤ)) :
    (2:ℤ) ∣ sigue F a b := by
  have a' : (2:ℤ) ∣ a := by rcases ha with rfl | rfl <;> norm_num
  have b' : (2:ℤ) ∣ b := by rcases hb with rfl | rfl <;> norm_num
  cases F
  · exact a'
  · exact b'
  · exact dvd_sub a' b'
  · exact dvd_add a' b'

theorem al_bloqueRango (v : V) {z : ℤ → ℤ → V → ℤ} (hz : ∀ a b, z a b v = sigue (fam v) a b) :
    (∀ C ∈ rangoCaras (fam v) v, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (z a b) = 0) ∧
    ∀ W ∈ rangoMuros (fam v) v,
      (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), W.sube (z a b) = 0) ∧ W.c ≠ 0 := by
  have e (k a₀ b₀ a b : ℤ) : (⟨Pi.single v k,a₀,b₀⟩ : Cara V).sube (z a b) = k * sigue (fam v) a b + 2*a₀ := by
    unfold Cara.sube
    simp only [Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,hz]
  have nn : (Pi.single v 1 : V → ℤ) ≠ 0 := fun k => by have := congrFun k v; simp at this
  constructor
  · intro C hC
    generalize fam v = F at hC e
    cases F <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;>
      rcases hC with rfl | rfl
    · exact ⟨0,by simp,0,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨2,by simp,0,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨0,by simp,0,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨0,by simp,2,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨0,by simp,2,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨2,by simp,0,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨0,by simp,0,by simp,by rw [e]; simp [sigue]⟩
    · exact ⟨2,by simp,2,by simp,by rw [e]; simp [sigue]⟩
  · intro W hW
    generalize fam v = F at hW e
    cases F <;> simp only [rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW <;>
      rcases hW with rfl | rfl | rfl
    · exact ⟨⟨0,by simp,0,by simp,by rw [e]; simp [sigue]⟩,nn⟩
    · exact ⟨⟨2,by simp,0,by simp,by rw [e]; simp [sigue]⟩,nn⟩
    · exact ⟨⟨0,by simp,2,by simp,by rw [e]; simp [sigue]⟩,nn⟩
    · exact ⟨⟨2,by simp,0,by simp,by rw [e]; simp [sigue]⟩,nn⟩
    · exact ⟨⟨0,by simp,0,by simp,by rw [e]; simp [sigue]⟩,nn⟩
    · exact ⟨⟨2,by simp,2,by simp,by rw [e]; simp [sigue]⟩,nn⟩

theorem al_bien (hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2) (hcu : ∀ v, v ∈ su ∨ ∃ p ∈ cr, v = p.1 ∨ v = p.2)
    (hma : ∀ W ∈ ma, W.c ≠ 0) (hreg : Regular (al_red fam cr su ma) peso) :
    (al_armazon fam cr su ma en peso).Bien := by
  let A := al_armazon fam cr su ma en peso
  have hz (v : V) (a b : ℤ) : A.bloque a b v = sigue (fam v) a b := al_paso a b v
  have hr (v : V) (a b : ℤ) : co_val (al_raya fam v).c (A.bloque a b) = sigue (al_raya fam v).fam a b :=
    (al_val v _).trans (hz v a b)
  have hdos {a b : ℤ} (ha : a ∈ ({0,2} : Set ℤ)) (hb : b ∈ ({0,2} : Set ℤ)) (v : V) :
      (2:ℤ) ∣ A.bloque a b v := by
    rw [hz]; exact al_sigueDos _ ha hb
  refine ⟨fun n x hn hd v => ?_,hreg,fun n x _ hd i => ?_,fun i a b => ⟨hr _ a b,hr _ a b⟩,
    fun a ha b hb => al_licito (hdos ha hb),fun C hC => ?_,fun W hW => ?_,fun W hW => ?_,fun i => ?_⟩
  · have := mem_Icc.mp (cajaLinea hn _ (al_rango hcr hcu hd v))
    exact abs_le.mpr this
  · have := al_rango hcr hcu hd
    have t (v : V) : co_val (al_raya fam v).c x ∈ lineasFis n (al_raya fam v).fam := by
      rw [show co_val (al_raya fam v).c x = x v from al_val v x]; exact this v
    exact ⟨t _,t _⟩
  · rcases List.mem_append.mp hC with k | k
    · obtain ⟨p,_,k⟩ := List.mem_flatMap.mp k
      exact (al_cruceBloque _ A.bloque (hr p.1) (hr p.2)).1 C k
    · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp k
      exact (al_bloqueRango v (hz v)).1 C k
  · rcases List.mem_append.mp hW with k | k
    · obtain ⟨p,_,k⟩ := List.mem_flatMap.mp k
      exact ((al_cruceBloque _ A.bloque (hr p.1) (hr p.2)).2 W k).1
    · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp k
      exact ((al_bloqueRango v (hz v)).2 W k).1
  · rcases List.mem_append.mp hW with k | k
    · rcases List.mem_append.mp k with k | k
      · obtain ⟨p,_,k⟩ := List.mem_flatMap.mp k
        exact ((al_cruceBloque _ A.bloque (hr p.1) (hr p.2)).2 W k).2
      · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp k
        exact ((al_bloqueRango v (hz v)).2 W k).2
    · exact hma W k
  · by_cases h : (en i).1 = (en i).2
    · exact Or.inl (congrArg (al_raya fam) h)
    · refine Or.inr fun u w => ?_
      let s : V → ℤ := fun v => if v = (en i).1 then 2*u else if v = (en i).2 then 2*w else 0
      have hs (v : V) : (2:ℤ) ∣ s v := by simp only [s]; split_ifs <;> simp
      refine ⟨s,al_licito hs,fun j => ⟨al_par hs _,al_par hs _⟩,?_,?_⟩
      · refine (al_val _ s).trans ?_
        simp only [s,if_true]
      · refine (al_val _ s).trans ?_
        simp only [s,if_neg fun k : (en i).2 = (en i).1 => h k.symm,if_true]

theorem al_firme (hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2) : (al_armazon fam cr su ma en peso).Firme univ := by
  intro C C' hC hC' hl
  by_cases hV : ∃ a b : V, a ≠ b
  · have sim {C : Cara V} (h : (al_armazon fam cr su ma en peso).aLaVista univ C) : al_Simple fam C := by
      rcases h with h | ⟨i,_,h⟩
      · rcases List.mem_append.mp h with k | k
        · obtain ⟨p,hp,k⟩ := List.mem_flatMap.mp k
          exact al_simpleCruce fam (fun e => hcr p hp (congrArg fam e)) k
        · obtain ⟨v,_,k⟩ := List.mem_flatMap.mp k
          obtain ⟨a,b,hab⟩ := hV
          by_cases e : v = a
          · exact al_simpleRango fam (e ▸ hab) k
          · exact al_simpleRango fam e k
      · rw [al_carasCruce] at h
        refine al_simpleCruce fam (fun e => ?_) h
        change C ∈ (al_cruce (al_raya fam (en i).1,al_raya fam (en i).2)).caras at h
        unfold al_cruce at h
        rw [show cruza (al_raya fam (en i).1).fam (al_raya fam (en i).2).fam = none from
          cruzaNada.mpr (congrArg fam e)] at h
        exact absurd h List.not_mem_nil
    obtain ⟨s,h1,h2,h3⟩ := al_dosCaras fam (sim hC) (sim hC') hl
    exact ⟨s,al_licito h1,fun i => ⟨al_par h1 _,al_par h1 _⟩,h2,h3⟩
  · push_neg at hV
    obtain ⟨v,w,hl⟩ := hl
    exact absurd (by rw [hV v w]) hl

/-- La ley de los armazones, para etiquetas libres: basta que el peso sea regular. -/
theorem al_pares (h : LeyArmazon) (hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2)
    (hcu : ∀ v, v ∈ su ∨ ∃ p ∈ cr, v = p.1 ∨ v = p.2) (hma : ∀ W ∈ ma, W.c ≠ 0)
    (hreg : Regular (al_red fam cr su ma) peso) : Pares 3 (al_armazon fam cr su ma en peso).total :=
  h.1 _ (al_bien hcr hcu hma hreg) (al_firme hcr).movil

/-! ## 5. El valor, como suma en líneas -/

/-- Si el peso se anula cuando algún cruce de `cr` no cae en el tablero, el valor es la suma normalizada en
todas las líneas de cada familia. -/
theorem al_total (hn : 0 < n) (hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2)
    (hcu : ∀ v, v ∈ su ∨ ∃ p ∈ cr, v = p.1 ∨ v = p.2)
    (h0 : ∀ x : V → ℤ, ∀ p ∈ cr, ¬ (al_cruce (al_raya fam p.1,al_raya fam p.2)).dentro n x → peso n x = 0) :
    (al_armazon fam cr su ma en peso).total n = (1/(n:ℝ))^Fintype.card V *
      ∑ x ∈ Fintype.piFinset fun v => lineasFis n (fam v), peso n x * ∏ i, ((n:ℝ) *
        campoFis n (fun i j => ReinasConjunto.tablaRaiz n i j/n) (fam (en i).1,x (en i).1)
          (fam (en i).2,x (en i).2)) := by
  have r (x : V → ℤ) (h : (al_red fam cr su ma).dentro n x) := al_rango hcr hcu h
  refine (co_sumaEn (s := Fintype.piFinset fun v => lineasFis n (fam v))
    (fun x hx v => abs_le.mpr (mem_Icc.mp (cajaLinea hn _ (r x hx v)))) fun x hx =>
      Fintype.mem_piFinset.mpr (r x hx)).trans ?_
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have hx := Fintype.mem_piFinset.mp hx
  have e (i : I) : campoN n x ((al_armazon fam cr su ma en peso).enlace i) = (n:ℝ) *
      campoFis n (fun i j => ReinasConjunto.tablaRaiz n i j/n) (fam (en i).1,x (en i).1)
        (fam (en i).2,x (en i).2) := by
    change (n:ℝ) * campoFis n _ (fam (en i).1,co_val (Pi.single (en i).1 1) x)
      (fam (en i).2,co_val (Pi.single (en i).2 1) x) = _
    rw [al_val,al_val]
  change (if (al_red fam cr su ma).dentro n x then peso n x * ∏ i, _ else 0) = _
  split_ifs with h
  · exact congrArg _ (prod_congr rfl fun i _ => e i)
  · have : ∃ p ∈ cr, ¬ (al_cruce (al_raya fam p.1,al_raya fam p.2)).dentro n x := by
      by_contra k
      push_neg at k
      exact h (al_dentro.mpr ⟨k,fun v _ => hx v⟩)
    obtain ⟨p,hp,k⟩ := this
    rw [h0 x p hp k,zero_mul]

/-! ## 6. Pesos regulares -/

/-- Las mallas de una tabla, leídas en el cruce de dos etiquetas. -/
def al_mallasCruce (fam : V → Fam) (p : V × V) (L : List (Cara Bool)) : List (Cara V) :=
  match cruza (fam p.1) (fam p.2) with
  | some (m,s) => L.map (co_trae m (co_formas s fun b =>
      if b then (al_raya fam p.2).c else (al_raya fam p.1).c))
  | none => []

/-- Las de un vector de líneas, leídas en una etiqueta. -/
def al_mallasLinea (v : V) (L : List (Cara Unit)) : List (Cara V) := L.map (co_pon (Pi.single v 1))

theorem al_noNulasCruce {p : V × V} {L : List (Cara Bool)} (hL : ∀ W ∈ L, W.c ≠ 0) :
    ∀ W ∈ al_mallasCruce fam p L, W.c ≠ 0 := by
  unfold al_mallasCruce
  cases h : cruza (fam p.1) (fam p.2) with
  | none => exact fun W hW => absurd hW List.not_mem_nil
  | some q =>
    obtain ⟨m,s⟩ := q
    intro W hW z0
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hW
    have hq : ((m:ℤ)+1) ≠ 0 := by positivity
    have e (a b : ℤ) := al_subeBloque (p := (al_raya fam p.1,al_raya fam p.2)) h C
      (z := fun v => sigue (fam v) a b) (al_val p.1 _) (al_val p.2 _)
    have k (a b : ℤ) : ((m:ℤ)+1) * (C.c false * a + C.c true * b) = 0 := by
      have := e a b
      unfold Cara.sube at this
      dsimp only at this z0
      rw [z0] at this
      simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_add,co_trae] at this
      linarith
    refine hL C hC (funext fun t => ?_)
    have k1 := (mul_eq_zero.mp (k 1 0)).resolve_left hq
    have k2 := (mul_eq_zero.mp (k 0 1)).resolve_left hq
    cases t
    · simpa using k1
    · simpa using k2

theorem al_noNulasLinea {v : V} {L : List (Cara Unit)} (hL : ∀ W ∈ L, W.c ≠ 0) :
    ∀ W ∈ al_mallasLinea v L, W.c ≠ 0 := by
  intro W hW z0
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hW
  refine hL C hC (funext fun t => ?_)
  cases t
  simpa [co_pon] using congrFun z0 v

/-- El cruce de una tabla regular en una pareja de `cr` es un peso regular. -/
theorem al_cruceRegular {T : ∀ n, Fin n → Fin n → ℝ} {L : List (Cara Bool)}
    (hT : Regular (redCasilla L) (tablaZ T)) {p : V × V} (hp : p ∈ cr) (hL : al_mallasCruce fam p L ⊆ ma) :
    Regular (al_red fam cr su ma) fun n x => cruceM T n (fam p.1,x p.1) (fam p.2,x p.2) := by
  cases h : cruza (fam p.1) (fam p.2) with
  | none =>
    have e : (fun n (x : V → ℤ) => cruceM T n (fam p.1,x p.1) (fam p.2,x p.2)) = fun _ _ => 0 := by
      funext n x; rw [cruzaNada.mp h]; exact co_cruceMisma _ _ _
    rw [e]; exact regularCte _ _
  | some q =>
    obtain ⟨m,s⟩ := q
    have a := co_cruceRegular h hT fun b => if b then (al_raya fam p.2).c else (al_raya fam p.1).c
    have r : al_cruce (al_raya fam p.1,al_raya fam p.2) =
        co_redCruce m s (fun b => if b then (al_raya fam p.2).c else (al_raya fam p.1).c) [] := by
      unfold al_cruce
      rw [show cruza (al_raya fam p.1).fam (al_raya fam p.2).fam = some (m,s) from h]
    have sub {X : Type} (f : V × V → List X) : f p ⊆ cr.flatMap f := fun c hc => List.mem_flatMap.mpr ⟨p,hp,hc⟩
    refine (a.co_sube (R' := al_red fam cr su ma) ?_ ?_ ?_ ?_).co_igual (N := 0) fun n _ _ x _ => ?_
    · refine List.Subset.trans ?_ (List.subset_append_left _ _)
      refine List.Subset.trans ?_ (sub fun p => (al_cruce (al_raya fam p.1,al_raya fam p.2)).caras)
      dsimp only; rw [r]; exact List.Subset.refl _
    · refine List.Subset.trans ?_ (sub fun p => (al_cruce (al_raya fam p.1,al_raya fam p.2)).pares)
      dsimp only; rw [r]; exact List.Subset.refl _
    · refine List.Subset.trans ?_ (List.subset_append_left _ _)
      refine List.Subset.trans ?_ (sub fun p => (al_cruce (al_raya fam p.1,al_raya fam p.2)).muros)
      dsimp only; rw [r]; exact List.Subset.refl _
    · unfold al_mallasCruce at hL
      rw [h] at hL
      exact hL
    · simp only [if_true,Bool.false_eq_true,if_false,al_raya,al_val]

/-- Un peso de línea regular, leído en una etiqueta, es un peso regular. -/
theorem al_lineaRegular (hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2) (hcu : ∀ v, v ∈ su ∨ ∃ p ∈ cr, v = p.1 ∨ v = p.2)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : V} {L : List (Cara Unit)} {g : ℕ → (Unit → ℤ) → E}
    (hg : Regular (redLinea (fam v) L) g) (hL : al_mallasLinea v L ⊆ ma) :
    Regular (al_red fam cr su ma) fun n x => g n fun _ => x v := by
  have e (x : V → ℤ) : lleva (fun _ : Unit => (Pi.single v 1 : V → ℤ)) x = fun _ => x v :=
    funext fun _ => al_val v x
  have k (C : Cara Unit) : C.trae (fun _ : Unit => (Pi.single v 1 : V → ℤ)) = co_pon (Pi.single v 1) C :=
    co_ponTrae _ C
  have a := hg.trae (R' := al_red fam cr su ma) (fun _ => Pi.single v 1) (fun n x hx => ?_)
    (fun s _ => by intro π hπ; cases hπ) (fun C hC => ?_) fun C hC => ?_
  · simpa only [e] using a
  · rw [e]; exact (dentroLinea _ _ _ _).mpr (al_rango hcr hcu hx v)
  · rw [k]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,Finset.mem_toList.mpr (mem_univ v),?_⟩)
    change C ∈ rangoMuros (fam v) () at hC
    generalize fam v = F at hC ⊢
    cases F <;> simp only [rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hC ⊢ <;>
      rcases hC with rfl | rfl | rfl <;> simp [co_pon]
  · rw [k]; exact hL (List.mem_map.mpr ⟨C,hC,rfl⟩)

end Region

end
end ReinasTercero
#print axioms ReinasTercero.al_pares
#print axioms ReinasTercero.al_total
#print axioms ReinasTercero.al_cruceRegular
#print axioms ReinasTercero.al_lineaRegular
