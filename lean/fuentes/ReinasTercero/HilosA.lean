import ReinasTercero.ArmazonMeta

/-! # Hilos, parte A: redes llevadas a otras etiquetas y la composición de dos hilos

Un hilo se compone con otro por la línea que comparten: sus etiquetas interiores son las de los dos y la línea
intermedia, y su núcleo es el producto normalizado. Aquí van las definiciones y la lectura de las redes. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. Una red llevada a otras etiquetas por una función -/

section Lleva
variable {V W : Type} [Fintype V] [Fintype W]

/-- La forma que lee la etiqueta ι v. -/
def hi_sg (ι : V → W) (v : V) (w : W) : ℤ := if w = ι v then 1 else 0

theorem hi_sgLleva (ι : V → W) (y : W → ℤ) : lleva (hi_sg ι) y = fun v => y (ι v) := by
  funext v; simp [lleva,hi_sg]

/-- Una cara leída en otras etiquetas. -/
def hi_cara (ι : V → W) (C : Cara V) : Cara W := C.trae (hi_sg ι)

theorem hi_caraEn (ι : V → W) (C : Cara V) (n : ℕ) (y : W → ℤ) :
    (hi_cara ι C).en n y = C.en n fun v => y (ι v) := by
  rw [hi_cara,Cara.traeEn,hi_sgLleva]

theorem hi_caraSube (ι : V → W) (C : Cara V) (s : W → ℤ) :
    (hi_cara ι C).sube s = C.sube fun v => s (ι v) := by
  rw [hi_cara,Cara.traeSube,hi_sgLleva]

theorem hi_caraVal (ι : V → W) (C : Cara V) (s : W → ℤ) :
    co_val (hi_cara ι C).c s = co_val C.c fun v => s (ι v) := by
  have h := traeSuma (hi_sg ι) C.c s
  rw [hi_sgLleva] at h
  exact h

/-- Dos caras proporcionales lo siguen siendo en otras etiquetas. -/
theorem hi_libres (σ : V → W → ℤ) {C D : Cara V} {C' D' : Cara W} (hC : C'.c = fun w => ∑ v, C.c v * σ v w)
    (hD : D'.c = fun w => ∑ v, D.c v * σ v w) (h : Libres C' D') : Libres C D := by
  by_contra k
  obtain ⟨p,q,h⟩ := h
  have k (v w : V) : C.c v * D.c w = C.c w * D.c v := by
    by_contra a; exact k ⟨v,w,a⟩
  refine h ?_
  rw [hC,hD]
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  linear_combination (σ w p * σ v q) * k w v

/-- Una red leída en otras etiquetas. -/
def hi_red (ι : V → W) (R : Red V) : Red W :=
  ⟨R.caras.map (hi_cara ι),R.pares.map fun π => (fun w => ∑ v, π.1 v * hi_sg ι v w,π.2),
    R.muros.map (hi_cara ι),R.mallas.map (hi_cara ι)⟩

theorem hi_parVal (ι : V → W) (π : V → ℤ) (y : W → ℤ) :
    ∑ w, (∑ v, π v * hi_sg ι v w) * y w = ∑ v, π v * y (ι v) := by
  rw [traeSuma (hi_sg ι) π y,hi_sgLleva]

theorem hi_redDentro (ι : V → W) (R : Red V) (n : ℕ) (y : W → ℤ) :
    (hi_red ι R).dentro n y ↔ R.dentro n fun v => y (ι v) := by
  unfold Red.dentro hi_red
  simp only [List.forall_mem_map,hi_caraEn,hi_parVal]

theorem hi_redLicito (ι : V → W) (R : Red V) (s : W → ℤ) :
    (hi_red ι R).licito s ↔ R.licito fun v => s (ι v) := by
  unfold Red.licito hi_red
  simp only [List.forall_mem_map,hi_parVal]

/-- Un peso regular leído en otras etiquetas, si la región nueva va a la vieja. -/
theorem hi_lee {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : V → W) {R : Red V} {R' : Red W}
    {f : ℕ → (V → ℤ) → E} (h : Regular R f) (hd : ∀ n y, R'.dentro n y → R.dentro n fun v => y (ι v))
    (hl : ∀ s, R'.licito s → R.licito fun v => s (ι v)) (hm : ∀ C ∈ R.muros, hi_cara ι C ∈ R'.muros)
    (hk : ∀ C ∈ R.mallas, hi_cara ι C ∈ R'.mallas) : Regular R' fun n y => f n fun v => y (ι v) := by
  have a := h.trae (R' := R') (hi_sg ι) (fun n y hy => by rw [hi_sgLleva]; exact hd n y hy)
    (fun s hs => by rw [hi_sgLleva]; exact hl s hs) hm hk
  simpa only [hi_sgLleva] using a

/-- El mismo peso en otra red con las mismas etiquetas, si la región nueva cabe en la vieja. -/
theorem hi_cambia {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R R' : Red V} {f : ℕ → (V → ℤ) → E}
    (h : Regular R f) (hd : ∀ n y, R'.dentro n y → R.dentro n y) (hl : ∀ s, R'.licito s → R.licito s)
    (hm : R.muros ⊆ R'.muros) (hk : R.mallas ⊆ R'.mallas) : Regular R' f := by
  have k (C : Cara V) : hi_cara (fun v => v) C = C := by
    cases C; simp [hi_cara,Cara.trae,hi_sg]
  exact hi_lee (fun v => v) h hd hl (fun C hC => by rw [k]; exact hm hC) fun C hC => by rw [k]; exact hk hC

/-- La unión de dos redes con las mismas etiquetas. -/
def hi_une (R R' : Red W) : Red W :=
  ⟨R.caras ++ R'.caras,R.pares ++ R'.pares,R.muros ++ R'.muros,R.mallas ++ R'.mallas⟩

theorem hi_uneDentro {R R' : Red W} {n : ℕ} {y : W → ℤ} :
    (hi_une R R').dentro n y ↔ R.dentro n y ∧ R'.dentro n y := by
  unfold Red.dentro hi_une
  simp only [List.forall_mem_append]
  tauto

theorem hi_uneLicito {R R' : Red W} {s : W → ℤ} : (hi_une R R').licito s ↔ R.licito s ∧ R'.licito s := by
  unfold Red.licito hi_une
  simp only [List.forall_mem_append]

end Lleva

/-! ## 2. El rango de una etiqueta -/

section Rango
variable {V W : Type} [Fintype V] [Fintype W]

/-- Las caras del rango de v dicen que es una línea de la familia F. -/
theorem hi_rango (F : Fam) (v : V) (n : ℕ) (x : V → ℤ) :
    (∀ C ∈ rangoCaras F v, 0 ≤ C.en n x) ↔ x v ∈ lineasFis n F := by
  have e (a b k : ℤ) : (⟨Pi.single v k,a,b⟩ : Cara V).en n x = k * x v + a*n + b := by
    simp [Cara.en,afin,Pi.single_apply]
  cases F <;> simp only [rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,e,
    lineasFis,mem_Ico,mem_Ioo] <;> constructor <;> intro h <;> omega

theorem hi_rangoCara (ι : V → W) (F : Fam) (v : V) : (rangoCaras F v).map (hi_cara ι) = rangoCaras F (ι v) := by
  have e (k a b : ℤ) : hi_cara ι (⟨Pi.single v k,a,b⟩ : Cara V) = ⟨Pi.single (ι v) k,a,b⟩ := by
    unfold hi_cara Cara.trae
    congr 1
    funext w
    rw [sum_eq_single v (fun u _ hu => by simp [Pi.single_apply,hu]) fun h => absurd (mem_univ v) h]
    simp [hi_sg,Pi.single_apply]
  cases F <;> simp only [rangoCaras,List.map_cons,List.map_nil,e]

/-- Cada cara del rango se deja quieta con un paso par de la etiqueta. -/
theorem hi_rangoFija {F : Fam} {v : V} {C : Cara V} (hC : C ∈ rangoCaras F v) :
    ∃ w : ℤ, ∀ s : V → ℤ, s v = 2*w → C.sube s = 0 := by
  have e (a b k : ℤ) (s : V → ℤ) : (⟨Pi.single v k,a,b⟩ : Cara V).sube s = k * s v + 2*a := by
    simp [Cara.sube,Pi.single_apply]
  cases F <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;> rcases hC with rfl | rfl
  · exact ⟨0,fun s h => by rw [e,h]; ring⟩
  · exact ⟨1,fun s h => by rw [e,h]; ring⟩
  · exact ⟨0,fun s h => by rw [e,h]; ring⟩
  · exact ⟨1,fun s h => by rw [e,h]; ring⟩
  · exact ⟨-1,fun s h => by rw [e,h]; ring⟩
  · exact ⟨1,fun s h => by rw [e,h]; ring⟩
  · exact ⟨0,fun s h => by rw [e,h]; ring⟩
  · exact ⟨2,fun s h => by rw [e,h]; ring⟩

/-- Dos caras del rango de una etiqueta son proporcionales. -/
theorem hi_rangoSola {F : Fam} {v : V} {C C' : Cara V} (hC : C ∈ rangoCaras F v) (hC' : C' ∈ rangoCaras F v) :
    ¬ Libres C C' := by
  have e {C : Cara V} (hC : C ∈ rangoCaras F v) : ∃ k, C.c = Pi.single v k := by
    cases F <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;>
      rcases hC with rfl | rfl <;> exact ⟨_,rfl⟩
  obtain ⟨k,h⟩ := e hC
  obtain ⟨k',h'⟩ := e hC'
  rintro ⟨p,q,a⟩
  refine a ?_
  rw [h,h']
  simp only [Pi.single_apply]
  split_ifs <;> ring

theorem hi_lineaPos {F : Fam} {n : ℕ} {v : ℤ} (h : v ∈ lineasFis n F) : 0 < n := by
  cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at h <;> omega

theorem hi_siguePar (F : Fam) {a b : ℤ} (ha : a ∈ ({0,2} : Set ℤ)) (hb : b ∈ ({0,2} : Set ℤ)) :
    (2:ℤ) ∣ sigue F a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases F <;> norm_num [sigue]

end Rango

/-! ## 3. La composición -/

section Compone
variable {F G H : Fam}

/-- La región de un hilo con el rango de sus dos extremos. -/
theorem hi_redTDentro (h : Hilo F G) (n : ℕ) (x : Bool ⊕ h.Y → ℤ) : h.redT.dentro n x ↔
    h.red.dentro n x ∧ x (.inl false) ∈ lineasFis n F ∧ x (.inl true) ∈ lineasFis n G := by
  have a := hi_rango F (.inl false : Bool ⊕ h.Y) n x
  have b := hi_rango G (.inl true : Bool ⊕ h.Y) n x
  rw [← a,← b]
  unfold Red.dentro Hilo.redT
  simp only [List.forall_mem_append]
  tauto

variable (A : Hilo F H) (B : Hilo H G)

/-- Las etiquetas del primer hilo en la composición: su segundo extremo es la línea intermedia. -/
def hi_iA : Bool ⊕ A.Y → Bool ⊕ Option (A.Y ⊕ B.Y)
  | .inl false => .inl false
  | .inl true => .inr none
  | .inr y => .inr (some (.inl y))

/-- Las del segundo: su primer extremo es la línea intermedia. -/
def hi_iB : Bool ⊕ B.Y → Bool ⊕ Option (A.Y ⊕ B.Y)
  | .inl false => .inr none
  | .inl true => .inl true
  | .inr y => .inr (some (.inr y))

/-- El rango de la línea intermedia, si se pide. -/
def hi_medio (t : Bool) : Red (Bool ⊕ Option (A.Y ⊕ B.Y)) :=
  ⟨if t then rangoCaras H (.inr none) else [],[],[],[]⟩

/-- La composición por la línea común, con su rango entre las caras si t es cierto. -/
def hi_comp (t : Bool) : Hilo F G where
  Y := Option (A.Y ⊕ B.Y)
  red := hi_une (hi_une (hi_red (hi_iA A B) A.red) (hi_red (hi_iB A B) B.red)) (hi_medio A B t)
  radio := A.radio + B.radio + 2
  peso := fun n x => A.peso n (fun v => x (hi_iA A B v)) * B.peso n fun v => x (hi_iB A B v)
  fila := fun o => match o with
    | none => sigue H 1 0
    | some (.inl y) => A.fila y
    | some (.inr y) => B.fila y
  columna := fun o => match o with
    | none => sigue H 0 1
    | some (.inl y) => A.columna y
    | some (.inr y) => B.columna y

variable {A B} {t : Bool}

theorem hi_compDentro (n : ℕ) (x : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ) : (hi_comp A B t).red.dentro n x ↔
    (A.red.dentro n fun v => x (hi_iA A B v)) ∧ (B.red.dentro n fun v => x (hi_iB A B v)) ∧
      (t = true → x (.inr none) ∈ lineasFis n H) := by
  have k : (hi_medio A B t).dentro n x ↔ (t = true → x (.inr none) ∈ lineasFis n H) := by
    rw [← hi_rango H (.inr none) n x]
    unfold Red.dentro hi_medio
    cases t <;> simp
  change (hi_une (hi_une _ _) _).dentro n x ↔ _
  rw [hi_uneDentro,hi_uneDentro,hi_redDentro,hi_redDentro,k,and_assoc]

theorem hi_compLicito (s : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ) : (hi_comp A B t).red.licito s ↔
    (A.red.licito fun v => s (hi_iA A B v)) ∧ B.red.licito fun v => s (hi_iB A B v) := by
  change (hi_une (hi_une _ _) _).licito s ↔ _
  rw [hi_uneLicito,hi_uneLicito,hi_redLicito,hi_redLicito]
  exact and_iff_left fun π hπ => absurd hπ List.not_mem_nil

/-- El desplazamiento en bloque de la composición es el de cada parte. -/
theorem hi_globalA (a b : ℤ) : (fun v => (hi_comp A B t).global a b (hi_iA A B v)) = A.global a b := by
  funext v
  rcases v with (_ | _) | y
  · rfl
  · change a * sigue H 1 0 + b * sigue H 0 1 = sigue H a b
    cases H <;> simp only [sigue] <;> ring
  · rfl

theorem hi_globalB (a b : ℤ) : (fun v => (hi_comp A B t).global a b (hi_iB A B v)) = B.global a b := by
  funext v
  rcases v with (_ | _) | y
  · change a * sigue H 1 0 + b * sigue H 0 1 = sigue H a b
    cases H <;> simp only [sigue] <;> ring
  · rfl
  · rfl

/-- Dos desplazamientos que coinciden en la línea intermedia, juntos. -/
def hi_pega (s : Bool ⊕ A.Y → ℤ) (r : Bool ⊕ B.Y → ℤ) : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ
  | .inl false => s (.inl false)
  | .inl true => r (.inl true)
  | .inr none => s (.inl true)
  | .inr (some (.inl y)) => s (.inr y)
  | .inr (some (.inr y)) => r (.inr y)

theorem hi_pegaA (s : Bool ⊕ A.Y → ℤ) (r : Bool ⊕ B.Y → ℤ) : (fun v => hi_pega s r (hi_iA A B v)) = s := by
  funext v; rcases v with (_ | _) | y <;> rfl

theorem hi_pegaB {s : Bool ⊕ A.Y → ℤ} {r : Bool ⊕ B.Y → ℤ} (h : s (.inl true) = r (.inl false)) :
    (fun v => hi_pega s r (hi_iB A B v)) = r := by
  funext v; rcases v with (_ | _) | y
  · exact h
  · rfl
  · rfl

/-- Las caras de la composición: las de cada parte y, quizá, el rango de la línea intermedia. -/
theorem hi_compCaras {C : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} (hC : C ∈ (hi_comp A B t).red.caras) :
    (∃ C₀ ∈ A.red.caras, C = hi_cara (hi_iA A B) C₀) ∨ (∃ C₀ ∈ B.red.caras, C = hi_cara (hi_iB A B) C₀) ∨
      (t = true ∧ C ∈ rangoCaras H (.inr none)) := by
  change C ∈ (_ ++ _) ++ (if t then rangoCaras H (.inr none) else []) at hC
  rcases List.mem_append.mp hC with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨C₀,k,rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨C₀,k,rfl⟩
    · obtain ⟨C₀,k,rfl⟩ := List.mem_map.mp h; exact Or.inr (Or.inl ⟨C₀,k,rfl⟩)
  · refine Or.inr (Or.inr ?_)
    cases t
    · exact absurd h List.not_mem_nil
    · exact ⟨rfl,h⟩

theorem hi_compMuros {C : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} : C ∈ (hi_comp A B t).red.muros ↔
    (∃ C₀ ∈ A.red.muros, hi_cara (hi_iA A B) C₀ = C) ∨ ∃ C₀ ∈ B.red.muros, hi_cara (hi_iB A B) C₀ = C := by
  change C ∈ (_ ++ _) ++ [] ↔ _
  rw [List.append_nil,List.mem_append]
  exact or_congr List.mem_map List.mem_map

theorem hi_compMallas {C : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} : C ∈ (hi_comp A B t).red.mallas ↔
    (∃ C₀ ∈ A.red.mallas, hi_cara (hi_iA A B) C₀ = C) ∨ ∃ C₀ ∈ B.red.mallas, hi_cara (hi_iB A B) C₀ = C := by
  change C ∈ (_ ++ _) ++ [] ↔ _
  rw [List.append_nil,List.mem_append]
  exact or_congr List.mem_map List.mem_map

end Compone

end
end ReinasTercero
