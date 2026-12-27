import ReinasTercero.ArmazonCelda

/-! # Armazones, 3: definiciones para añadir un hilo a una suma

`ar_Inv` son las condiciones de una suma con varios enlaces pendientes, y `ar_Buen`, lo que se pide a un hilo
para añadirlo entre los dos extremos del primero. Que las condiciones se conservan está en `ArmazonAnade`, y el
valor de la suma nueva, en `ArmazonValor`. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-! ## 1. Hilos que se pueden añadir -/

/-- Lo que se pide a un hilo para añadirlo. Es menos que `Hilo.Suelto`: dos caras se pueden dejar quietas sólo
para algunos extremos pares, con tal de que dejen de ser libres cuando los dos extremos son la misma raya. -/
structure ar_Buen {F G : Fam} (h : Hilo F G) : Prop where
  caja : ∀ n x, 0 < n → h.redT.dentro n x → EnCaja h.radio n x
  regular : Regular h.redT h.peso
  mueve : ∀ U ∈ h.red.muros ++ h.red.mallas, ∃ a b : ℤ, co_val U.c (h.global a b) ≠ 0
  quieto : ∀ s : Bool ⊕ h.Y → ℤ, (∀ y, s (.inr y) = 0) → (Oblicua F → (2:ℤ) ∣ s (.inl false)) →
    (Oblicua G → (2:ℤ) ∣ s (.inl true)) → h.red.licito s
  una : ∀ C ∈ h.red.caras, ∀ u v, ∃ s, h.Con s u v ∧ C.sube s = 0
  dos : ∀ C ∈ h.red.caras, ∀ C' ∈ h.red.caras, Libres C C' →
    (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (h.global a b) = 0 ∧ C'.sube (h.global a b) = 0) ∨
    (∃ s, h.Con s 0 0 ∧ C.sube s = 0 ∧ C'.sube s = 0) ∨
    (∃ u v s, h.Con s u v ∧ C.sube s = 0 ∧ C'.sube s = 0) ∧
      (F = G → ∀ {W : Type} [Fintype W] (σ : Bool ⊕ h.Y → W → ℤ), σ (.inl false) = σ (.inl true) →
        ¬ Libres (C.trae σ) (C'.trae σ))
  muro : ∀ U ∈ h.red.muros, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), U.sube (h.global a b) = 0

theorem ar_buenSuelto {F G : Fam} {h : Hilo F G} (hb : h.Bien) (hs : h.Suelto) (ht : h.Transversal) :
    ar_Buen h := by
  obtain ⟨b1,_,b3⟩ := hb
  obtain ⟨s0,s1,s2,s3⟩ := hs
  refine ⟨b1,b3,ht,s0,s1,fun C hC C' hC' l => ?_,fun U hU => ?_⟩
  · rcases s2 C hC C' hC' l with ⟨a,ha,b,hb,_,h1,h2⟩ | k
    · exact Or.inl ⟨a,ha,b,hb,h1,h2⟩
    · exact Or.inr (Or.inl (k 0 0))
  · obtain ⟨a,ha,b,hb,_,h1⟩ := s3 U hU
    exact ⟨a,ha,b,hb,h1⟩

/-! ## 2. Las condiciones de una suma con enlaces pendientes -/

/-- R, K y g son la red, el radio y el peso; P, los enlaces pendientes; B a b, el paso en que todas las casillas
suben (a, b). -/
structure ar_Inv (R : Red V) (K : ℕ) (g : ℕ → (V → ℤ) → ℝ) (P : List (Raya V × Raya V))
    (B : ℤ → ℤ → V → ℤ) : Prop where
  caja : ∀ n x, 0 < n → R.dentro n x → EnCaja K n x
  regular : Regular R g
  noNulos : ∀ U ∈ R.muros ++ R.mallas, U.c ≠ 0
  rango : ∀ n x, 0 < n → R.dentro n x → ∀ p ∈ P,
    co_val p.1.c x ∈ lineasFis n p.1.fam ∧ co_val p.2.c x ∈ lineasFis n p.2.fam
  rayas : ∀ p ∈ P, ∀ a b, co_val p.1.c (B a b) = sigue p.1.fam a b ∧ co_val p.2.c (B a b) = sigue p.2.fam a b
  licito : ∀ a ∈ ({0,2} : Set ℤ), ∀ b ∈ ({0,2} : Set ℤ), R.licito (B a b)
  una : ∀ C ∈ R.caras ++ R.muros, ∃ s, R.licito s ∧
    (∀ p ∈ P, (2:ℤ) ∣ co_val p.1.c s ∧ (2:ℤ) ∣ co_val p.2.c s) ∧ C.sube s = 0
  dos : ∀ C ∈ R.caras, ∀ C' ∈ R.caras, Libres C C' → ∃ s, R.licito s ∧ (∀ p ∈ P, p.1.par s ∧ p.2.par s) ∧
    C.sube s = 0 ∧ C'.sube s = 0
  extremos : ∀ p ∈ P, p.1 = p.2 ∨ ∀ u v, ∃ s, R.licito s ∧ (∀ q ∈ P, q.1.par s ∧ q.2.par s) ∧
    co_val p.1.c s = 2*u ∧ co_val p.2.c s = 2*v

/-! ## 3. Las etiquetas nuevas -/

section Nuevo
variable {Y : Type} [Fintype Y]

/-- Las etiquetas viejas, entre las viejas y las del hilo. -/
def ar_vieja (Y : Type) (v : V) : V ⊕ Y → ℤ := Sum.elim (Pi.single v 1) 0

/-- Las etiquetas del hilo: los dos extremos son las dos rayas. -/
def ar_nueva (p : Raya V × Raya V) (Y : Type) : Bool ⊕ Y → V ⊕ Y → ℤ
  | .inl b => Sum.elim (if b then p.2.c else p.1.c) 0
  | .inr y => Sum.elim 0 (Pi.single y 1)

/-- Una raya vieja. -/
def ar_raya (Y : Type) (r : Raya V) : Raya (V ⊕ Y) := ⟨r.fam,fun w => ∑ v, r.c v * ar_vieja Y v w⟩

theorem ar_llevaVieja (w : V ⊕ Y → ℤ) : lleva (ar_vieja Y) w = fun v => w (.inl v) := by
  funext v; simp [lleva,ar_vieja,Fintype.sum_sum_type,Pi.single_apply]

theorem ar_llevaNueva (p : Raya V × Raya V) (w : V ⊕ Y → ℤ) : lleva (ar_nueva p Y) w =
    Sum.elim (fun b => if b then co_val p.2.c (fun v => w (.inl v)) else co_val p.1.c fun v => w (.inl v))
      fun y => w (.inr y) := by
  funext v
  rcases v with b | y
  · cases b <;> simp [lleva,ar_nueva,Fintype.sum_sum_type,co_val]
  · simp [lleva,ar_nueva,Fintype.sum_sum_type,Pi.single_apply]

theorem ar_rayaVal (r : Raya V) (w : V ⊕ Y → ℤ) :
    co_val (ar_raya Y r).c w = co_val r.c (lleva (ar_vieja Y) w) := ar_valTrae _ _ _

/-- Un paso viejo y uno del hilo que coinciden en los extremos se juntan en uno. -/
theorem ar_junta {p : Raya V × Raya V} {x : V → ℤ} {t : Bool ⊕ Y → ℤ} (h1 : t (.inl false) = co_val p.1.c x)
    (h2 : t (.inl true) = co_val p.2.c x) :
    lleva (ar_vieja Y) (Sum.elim x fun y => t (.inr y)) = x ∧
      lleva (ar_nueva p Y) (Sum.elim x fun y => t (.inr y)) = t := by
  rw [ar_llevaVieja,ar_llevaNueva]
  refine ⟨rfl,funext fun v => ?_⟩
  rcases v with b | y
  · cases b
    · exact h1.symm
    · exact h2.symm
  · rfl

end Nuevo

/-- La red con un hilo más entre las rayas p. -/
def ar_red (R : Red V) (p : Raya V × Raya V) (h : Hilo p.1.fam p.2.fam) : Red (V ⊕ h.Y) :=
  ar_une (ar_trae (ar_vieja h.Y) R) [ar_trae (ar_nueva p h.Y) h.red]

/-- El peso con un hilo más. -/
def ar_peso (g : ℕ → (V → ℤ) → ℝ) (p : Raya V × Raya V) (h : Hilo p.1.fam p.2.fam) (n : ℕ)
    (w : V ⊕ h.Y → ℤ) : ℝ := g n (lleva (ar_vieja h.Y) w) * h.peso n (lleva (ar_nueva p h.Y) w)

variable {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ} {p : Raya V × Raya V} {P : List (Raya V × Raya V)}
variable {B : ℤ → ℤ → V → ℤ} {h : Hilo p.1.fam p.2.fam}

theorem ar_redDentro (n : ℕ) (w : V ⊕ h.Y → ℤ) : (ar_red R p h).dentro n w ↔
    R.dentro n (lleva (ar_vieja h.Y) w) ∧ h.red.dentro n (lleva (ar_nueva p h.Y) w) := by
  simp only [ar_red,ar_uneDentro,ar_traeDentro,List.mem_singleton,forall_eq]

theorem ar_redLicito (w : V ⊕ h.Y → ℤ) : (ar_red R p h).licito w ↔
    R.licito (lleva (ar_vieja h.Y) w) ∧ h.red.licito (lleva (ar_nueva p h.Y) w) := by
  simp only [ar_red,ar_uneLicito,ar_traeLicito,List.mem_singleton,forall_eq]

/-- La región del hilo con sus extremos en el tablero. -/
theorem ar_redTDentro {F G : Fam} (h : Hilo F G) (n : ℕ) (z : Bool ⊕ h.Y → ℤ) : h.redT.dentro n z ↔
    h.red.dentro n z ∧ z (.inl false) ∈ lineasFis n F ∧ z (.inl true) ∈ lineasFis n G := by
  unfold Hilo.redT Red.dentro
  simp only [List.forall_mem_append,ar_rango]
  tauto

theorem ar_sigueDos (F : Fam) {a b : ℤ} (ha : a ∈ ({0,2} : Set ℤ)) (hb : b ∈ ({0,2} : Set ℤ)) :
    (2:ℤ) ∣ sigue F a b := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases F <;> simp [sigue]

theorem ar_dosPar {a : ℤ} (ha : a ∈ ({0,2} : Set ℤ)) : (2:ℤ) ∣ a := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> norm_num

/-- El paso en bloque de un hilo es lícito si sube 0 o 2. -/
theorem ar_globalLicito {F G : Fam} (h : Hilo F G) {a b : ℤ} (ha : a ∈ ({0,2} : Set ℤ))
    (hb : b ∈ ({0,2} : Set ℤ)) : h.red.licito (h.global a b) := by
  refine ar_todoPar _ fun v => ?_
  rcases v with (_ | _) | y
  · exact ar_sigueDos F ha hb
  · exact ar_sigueDos G ha hb
  · exact dvd_add ((ar_dosPar ha).mul_right _) ((ar_dosPar hb).mul_right _)

end
end ReinasTercero
