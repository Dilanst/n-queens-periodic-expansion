import ReinasTercero.HilosA

/-! # Hilos, parte B: la composición conserva las condiciones

Tres niveles. *Nivel uno* (`hi_Base`): cada cara se deja quieta con el paso de un extremo dado y el del otro a
elegir, y cada pareja de caras también, o en bloque. *Nivel dos* (`hi_S1`): cada cara, con los dos extremos
dados. *Nivel tres* (`hi_S2`): también cada pareja; es lo que pide `Hilo.Suelto`. El cruce directo tiene nivel
uno. Al componer dos hilos los niveles se suman: la cara de uno se resuelve moviendo la línea intermedia, y el
interior del otro se queda quieto. Por eso M está en el nivel uno, h M M en el dos y todas las demás palabras
en el tres. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G H : Fam}

/-! ## 1. Los niveles -/

/-- Con el paso del primer extremo dado hay un desplazamiento que cumple Q. -/
def hi_Der (h : Hilo F G) (Q : (Bool ⊕ h.Y → ℤ) → Prop) : Prop := ∀ u, ∃ w s, h.Con s u w ∧ Q s

/-- Lo mismo con el del segundo. -/
def hi_Izq (h : Hilo F G) (Q : (Bool ⊕ h.Y → ℤ) → Prop) : Prop := ∀ v, ∃ w s, h.Con s w v ∧ Q s

/-- Con los dos dados. -/
def hi_Dos (h : Hilo F G) (Q : (Bool ⊕ h.Y → ℤ) → Prop) : Prop := ∀ u v, ∃ s, h.Con s u v ∧ Q s

/-- En bloque. -/
def hi_Blo (h : Hilo F G) (Q : (Bool ⊕ h.Y → ℤ) → Prop) : Prop :=
  ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), h.red.licito (h.global a b) ∧ Q (h.global a b)

/-- El desplazamiento deja quietas las dos caras. -/
def hi_Par {V : Type} [Fintype V] (C C' : Cara V) (s : V → ℤ) : Prop := C.sube s = 0 ∧ C'.sube s = 0

/-- El interior puede quedarse quieto. -/
def hi_S0 (h : Hilo F G) : Prop := ∀ s : Bool ⊕ h.Y → ℤ, (∀ y, s (.inr y) = 0) →
  (Oblicua F → (2:ℤ) ∣ s (.inl false)) → (Oblicua G → (2:ℤ) ∣ s (.inl true)) → h.red.licito s

def hi_S1 (h : Hilo F G) : Prop := ∀ C ∈ h.red.caras, hi_Dos h fun s => C.sube s = 0

def hi_S2 (h : Hilo F G) : Prop := ∀ C ∈ h.red.caras, ∀ C' ∈ h.red.caras, Libres C C' →
  hi_Blo h (hi_Par C C') ∨ hi_Dos h (hi_Par C C')

/-- El rango del segundo extremo se puede poner entre las caras. -/
def hi_RangoDer (h : Hilo F G) : Prop := ∀ C ∈ h.red.caras, ∀ C' ∈ rangoCaras G (.inl true), Libres C C' →
  hi_Blo h (hi_Par C C') ∨ hi_Der h (hi_Par C C')

def hi_RangoIzq (h : Hilo F G) : Prop := ∀ C ∈ h.red.caras, ∀ C' ∈ rangoCaras F (.inl false), Libres C C' →
  hi_Blo h (hi_Par C C') ∨ hi_Izq h (hi_Par C C')

/-- El rango del segundo extremo ya sale del del primero y de la región. -/
def hi_AcotaDer (h : Hilo F G) : Prop :=
  ∀ n x, h.red.dentro n x → x (.inl false) ∈ lineasFis n F → x (.inl true) ∈ lineasFis n G

def hi_AcotaIzq (h : Hilo F G) : Prop :=
  ∀ n x, h.red.dentro n x → x (.inl true) ∈ lineasFis n G → x (.inl false) ∈ lineasFis n F

/-- Nivel uno. -/
structure hi_Base (h : Hilo F G) : Prop where
  caja : ∀ n x, 0 < n → h.redT.dentro n x → EnCaja h.radio n x
  regular : Regular h.redT h.peso
  quieto : hi_S0 h
  bloque : ∀ a ∈ ({0,2} : Set ℤ), ∀ b ∈ ({0,2} : Set ℤ), h.red.licito (h.global a b)
  uno : ∀ C ∈ h.red.caras, hi_Der h (fun s => C.sube s = 0) ∧ hi_Izq h fun s => C.sube s = 0
  dos : ∀ C ∈ h.red.caras, ∀ C' ∈ h.red.caras, Libres C C' →
    hi_Blo h (hi_Par C C') ∨ (hi_Der h (hi_Par C C') ∧ hi_Izq h (hi_Par C C'))
  muros : ∀ W ∈ h.red.muros, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), W.sube (h.global a b) = 0
  trans : h.Transversal
  der : hi_RangoDer h ∨ hi_AcotaDer h
  izq : hi_RangoIzq h ∨ hi_AcotaIzq h

/-- Los hilos de nivel tres cumplen todo lo que pide la ley. -/
theorem hi_ley {h : Hilo F G} (b : hi_Base h) (h1 : hi_S1 h) (h2 : hi_S2 h) :
    h.Bien ∧ h.Suelto ∧ h.Transversal := by
  refine ⟨⟨b.caja,fun W hW e => ?_,b.regular⟩,⟨b.quieto,h1,h2,fun W hW => ?_⟩,b.trans⟩
  · obtain ⟨p,q,k⟩ := b.trans W hW
    exact k (by simp [co_val,e])
  · obtain ⟨p,hp,q,hq,k⟩ := b.muros W hW
    exact ⟨p,hp,q,hq,b.bloque p hp q hq,k⟩

/-! ## 2. Reglas sencillas -/

section Reglas
variable {h : Hilo F G} {Q Q' : (Bool ⊕ h.Y → ℤ) → Prop}

theorem hi_Dos.imp (a : hi_Dos h Q) (i : ∀ s, Q s → Q' s) : hi_Dos h Q' := fun u v => by
  obtain ⟨s,c,q⟩ := a u v; exact ⟨s,c,i s q⟩

theorem hi_Der.imp (a : hi_Der h Q) (i : ∀ s, Q s → Q' s) : hi_Der h Q' := fun u => by
  obtain ⟨w,s,c,q⟩ := a u; exact ⟨w,s,c,i s q⟩

theorem hi_Izq.imp (a : hi_Izq h Q) (i : ∀ s, Q s → Q' s) : hi_Izq h Q' := fun u => by
  obtain ⟨w,s,c,q⟩ := a u; exact ⟨w,s,c,i s q⟩

theorem hi_Blo.imp (a : hi_Blo h Q) (i : ∀ s, Q s → Q' s) : hi_Blo h Q' := by
  obtain ⟨p,hp,q,hq,l,r⟩ := a; exact ⟨p,hp,q,hq,l,i _ r⟩

theorem hi_Dos.der (a : hi_Dos h Q) : hi_Der h Q := fun u => ⟨0,a u 0⟩
theorem hi_Dos.izq (a : hi_Dos h Q) : hi_Izq h Q := fun v => ⟨0,a 0 v⟩

/-- Con cualquier paso par de los extremos, el interior quieto. -/
theorem hi_S0.con (a : hi_S0 h) (u v : ℤ) : ∃ s, h.Con s u v :=
  ⟨Sum.elim (fun b => if b then 2*v else 2*u) fun _ => 0,
    a _ (fun _ => rfl) (fun _ => dvd_mul_right 2 u) fun _ => dvd_mul_right 2 v,rfl,rfl⟩

/-- En el nivel dos se puede poner el rango de los extremos. -/
theorem hi_S1.rangoDer (a : hi_S1 h) : hi_RangoDer h := fun C hC C' hC' _ => by
  obtain ⟨w,hw⟩ := hi_rangoFija hC'
  refine Or.inr fun u => ?_
  obtain ⟨s,c,q⟩ := a C hC u w
  exact ⟨w,s,c,q,hw s c.2.2⟩

theorem hi_S1.rangoIzq (a : hi_S1 h) : hi_RangoIzq h := fun C hC C' hC' _ => by
  obtain ⟨w,hw⟩ := hi_rangoFija hC'
  refine Or.inr fun v => ?_
  obtain ⟨s,c,q⟩ := a C hC w v
  exact ⟨w,s,c,q,hw s c.2.1⟩

end Reglas

/-! ## 3. Desplazamientos de la composición -/

section Compone
variable {A : Hilo F H} {B : Hilo H G} {t : Bool} {Q : (Bool ⊕ A.Y → ℤ) → Prop} {Q' : (Bool ⊕ B.Y → ℤ) → Prop}

theorem hi_pegaCon {s : Bool ⊕ A.Y → ℤ} {r : Bool ⊕ B.Y → ℤ} {u w v : ℤ} (hs : A.Con s u w) (hr : B.Con r w v) :
    (hi_comp A B t).Con (hi_pega s r) u v :=
  ⟨(hi_compLicito _).mpr ⟨by rw [hi_pegaA]; exact hs.1,by rw [hi_pegaB (hs.2.2.trans hr.2.1.symm)]; exact hr.1⟩,
    hs.2.1,hr.2.2⟩

theorem hi_derA (a : hi_Der A Q) (b : hi_S0 B) :
    hi_Dos (hi_comp A B t) fun s => Q fun v => s (hi_iA A B v) := fun u v => by
  obtain ⟨w,s,c,q⟩ := a u
  obtain ⟨r,d⟩ := b.con w v
  exact ⟨hi_pega s r,hi_pegaCon c d,by beta_reduce; rw [hi_pegaA]; exact q⟩

theorem hi_izqB (a : hi_S0 A) (b : hi_Izq B Q') :
    hi_Dos (hi_comp A B t) fun s => Q' fun v => s (hi_iB A B v) := fun u v => by
  obtain ⟨w,r,d,q⟩ := b v
  obtain ⟨s,c⟩ := a.con u w
  exact ⟨hi_pega s r,hi_pegaCon c d,by beta_reduce; rw [hi_pegaB (c.2.2.trans d.2.1.symm)]; exact q⟩

theorem hi_derder (a : hi_Der A Q) (b : hi_Der B Q') : hi_Der (hi_comp A B t) fun s =>
    (Q fun v => s (hi_iA A B v)) ∧ Q' fun v => s (hi_iB A B v) := fun u => by
  obtain ⟨w,s,c,q⟩ := a u
  obtain ⟨v,r,d,q'⟩ := b w
  exact ⟨v,hi_pega s r,hi_pegaCon c d,by rw [hi_pegaA]; exact q,
    by rw [hi_pegaB (c.2.2.trans d.2.1.symm)]; exact q'⟩

theorem hi_izqizq (a : hi_Izq A Q) (b : hi_Izq B Q') : hi_Izq (hi_comp A B t) fun s =>
    (Q fun v => s (hi_iA A B v)) ∧ Q' fun v => s (hi_iB A B v) := fun v => by
  obtain ⟨w,r,d,q'⟩ := b v
  obtain ⟨u,s,c,q⟩ := a w
  exact ⟨u,hi_pega s r,hi_pegaCon c d,by rw [hi_pegaA]; exact q,
    by rw [hi_pegaB (c.2.2.trans d.2.1.symm)]; exact q'⟩

theorem hi_dosizq (a : hi_Dos A Q) (b : hi_Izq B Q') : hi_Dos (hi_comp A B t) fun s =>
    (Q fun v => s (hi_iA A B v)) ∧ Q' fun v => s (hi_iB A B v) := fun u v => by
  obtain ⟨w,r,d,q'⟩ := b v
  obtain ⟨s,c,q⟩ := a u w
  exact ⟨hi_pega s r,hi_pegaCon c d,by rw [hi_pegaA]; exact q,
    by rw [hi_pegaB (c.2.2.trans d.2.1.symm)]; exact q'⟩

theorem hi_derdos (a : hi_Der A Q) (b : hi_Dos B Q') : hi_Dos (hi_comp A B t) fun s =>
    (Q fun v => s (hi_iA A B v)) ∧ Q' fun v => s (hi_iB A B v) := fun u v => by
  obtain ⟨w,s,c,q⟩ := a u
  obtain ⟨r,d,q'⟩ := b w v
  exact ⟨hi_pega s r,hi_pegaCon c d,by rw [hi_pegaA]; exact q,
    by rw [hi_pegaB (c.2.2.trans d.2.1.symm)]; exact q'⟩

theorem hi_compBloque (a : hi_Base A) (b : hi_Base B) {p q : ℤ} (hp : p ∈ ({0,2} : Set ℤ))
    (hq : q ∈ ({0,2} : Set ℤ)) : (hi_comp A B t).red.licito ((hi_comp A B t).global p q) := by
  rw [hi_compLicito,hi_globalA,hi_globalB]
  exact ⟨a.bloque p hp q hq,b.bloque p hp q hq⟩

theorem hi_bloA (a : hi_Base A) (b : hi_Base B) (k : hi_Blo A Q) :
    hi_Blo (hi_comp A B t) fun s => Q fun v => s (hi_iA A B v) := by
  obtain ⟨p,hp,q,hq,_,r⟩ := k
  exact ⟨p,hp,q,hq,hi_compBloque a b hp hq,by beta_reduce; rw [hi_globalA]; exact r⟩

theorem hi_bloB (a : hi_Base A) (b : hi_Base B) (k : hi_Blo B Q') :
    hi_Blo (hi_comp A B t) fun s => Q' fun v => s (hi_iB A B v) := by
  obtain ⟨p,hp,q,hq,_,r⟩ := k
  exact ⟨p,hp,q,hq,hi_compBloque a b hp hq,by beta_reduce; rw [hi_globalB]; exact r⟩

/-! ## 4. Las caras de la composición, de una en una y de dos en dos -/

theorem hi_parA (C C' : Cara (Bool ⊕ A.Y)) (s : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ) :
    hi_Par (hi_cara (hi_iA A B) C) (hi_cara (hi_iA A B) C') s ↔ hi_Par C C' fun v => s (hi_iA A B v) := by
  simp only [hi_Par,hi_caraSube]

theorem hi_parB (C C' : Cara (Bool ⊕ B.Y)) (s : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ) :
    hi_Par (hi_cara (hi_iB A B) C) (hi_cara (hi_iB A B) C') s ↔ hi_Par C C' fun v => s (hi_iB A B v) := by
  simp only [hi_Par,hi_caraSube]

/-- La composición de dos hilos de nivel uno tiene nivel dos. -/
theorem hi_compS1 (a : hi_Base A) (b : hi_Base B) : hi_S1 (hi_comp A B t) := by
  intro C hC
  rcases hi_compCaras hC with ⟨C₀,k,rfl⟩ | ⟨C₀,k,rfl⟩ | ⟨_,k⟩
  · exact (hi_derA (a.uno C₀ k).1 b.quieto).imp fun s q => by rw [hi_caraSube]; exact q
  · exact (hi_izqB a.quieto (b.uno C₀ k).2).imp fun s q => by rw [hi_caraSube]; exact q
  · obtain ⟨w,hw⟩ := hi_rangoFija k
    intro u v
    obtain ⟨s,c⟩ := a.quieto.con u w
    obtain ⟨r,d⟩ := b.quieto.con w v
    exact ⟨hi_pega s r,hi_pegaCon c d,hw _ c.2.2⟩

/-- Las dos caras son una de cada parte. -/
def hi_Cruz (A : Hilo F H) (B : Hilo H G) (C C' : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))) : Prop :=
  ∃ C₀ ∈ A.red.caras, ∃ C₁ ∈ B.red.caras, C = hi_cara (hi_iA A B) C₀ ∧ C' = hi_cara (hi_iB A B) C₁

/-- Las dos caras se dejan quietas en bloque o con los dos extremos dados. -/
def hi_Suel (h : Hilo F G) (C C' : Cara (Bool ⊕ h.Y)) : Prop := hi_Blo h (hi_Par C C') ∨ hi_Dos h (hi_Par C C')

theorem hi_Suel.sim {h : Hilo F G} {C C' : Cara (Bool ⊕ h.Y)} (k : hi_Suel h C C') : hi_Suel h C' C :=
  k.imp (fun a => a.imp fun _ q => ⟨q.2,q.1⟩) fun a => a.imp fun _ q => ⟨q.2,q.1⟩

theorem hi_libresSim {V : Type} [Fintype V] {C C' : Cara V} (k : Libres C C') : Libres C' C := by
  obtain ⟨v,w,k⟩ := k
  exact ⟨w,v,fun e => k (by linear_combination e)⟩

theorem hi_rangoA {C : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} (k : C ∈ rangoCaras H (.inr none)) :
    ∃ C₀ ∈ rangoCaras H (.inl true), hi_cara (hi_iA A B) C₀ = C := by
  have e := hi_rangoCara (hi_iA A B) H (.inl true)
  rw [show hi_iA A B (.inl true) = .inr none from rfl] at e
  rw [← e] at k
  exact List.mem_map.mp k

theorem hi_rangoB {C : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} (k : C ∈ rangoCaras H (.inr none)) :
    ∃ C₀ ∈ rangoCaras H (.inl false), hi_cara (hi_iB A B) C₀ = C := by
  have e := hi_rangoCara (hi_iB A B) H (.inl false)
  rw [show hi_iB A B (.inl false) = .inr none from rfl] at e
  rw [← e] at k
  exact List.mem_map.mp k

/-- Dos caras de la composición se dejan quietas en bloque o con los extremos dados, salvo si son una de cada
parte. -/
theorem hi_compPar (a : hi_Base A) (b : hi_Base B) (ht : t = true → hi_RangoDer A ∧ hi_RangoIzq B)
    {C C' : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} (hC : C ∈ (hi_comp A B t).red.caras)
    (hC' : C' ∈ (hi_comp A B t).red.caras) (l : Libres C C') :
    hi_Suel (hi_comp A B t) C C' ∨ hi_Cruz A B C C' ∨ hi_Cruz A B C' C := by
  have pA {C C' : Cara (Bool ⊕ A.Y)} (k : hi_Blo A (hi_Par C C') ∨ hi_Der A (hi_Par C C')) :
      hi_Suel (hi_comp A B t) (hi_cara (hi_iA A B) C) (hi_cara (hi_iA A B) C') :=
    k.imp (fun k => (hi_bloA a b k).imp fun s q => (hi_parA C C' s).mpr q)
      fun k => (hi_derA k b.quieto).imp fun s q => (hi_parA C C' s).mpr q
  have pB {C C' : Cara (Bool ⊕ B.Y)} (k : hi_Blo B (hi_Par C C') ∨ hi_Izq B (hi_Par C C')) :
      hi_Suel (hi_comp A B t) (hi_cara (hi_iB A B) C) (hi_cara (hi_iB A B) C') :=
    k.imp (fun k => (hi_bloB a b k).imp fun s q => (hi_parB C C' s).mpr q)
      fun k => (hi_izqB a.quieto k).imp fun s q => (hi_parB C C' s).mpr q
  have lA {C C' : Cara (Bool ⊕ A.Y)} (k : Libres (hi_cara (hi_iA A B) C) (hi_cara (hi_iA A B) C')) :
      Libres C C' := hi_libres (hi_sg (hi_iA A B)) rfl rfl k
  have lB {C C' : Cara (Bool ⊕ B.Y)} (k : Libres (hi_cara (hi_iB A B) C) (hi_cara (hi_iB A B) C')) :
      Libres C C' := hi_libres (hi_sg (hi_iB A B)) rfl rfl k
  rcases hi_compCaras hC with ⟨C₀,k,rfl⟩ | ⟨C₀,k,rfl⟩ | ⟨ht1,k⟩ <;>
    rcases hi_compCaras hC' with ⟨C₁,k',rfl⟩ | ⟨C₁,k',rfl⟩ | ⟨ht2,k'⟩
  · exact Or.inl (pA ((a.dos C₀ k C₁ k' (lA l)).imp id And.left))
  · exact Or.inr (Or.inl ⟨C₀,k,C₁,k',rfl,rfl⟩)
  · obtain ⟨C₁,q,rfl⟩ := hi_rangoA k'
    exact Or.inl (pA ((ht ht2).1 C₀ k C₁ q (lA l)))
  · exact Or.inr (Or.inr ⟨C₁,k',C₀,k,rfl,rfl⟩)
  · exact Or.inl (pB ((b.dos C₀ k C₁ k' (lB l)).imp id And.right))
  · obtain ⟨C₁,q,rfl⟩ := hi_rangoB k'
    exact Or.inl (pB ((ht ht2).2 C₀ k C₁ q (lB l)))
  · obtain ⟨C₀,q,rfl⟩ := hi_rangoA k
    exact Or.inl (pA ((ht ht1).1 C₁ k' C₀ q (lA (hi_libresSim l)))).sim
  · obtain ⟨C₀,q,rfl⟩ := hi_rangoB k
    exact Or.inl (pB ((ht ht1).2 C₁ k' C₀ q (lB (hi_libresSim l)))).sim
  · exact absurd l (hi_rangoSola k k')

/-- Si una de las dos partes tiene nivel dos, la composición tiene nivel tres. -/
theorem hi_compS2 (a : hi_Base A) (b : hi_Base B) (ht : t = true → hi_RangoDer A ∧ hi_RangoIzq B)
    (h : hi_S1 A ∨ hi_S1 B) : hi_S2 (hi_comp A B t) := by
  have cruz {C C' : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} (k : hi_Cruz A B C C') :
      hi_Suel (hi_comp A B t) C C' := by
    obtain ⟨C₀,k,C₁,k',rfl,rfl⟩ := k
    refine Or.inr ?_
    have r : hi_Dos (hi_comp A B t) fun s =>
        (C₀.sube fun v => s (hi_iA A B v)) = 0 ∧ (C₁.sube fun v => s (hi_iB A B v)) = 0 := by
      rcases h with h | h
      · exact hi_dosizq (h C₀ k) (b.uno C₁ k').2
      · exact hi_derdos (a.uno C₀ k).1 (h C₁ k')
    exact r.imp fun s q => ⟨by rw [hi_caraSube]; exact q.1,by rw [hi_caraSube]; exact q.2⟩
  intro C hC C' hC' l
  rcases hi_compPar a b ht hC hC' l with k | k | k
  · exact k
  · exact cruz k
  · exact (cruz k).sim

/-! ## 5. El nivel uno de la composición -/

theorem hi_compRango (hf : t = false → hi_AcotaDer A ∨ hi_AcotaIzq B) {n : ℕ}
    {x : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ} (hx : (hi_comp A B t).red.dentro n x)
    (h1 : x (.inl false) ∈ lineasFis n F) (h2 : x (.inl true) ∈ lineasFis n G) :
    x (.inr none) ∈ lineasFis n H := by
  obtain ⟨a,b,c⟩ := (hi_compDentro n x).mp hx
  cases t with
  | true => exact c rfl
  | false =>
    rcases hf rfl with k | k
    · exact k n _ a h1
    · exact k n _ b h2

/-- La región de la composición, con el rango de los extremos, va a las de las dos partes. -/
theorem hi_compPartes (hf : t = false → hi_AcotaDer A ∨ hi_AcotaIzq B) {n : ℕ}
    {x : Bool ⊕ Option (A.Y ⊕ B.Y) → ℤ} (hx : (hi_comp A B t).redT.dentro n x) :
    (A.redT.dentro n fun v => x (hi_iA A B v)) ∧ B.redT.dentro n fun v => x (hi_iB A B v) := by
  obtain ⟨k,h1,h2⟩ := (hi_redTDentro (hi_comp A B t) n x).mp hx
  have h3 := hi_compRango hf k h1 h2
  obtain ⟨a,b,_⟩ := (hi_compDentro n x).mp k
  exact ⟨(hi_redTDentro A n _).mpr ⟨a,h1,h3⟩,(hi_redTDentro B n _).mpr ⟨b,h3,h2⟩⟩

theorem hi_compBase (a : hi_Base A) (b : hi_Base B) (ht : t = true → hi_RangoDer A ∧ hi_RangoIzq B)
    (hf : t = false → hi_AcotaDer A ∨ hi_AcotaIzq B) : hi_Base (hi_comp A B t) where
  caja := fun n x hn hx => by
    obtain ⟨k,k'⟩ := hi_compPartes hf hx
    have k := a.caja n _ hn k
    have k' := b.caja n _ hn k'
    have e : ((hi_comp A B t).radio : ℤ) = A.radio + B.radio + 2 := by
      change ((A.radio + B.radio + 2 : ℕ):ℤ) = _; push_cast; rfl
    have p1 : (0:ℤ) ≤ (A.radio:ℤ)*n := by positivity
    have p2 : (0:ℤ) ≤ (B.radio:ℤ)*n := by positivity
    have uA (v) : |x (hi_iA A B v)| ≤ ((hi_comp A B t).radio:ℤ) * n := (k v).trans (by rw [e]; nlinarith)
    have uB (v) : |x (hi_iB A B v)| ≤ ((hi_comp A B t).radio:ℤ) * n := (k' v).trans (by rw [e]; nlinarith)
    intro v
    rcases v with (_ | _) | (_ | (y | y))
    · exact uA (.inl false)
    · exact uB (.inl true)
    · exact uA (.inl true)
    · exact uA (.inr y)
    · exact uB (.inr y)
  regular := by
    refine Regular.co_mul (hi_lee (hi_iA A B) a.regular (fun n y hy => (hi_compPartes hf hy).1)
        (fun s hs => ((hi_compLicito s).mp hs).1) (fun C hC => hi_compMuros.mpr (Or.inl ⟨C,hC,rfl⟩))
        fun C hC => hi_compMallas.mpr (Or.inl ⟨C,hC,rfl⟩))
      (hi_lee (hi_iB A B) b.regular (fun n y hy => (hi_compPartes hf hy).2)
        (fun s hs => ((hi_compLicito s).mp hs).2) (fun C hC => hi_compMuros.mpr (Or.inr ⟨C,hC,rfl⟩))
        fun C hC => hi_compMallas.mpr (Or.inr ⟨C,hC,rfl⟩))
  quieto := fun s hs hF hG => (hi_compLicito s).mpr
    ⟨a.quieto _ (fun _ => hs _) hF fun _ => by
        change (2:ℤ) ∣ s (.inr none); rw [hs]; exact dvd_zero _,
      b.quieto _ (fun _ => hs _) (fun _ => by change (2:ℤ) ∣ s (.inr none); rw [hs]; exact dvd_zero _) hG⟩
  bloque := fun p hp q hq => hi_compBloque a b hp hq
  uno := fun C hC => ⟨(hi_compS1 a b C hC).der,(hi_compS1 a b C hC).izq⟩
  dos := fun C hC C' hC' l => by
    have cruz {C C' : Cara (Bool ⊕ Option (A.Y ⊕ B.Y))} (k : hi_Cruz A B C C') :
        hi_Der (hi_comp A B t) (hi_Par C C') ∧ hi_Izq (hi_comp A B t) (hi_Par C C') := by
      obtain ⟨C₀,k,C₁,k',rfl,rfl⟩ := k
      exact ⟨(hi_derder (a.uno C₀ k).1 (b.uno C₁ k').1).imp fun s q =>
          ⟨by rw [hi_caraSube]; exact q.1,by rw [hi_caraSube]; exact q.2⟩,
        (hi_izqizq (a.uno C₀ k).2 (b.uno C₁ k').2).imp fun s q =>
          ⟨by rw [hi_caraSube]; exact q.1,by rw [hi_caraSube]; exact q.2⟩⟩
    rcases hi_compPar a b ht hC hC' l with k | k | k
    · exact k.imp id fun k => ⟨k.der,k.izq⟩
    · exact Or.inr (cruz k)
    · exact Or.inr ⟨(cruz k).1.imp fun _ q => ⟨q.2,q.1⟩,(cruz k).2.imp fun _ q => ⟨q.2,q.1⟩⟩
  muros := fun W hW => by
    rcases hi_compMuros.mp hW with ⟨C,hC,rfl⟩ | ⟨C,hC,rfl⟩
    · obtain ⟨p,hp,q,hq,k⟩ := a.muros C hC
      exact ⟨p,hp,q,hq,by rw [hi_caraSube,hi_globalA]; exact k⟩
    · obtain ⟨p,hp,q,hq,k⟩ := b.muros C hC
      exact ⟨p,hp,q,hq,by rw [hi_caraSube,hi_globalB]; exact k⟩
  trans := fun W hW => by
    have uA (C) (hC : C ∈ A.red.muros ++ A.red.mallas) :
        ∃ p q : ℤ, co_val (hi_cara (hi_iA A B) C).c ((hi_comp A B t).global p q) ≠ 0 := by
      obtain ⟨p,q,k⟩ := a.trans C hC
      exact ⟨p,q,by rw [hi_caraVal,hi_globalA]; exact k⟩
    have uB (C) (hC : C ∈ B.red.muros ++ B.red.mallas) :
        ∃ p q : ℤ, co_val (hi_cara (hi_iB A B) C).c ((hi_comp A B t).global p q) ≠ 0 := by
      obtain ⟨p,q,k⟩ := b.trans C hC
      exact ⟨p,q,by rw [hi_caraVal,hi_globalB]; exact k⟩
    rcases List.mem_append.mp hW with h | h
    · rcases hi_compMuros.mp h with ⟨C,hC,rfl⟩ | ⟨C,hC,rfl⟩
      · exact uA C (List.mem_append_left _ hC)
      · exact uB C (List.mem_append_left _ hC)
    · rcases hi_compMallas.mp h with ⟨C,hC,rfl⟩ | ⟨C,hC,rfl⟩
      · exact uA C (List.mem_append_right _ hC)
      · exact uB C (List.mem_append_right _ hC)
  der := Or.inl (hi_compS1 a b).rangoDer
  izq := Or.inl (hi_compS1 a b).rangoIzq

end Compone

end
end ReinasTercero
