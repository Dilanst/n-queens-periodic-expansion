import ReinasCorrespondencia
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Ring.Fin

/-! Ciclos de sitios cuadráticos del artículo 6. Siempre l = k+1.
Las dos bocas de cada sitio están etiquetadas incluso en un lazo o en
un par de aristas paralelas. La conectividad es la de los dos enlaces
sobre las bocas, interno al sitio y externo de emparejamiento. -/
namespace ReinasMarca
noncomputable section
open scoped Classical
set_option maxHeartbeats 1100000

abbrev PuertoDoble (k : ℕ) := Fin (k+1) × Bool
abbrev OrdenDoble (k : ℕ) := Equiv.Perm (Fin (k+1)) × (Fin (k+1) → Bool)

section
variable {k : ℕ}

def opuesto (x : PuertoDoble k) : PuertoDoble k := (x.1, !x.2)

theorem dosOpuestos (x : PuertoDoble k) : opuesto (opuesto x) = x := by
  simp [opuesto]

theorem distinto (x : PuertoDoble k) : opuesto x ≠ x := by
  rcases x with ⟨x,b⟩
  cases b <;> simp [opuesto]

theorem mismaBoca {x y : PuertoDoble k} (h : x.1 = y.1) :
    x = y ∨ x = opuesto y := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  change i = j at h
  subst j
  cases b <;> cases c <;> simp [opuesto]

def paso (M : PuertoDoble k → PuertoDoble k) (x : PuertoDoble k) : PuertoDoble k :=
  opuesto (M x)

def conexo (M : PuertoDoble k → PuertoDoble k) : Prop :=
  ∀ A : PuertoDoble k → Prop, (∃ x, A x) →
    (∀ x, A x → A (opuesto x)) → (∀ x, A x → A (M x)) → ∀ x, A x

abbrev CicloPuro (k : ℕ) :=
  {M : PuertoDoble k → PuertoDoble k // Function.Involutive M ∧ (∀ x, M x ≠ x) ∧ conexo M}

theorem pasoInyectivo {M : PuertoDoble k → PuertoDoble k} (h : Function.Involutive M) :
    Function.Injective (paso M) :=
  (show Function.Involutive (@opuesto k) from dosOpuestos).injective.comp h.injective

/-- Un recorrido nunca llega a la otra boca del origen. En longitud
par se obtendría un punto fijo de opuesto y en impar uno del pareo. -/
theorem sinRetornoInverso {M : PuertoDoble k → PuertoDoble k}
    (h : Function.Involutive M) (hf : ∀ x, M x ≠ x) (n : ℕ) :
    ∀ x, (paso M)^[n] x ≠ opuesto x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x he
    match n with
    | 0 => exact distinto x he.symm
    | 1 =>
      have hin : Function.Involutive (@opuesto k) := dosOpuestos
      exact hf x (hin.injective he)
    | n+2 =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at he
      have hm : paso M (M x) = opuesto x := congrArg opuesto (h x)
      have h1 := pasoInyectivo h (he.trans hm.symm)
      apply ih n (by omega) (paso M x)
      exact h1.trans (dosOpuestos _).symm

/-- Un conjunto no vacío de bocas estable por el paso cubre
todos los sitios de la componente. -/
theorem cubreSitios (C : CicloPuro k) (A : PuertoDoble k → Prop)
    (h0 : ∃ x, A x) (hp : ∀ x, A x → A (paso C.val x)) (y : Fin (k+1)) :
    ∃ x, A x ∧ x.1 = y := by
  let f : Subtype A → Subtype A := fun x => ⟨paso C.val x.val, hp x.val x.property⟩
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (pasoInyectivo C.property.1 (congrArg Subtype.val h))
  have hs := Finite.surjective_of_injective hi
  have hall : ∀ x, A x ∨ A (opuesto x) := by
    apply C.property.2.2
    · obtain ⟨x,h⟩ := h0
      exact ⟨x, Or.inl h⟩
    · intro x h
      rw [dosOpuestos]
      exact h.symm
    · intro x h
      rcases h with h | h
      · exact Or.inr (hp x h)
      · obtain ⟨z,hz⟩ := hs ⟨opuesto x,h⟩
        have he : opuesto (C.val z.val) = opuesto x := congrArg Subtype.val hz
        have hin : Function.Involutive (@opuesto k) := dosOpuestos
        have hx := hin.injective he
        rw [← hx, C.property.1 z.val]
        exact Or.inl z.property
  rcases hall (y,false) with h | h
  · exact ⟨_,h,rfl⟩
  · exact ⟨_,h,rfl⟩

def ordenSitios (C : CicloPuro k) (x : PuertoDoble k) (i : Fin (k+1)) :=
  ((paso C.val)^[i.val] x).1

theorem ordenInyectivo (C : CicloPuro k) (x : PuertoDoble k) :
    Function.Injective (ordenSitios C x) := by
  suffices h : ∀ i j : Fin (k+1), i.val < j.val → ordenSitios C x i ≠ ordenSitios C x j by
    intro i j hij
    exact Fin.ext (by
      rcases lt_trichotomy i.val j.val with h' | h' | h'
      · exact (h i j h' hij).elim
      · exact h'
      · exact (h j i h' hij.symm).elim)
  intro i j hij he
  have heq : (paso C.val)^[j.val] x = (paso C.val)^[i.val] x := by
    rcases mismaBoca (show ((paso C.val)^[j.val] x).1 = ((paso C.val)^[i.val] x).1
      from he.symm) with h | h
    · exact h
    · exfalso
      apply sinRetornoInverso C.property.1 C.property.2.1 (j.val-i.val)
        ((paso C.val)^[i.val] x)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, h]
  let A : PuertoDoble k → Prop := fun y => ∃ t < j.val, (paso C.val)^[t] x = y
  have hp : ∀ y, A y → A (paso C.val y) := by
    rintro y ⟨t,ht,rfl⟩
    rw [← Function.iterate_succ_apply' (f := paso C.val)]
    by_cases h : t+1 = j.val
    · exact ⟨i.val, hij, by rw [Nat.succ_eq_add_one, h, heq]⟩
    · exact ⟨t+1, by omega, rfl⟩
  have hall : ∀ y, ∃ z, A z ∧ z.1 = y :=
    cubreSitios C A ⟨x,0,by omega,rfl⟩ hp
  let f : Fin j.val → Fin (k+1) := fun i => ((paso C.val)^[i.val] x).1
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,⟨t,ht,rfl⟩,he'⟩ := hall y
    exact ⟨⟨t,ht⟩,he'⟩
  have hn := Fintype.card_le_of_surjective f hs
  simp only [Fintype.card_fin] at hn
  omega

def lectura (C : CicloPuro k) (x : PuertoDoble k) : OrdenDoble k :=
  ⟨Equiv.ofBijective _ ⟨ordenInyectivo C x, Finite.surjective_of_injective (ordenInyectivo C x)⟩,
   fun i => ((paso C.val)^[i.val] x).2⟩

theorem vueltaEntera (C : CicloPuro k) (x : PuertoDoble k) :
    (paso C.val)^[k+1] x = x := by
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective
    (ordenInyectivo C (paso C.val x)) x.1
  unfold ordenSitios at hi
  rw [← Function.iterate_succ_apply] at hi
  have hx : (paso C.val)^[i.val+1] x = x :=
    (mismaBoca hi).resolve_right (sinRetornoInverso C.property.1 C.property.2.1 _ x)
  by_cases he : i.val = k
  · simpa [he] using hx
  have hu : (⟨i.val+1, by omega⟩ : Fin (k+1)) = 0 :=
    ordenInyectivo C x (show ((paso C.val)^[i.val+1] x).1 = x.1 by rw [hx])
  have h' := congrArg Fin.val hu
  change i.val+1 = 0 at h'
  omega

def sale (A : OrdenDoble k) (i : Fin (k+1)) : PuertoDoble k := (A.1 i, A.2 i)

theorem dosBocas (A : OrdenDoble k) (x : PuertoDoble k) :
    ∃ i, x = sale A i ∨ x = opuesto (sale A i) := by
  obtain ⟨i,h⟩ := A.1.surjective x.1
  exact ⟨i,mismaBoca (show x.1 = (sale A i).1 from h.symm)⟩

def empareja (A : OrdenDoble k) (x : PuertoDoble k) : PuertoDoble k :=
  let i := A.1.symm x.1
  if x.2 = A.2 i then opuesto (sale A (i+1)) else sale A (i-1)

theorem salidaDoble (A : OrdenDoble k) (i : Fin (k+1)) :
    empareja A (sale A i) = opuesto (sale A (i+1)) := by
  simp [empareja, sale]

theorem entradaDoble (A : OrdenDoble k) (i : Fin (k+1)) :
    empareja A (opuesto (sale A i)) = sale A (i-1) := by
  simp [empareja, sale, opuesto]

theorem doblesInvolucion (A : OrdenDoble k) : Function.Involutive (empareja A) := by
  intro x
  obtain ⟨i,rfl|rfl⟩ := dosBocas A x
  · rw [salidaDoble, entradaDoble, add_sub_cancel_right]
  · rw [entradaDoble, salidaDoble, sub_add_cancel]

theorem dosSeparados (A : OrdenDoble k) (i j : Fin (k+1)) :
    opuesto (sale A i) ≠ sale A j := by
  intro he
  have h : A.1 i = A.1 j := congrArg Prod.fst he
  have he' := A.1.injective h
  subst j
  exact distinto _ he

theorem sinFijos (A : OrdenDoble k) (x : PuertoDoble k) : empareja A x ≠ x := by
  obtain ⟨i,rfl|rfl⟩ := dosBocas A x
  · rw [salidaDoble]; exact dosSeparados A _ _
  · rw [entradaDoble]; exact (dosSeparados A _ _).symm

theorem natFin (i : Fin (k+1)) : (i.val : Fin (k+1)) = i := by
  apply Fin.ext
  rw [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt]

theorem recorre (A : OrdenDoble k) (i : Fin (k+1)) (t : ℕ) :
    (paso (empareja A))^[t] (sale A i) = sale A (i + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, paso, salidaDoble, dosOpuestos,
      Nat.cast_succ, add_assoc]

theorem uneDobles (A : OrdenDoble k) : conexo (empareja A) := by
  intro S h0 hop he
  obtain ⟨x,hx⟩ := h0
  obtain ⟨i,h⟩ := dosBocas A x
  have hi : S (sale A i) := by
    rcases h with rfl | rfl
    · exact hx
    · simpa only [dosOpuestos] using hop _ hx
  have hs : ∀ j, S (sale A j) := by
    intro j
    have hh : ∀ t : ℕ, S ((paso (empareja A))^[t] (sale A i)) := by
      intro t
      induction t with
      | zero => exact hi
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact hop _ (he _ ih)
    have hh' := hh (j-i).val
    rw [recorre, natFin, show i + (j-i) = j by abel] at hh'
    exact hh'
  intro y
  obtain ⟨j,rfl|rfl⟩ := dosBocas A y
  · exact hs j
  · exact hop _ (hs j)

def dibuja (A : OrdenDoble k) : CicloPuro k :=
  ⟨empareja A, doblesInvolucion A, sinFijos A, uneDobles A⟩

theorem salidaLeida (C : CicloPuro k) (x : PuertoDoble k) (i : Fin (k+1)) :
    sale (lectura C x) i = (paso C.val)^[i.val] x := rfl

theorem avanzaLectura (C : CicloPuro k) (x : PuertoDoble k) (i : Fin (k+1)) :
    paso C.val (sale (lectura C x) i) = sale (lectura C x) (i+1) := by
  rw [salidaLeida, salidaLeida, ← Function.iterate_succ_apply' (f := paso C.val)]
  have he : i+1 = ((i.val+1 : ℕ) : Fin (k+1)) := by rw [Nat.cast_succ, natFin]
  rw [he, Fin.val_natCast]
  by_cases h : i.val = k
  · rw [h, Nat.mod_self, vueltaEntera]; rfl
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem dibujaLectura (C : CicloPuro k) (x : PuertoDoble k) :
    dibuja (lectura C x) = C := by
  apply Subtype.ext
  change empareja (lectura C x) = C.val
  have ha : ∀ i, C.val (sale (lectura C x) i) = opuesto (sale (lectura C x) (i+1)) := by
    intro i
    rw [← avanzaLectura, paso, dosOpuestos]
  funext y
  obtain ⟨i,rfl|rfl⟩ := dosBocas (lectura C x) y
  · rw [salidaDoble,ha]
  · rw [entradaDoble]
    apply C.property.1.injective
    rw [ha,sub_add_cancel,C.property.1 _]

theorem lecturaDibuja (A : OrdenDoble k) : lectura (dibuja A) (sale A 0) = A := by
  have he : ∀ i, sale (lectura (dibuja A) (sale A 0)) i = sale A i := by
    intro i
    rw [salidaLeida]
    change (paso (empareja A))^[i.val] (sale A 0) = _
    rw [recorre, natFin, zero_add]
  exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (he i))
    (funext fun i => congrArg Prod.snd (he i))

end

def orientacion (k : ℕ) : OrdenDoble k ≃ CicloPuro k × PuertoDoble k where
  toFun A := (dibuja A,sale A 0)
  invFun p := lectura p.1 p.2
  left_inv := lecturaDibuja
  right_inv p := Prod.ext (dibujaLectura p.1 p.2) rfl

end
end ReinasMarca
