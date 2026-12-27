import ReinasMarca.Orientacion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Los l! órdenes y las 2^l elecciones de primera boca dan cada
emparejamiento conexo de sitios cuadráticos exactamente 2l veces.
La suma de etiquetas de línea se hace después, con sus repeticiones. -/
namespace ReinasMarca
noncomputable section
open Finset ReinasCorrespondencia ReinasExtraccion
open scoped Classical
set_option maxHeartbeats 480000

/-- La fibra se identifica con las bocas, incluso si una vuelta al
revés proyecta la misma sucesión de sitios. -/
def elecciones {k : ℕ} (C : CicloPuro k) :
    {A : OrdenDoble k // dibuja A = C} ≃ PuertoDoble k where
  toFun A := sale A.val 0
  invFun p := ⟨lectura C p, dibujaLectura C p⟩
  left_inv A := by
    obtain ⟨A,rfl⟩ := A
    exact Subtype.ext (lecturaDibuja A)
  right_inv _ := rfl

theorem multiplicidad {k : ℕ} (C : CicloPuro k) :
    Fintype.card {A : OrdenDoble k // dibuja A = C} = 2*(k+1) := by
  rw [Fintype.card_congr (elecciones C)]
  simp [PuertoDoble, Fintype.card_prod, mul_comm]

theorem cuentaPuros (k : ℕ) :
    Fintype.card (CicloPuro k) * (2*(k+1)) = (k+1).factorial * 2^(k+1) := by
  have he := (Fintype.card_congr (orientacion k)).symm
  simp only [PuertoDoble, OrdenDoble, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_perm, Fintype.card_fun, Fintype.card_fin] at he
  rw [Nat.mul_comm 2]
  exact he

theorem unLazo : Fintype.card (CicloPuro 0) = 1 := by
  have h := cuentaPuros 0
  norm_num [Nat.factorial] at h
  omega

theorem dosParalelas : Fintype.card (CicloPuro 1) = 2 := by
  have h := cuentaPuros 1
  norm_num [Nat.factorial] at h
  omega

theorem sumaOrientada {k : ℕ} (f : CicloPuro k → ℂ) :
    ∑ A : OrdenDoble k, f (dibuja A) = 2*((k:ℂ)+1) * ∑ C, f C := by
  change (∑ A : OrdenDoble k, (fun p => f p.1) ((orientacion k) A)) = _
  rw [Equiv.sum_comp (orientacion k) (fun p => f p.1), Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro C _
  simp [PuertoDoble, Fintype.card_prod, mul_comm]

theorem pesoSinRaiz {k : ℕ} (f : CicloPuro k → ℂ) :
    (∑ C, f C) / (2^(k+1) * ((k+1).factorial:ℂ)) =
    (∑ A : OrdenDoble k, f (dibuja A)) /
      (2*((k:ℂ)+1) * (2^(k+1) * ((k+1).factorial:ℂ))) := by
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hp : 2*((k:ℂ)+1) ≠ 0 := mul_ne_zero (by norm_num) hk
  rw [sumaOrientada, mul_div_mul_left _ _ hp]

section
variable {ι : Type} [Fintype ι]

def sigue {k : ℕ} (x : Fin (k+1) → ι) (b : ι) : Fin (k+1) → ι :=
  Fin.snoc (Fin.tail x) b

def cargo {k : ℕ} (L : Matrix ι ι ℂ) (x : Fin (k+1) → ι) (b : ι) : ℂ :=
  ∏ i, L (x i) (sigue x b i)

omit [Fintype ι] in
theorem iniciaCargo {k : ℕ} (L : Matrix ι ι ℂ) (x : Fin (k+1) → ι) (a b : ι) :
    cargo L (Fin.cons a x) b = L a (x 0) * cargo L x b := by
  have hs : sigue (Fin.cons a x) b = Fin.cons (x 0) (sigue x b) := by
    unfold sigue
    rw [Fin.tail_cons, Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
  unfold cargo
  rw [Fin.prod_univ_succ, hs, Fin.cons_zero, Fin.cons_zero]
  simp only [Fin.cons_succ]

omit [Fintype ι] in
theorem cierraCargo {k : ℕ} (x : Fin (k+1) → ι) (i : Fin (k+1)) :
    sigue x (x 0) i = x (i+1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sigue, Fin.snoc_last, show Fin.last k + 1 = (0 : Fin (k+1)) by
      rw [← Fin.natCast_eq_last, ← Nat.cast_succ, Fin.natCast_self]]
  · rw [sigue, Fin.snoc_castSucc]
    change x j.succ = _
    rw [show j.castSucc + 1 = j.succ by
      rw [← natFin j.castSucc, ← Nat.cast_succ]
      exact natFin j.succ]

theorem separaPrimero (k : ℕ) (f : (Fin (k+1) → ι) → ℂ) :
    ∑ x, f x = ∑ i : ι, ∑ u : Fin k → ι, f (Fin.cons i u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => ι)) f, Fintype.sum_prod_type]
  rfl

variable [DecidableEq ι]

theorem potenciaCargo (L : Matrix ι ι ℂ) (k : ℕ) (a b : ι) :
    (L^(k+1)) a b = ∑ u : Fin k → ι, cargo L (Fin.cons a u) b := by
  induction k generalizing a with
  | zero => simp [cargo, sigue, Fin.snoc_zero]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, separaPrimero]
    apply sum_congr rfl
    intro i _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [iniciaCargo, Fin.cons_zero]

theorem trazaCargo (L : Matrix ι ι ℂ) (k : ℕ) :
    Matrix.trace (L^(k+1)) = ∑ x : Fin (k+1) → ι, ∏ i, L (x i) (x (i+1)) := by
  have h : Matrix.trace (L^(k+1)) = ∑ x : Fin (k+1) → ι, cargo L x (x 0) := by
    rw [Matrix.trace, separaPrimero]
    apply sum_congr rfl
    intro i _
    simpa only [Matrix.diag_apply, Fin.cons_zero] using potenciaCargo L k i i
  rw [h]
  apply sum_congr rfl
  intro x _
  unfold cargo
  exact prod_congr rfl fun i _ => by rw [cierraCargo]

def sucesor {k : ℕ} (C : CicloPuro k) (p : PuertoDoble k) (v : Fin (k+1)) :=
  let A := lectura C p
  (C.val (sale A (A.1.symm v))).1

theorem sucesorSale {k : ℕ} (C : CicloPuro k) (p : PuertoDoble k) (i : Fin (k+1)) :
    sucesor C p ((lectura C p).1 i) = (lectura C p).1 (i+1) := by
  unfold sucesor
  dsimp only
  rw [Equiv.symm_apply_apply]
  have h := congrArg Prod.fst (avanzaLectura C p i)
  exact h

/-- x(v) etiqueta la salida de v e y(v) la entrada emparejada en el
sitio sucesor. P es el campo de fondo y D el peso del sitio cuadrático.
No se excluyen las repeticiones entre las etiquetas. -/
def pesoConRaiz {k : ℕ} (P D : Matrix ι ι ℂ) (C : CicloPuro k) (p : PuertoDoble k) : ℂ :=
  ∑ x : Fin (k+1) → ι, ∑ y : Fin (k+1) → ι,
     ∏ v, P (x v) (y v) * D (y v) (x (sucesor C p v))

omit [DecidableEq ι] in
theorem sumaEntradas {k : ℕ} (P D : Matrix ι ι ℂ) (C : CicloPuro k) (p : PuertoDoble k)
    (x : Fin (k+1) → ι) :
    (∑ y : Fin (k+1) → ι, ∏ v, P (x v) (y v) * D (y v) (x (sucesor C p v))) =
      ∏ v, (P * D) (x v) (x (sucesor C p v)) := by
  simp only [Matrix.mul_apply]
  exact (Fintype.prod_sum (fun v y => P (x v) y * D y (x (sucesor C p v)))).symm

theorem conservaPeso {k : ℕ} (P D : Matrix ι ι ℂ) (C : CicloPuro k) (p : PuertoDoble k) :
    pesoConRaiz P D C p = Matrix.trace ((P * D)^(k+1)) := by
  unfold pesoConRaiz
  simp_rw [sumaEntradas]
  rw [trazaCargo]
  let τ := (lectura C p).1
  let e : Equiv.Perm (Fin (k+1) → ι) := Equiv.arrowCongr τ.symm (Equiv.refl ι)
  apply Fintype.sum_equiv e
  intro x
  rw [← Equiv.prod_comp τ (fun v => (P * D) (x v) (x (sucesor C p v)))]
  apply prod_congr rfl
  intro i _
  change (P * D) (x (τ i)) (x (sucesor C p (τ i))) = (P * D) (x (τ i)) (x (τ (i+1)))
  rw [show sucesor C p (τ i) = τ (i+1) from sucesorSale C p i]

theorem pesoCicloPuro (P D : Matrix ι ι ℂ) (k : ℕ) :
    (∑ C : CicloPuro k, (-1:ℂ)^(k+1) * pesoConRaiz P D C (0,false)) /
        (2^(k+1) * ((k+1).factorial:ℂ)) =
      ((-1:ℂ)^(k+1)/(2*((k:ℂ)+1))) * Matrix.trace ((P * D)^(k+1)) := by
  simp_rw [conservaPeso]
  have he : (Fintype.card (CicloPuro k) : ℂ) * (2*((k:ℂ)+1)) =
      (((k+1).factorial:ℂ) * 2^(k+1)) := by exact_mod_cast cuentaPuros k
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hp : 2*((k:ℂ)+1) ≠ 0 := mul_ne_zero (by norm_num) hk
  have hf : ((k+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k+1)).ne'
  have hq : (2:ℂ)^(k+1) * ((k+1).factorial:ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hf
  rw [sum_const, card_univ, nsmul_eq_mul, div_mul_eq_mul_div, div_eq_div_iff hq hp]
  calc
    _ = (Fintype.card (CicloPuro k) * (2*((k:ℂ)+1))) *
        ((-1:ℂ)^(k+1) * Matrix.trace ((P * D)^(k+1))) := by ring
    _ = _ := by rw [he]; ring

end


/-! Cada enlace recibe exactamente una etiqueta de salida y una de
entrada. La biyección permite que todas las líneas físicas se repitan. -/
section
variable {k : ℕ} (C : CicloPuro k) (p : PuertoDoble k)

def boca (v : Fin (k+1)) : PuertoDoble k :=
  sale (lectura C p) ((lectura C p).1.symm v)

def numera (x : PuertoDoble k) : PuertoDoble k :=
  if x.2 then C.val (boca C p x.1) else boca C p x.1

theorem bocaLeida (i : Fin (k+1)) :
    boca C p ((lectura C p).1 i) = sale (lectura C p) i := by
  rw [boca, Equiv.symm_apply_apply]

theorem avanzaBoca (v : Fin (k+1)) :
    boca C p (sucesor C p v) = opuesto (C.val (boca C p v)) := by
  obtain ⟨i,rfl⟩ := (lectura C p).1.surjective v
  rw [sucesorSale, bocaLeida, bocaLeida]
  exact (avanzaLectura C p i).symm

theorem numeraSobre : Function.Surjective (numera C p) := by
  intro y
  obtain ⟨i,rfl|rfl⟩ := dosBocas (lectura C p) y
  · exact ⟨((lectura C p).1 i,false), bocaLeida C p i⟩
  · refine ⟨((lectura C p).1 (i-1),true), ?_⟩
    change C.val (boca C p ((lectura C p).1 (i-1))) = _
    have hh := avanzaLectura C p (i-1)
    rw [sub_add_cancel] at hh
    rw [bocaLeida, ← hh, paso, dosOpuestos]

def ordenBocas : Equiv.Perm (PuertoDoble k) :=
  Equiv.ofBijective (numera C p) ⟨Finite.injective_iff_surjective.mpr (numeraSobre C p),
    numeraSobre C p⟩

variable {ι : Type}

def desdobla : (PuertoDoble k → ι) ≃ (Fin (k+1) → ι) × (Fin (k+1) → ι) where
  toFun u := (fun v => u (v,false), fun v => u (v,true))
  invFun z x := if x.2 then z.2 x.1 else z.1 x.1
  left_inv f := by funext x; rcases x with ⟨x,b⟩; cases b <;> rfl
  right_inv z := rfl

def reparte : (PuertoDoble k → ι) ≃ (Fin (k+1) → ι) × (Fin (k+1) → ι) :=
  (Equiv.arrowCongr (ordenBocas C p).symm (Equiv.refl ι)).trans desdobla

def pesoEtiquetado (P D : Matrix ι ι ℂ) (u : PuertoDoble k → ι) : ℂ :=
  ∏ v : Fin (k+1),
    P (u (boca C p v)) (u (C.val (boca C p v))) *
    D (u (C.val (boca C p v))) (u (opuesto (C.val (boca C p v))))

theorem signoDeLosPares (P D : Matrix ι ι ℂ) (u : PuertoDoble k → ι) :
    pesoEtiquetado C p (-P) D u = (-1:ℂ)^(k+1) * pesoEtiquetado C p P D u := by
  simp only [pesoEtiquetado, Matrix.neg_apply, neg_mul, prod_neg, card_univ, Fintype.card_fin]

theorem etiquetasEnPuertos [Fintype ι] (P D : Matrix ι ι ℂ) :
    ∑ u : PuertoDoble k → ι, pesoEtiquetado C p P D u = pesoConRaiz P D C p := by
  unfold pesoConRaiz
  refine Eq.trans (b := ∑ z : (Fin (k+1) → ι) × (Fin (k+1) → ι),
    ∏ v, P (z.1 v) (z.2 v) * D (z.2 v) (z.1 (sucesor C p v))) ?_ ?_
  swap
  · rw [Fintype.sum_prod_type]
  apply Fintype.sum_equiv (reparte C p)
  intro u
  unfold pesoEtiquetado
  apply prod_congr rfl
  intro v _
  rw [← avanzaBoca]
  rfl

/-- Representante de una pareja externa en la raíz p. -/
def representante (x : PuertoDoble k) := ((ordenBocas C p).symm x).1

theorem representanteBoca (v : Fin (k+1)) :
    representante C p (boca C p v) = v := by
  change ((ordenBocas C p).symm (ordenBocas C p (v,false))).1 = v
  rw [Equiv.symm_apply_apply]

theorem mismaPareja (x : PuertoDoble k) :
    representante C p (C.val x) = representante C p x := by
  obtain ⟨⟨v,b⟩,rfl⟩ := (ordenBocas C p).surjective x
  have he : C.val (ordenBocas C p (v,b)) = ordenBocas C p (v,!b) := by
    cases b
    · rfl
    · exact C.property.1 _
  rw [he, representante, representante, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem representanteInvariante {α : Type} (f : PuertoDoble k → α)
    (h : ∀ x, f (C.val x) = f x) (x : PuertoDoble k) :
    f (boca C p (representante C p x)) = f x := by
  obtain ⟨⟨v,b⟩,rfl⟩ := (ordenBocas C p).surjective x
  rw [representante, Equiv.symm_apply_apply]
  cases b
  · rfl
  · exact (h _).symm

def cambiaBoca (q : PuertoDoble k) : Equiv.Perm (Fin (k+1)) where
  toFun i := representante C q (boca C p i)
  invFun i := representante C p (boca C q i)
  left_inv i := (representanteInvariante C q _ (mismaPareja C p) (boca C p i)).trans
    (representanteBoca C p i)
  right_inv i := (representanteInvariante C p _ (mismaPareja C q) (boca C q i)).trans
    (representanteBoca C q i)

theorem recorreSitios : Function.Surjective (sucesor C p) := by
  intro v
  obtain ⟨i,rfl⟩ := (lectura C p).1.surjective v
  exact ⟨(lectura C p).1 (i-1),by rw [sucesorSale,sub_add_cancel]⟩

theorem sinOrigen (q : PuertoDoble k) (P D : Matrix ι ι ℂ)
    (hP : ∀ i j, P i j = P j i) (hD : ∀ i j, D i j = D j i) (u : PuertoDoble k → ι) :
    pesoEtiquetado C p P D u = pesoEtiquetado C q P D u := by
  let f := fun x => P (u x) (u (C.val x))
  let h := fun x => D (u (opuesto x)) (u x)
  have hf : ∀ x, f (C.val x) = f x := by
    intro x
    unfold f
    rw [C.property.1 x, hP]
  have hh (r : PuertoDoble k) :
      (∏ i, D (u (C.val (boca C r i))) (u (opuesto (C.val (boca C r i))))) =
      ∏ i, h (boca C r i) := by
    let σ : Equiv.Perm (Fin (k+1)) :=
      Equiv.ofBijective (sucesor C r)
        ⟨Finite.injective_iff_surjective.mpr (recorreSitios C r), recorreSitios C r⟩
    rw [← Equiv.prod_comp σ (fun i => h (boca C r i))]
    apply prod_congr rfl
    intro i _
    change _ = h (boca C r (sucesor C r i))
    rw [avanzaBoca]
    simp only [h,dosOpuestos]
  unfold pesoEtiquetado
  rw [prod_mul_distrib,prod_mul_distrib,hh,hh]
  congr 1
  · apply Fintype.prod_equiv (cambiaBoca C p q)
    intro i
    exact (representanteInvariante C q f hf (boca C p i)).symm
  · apply prod_congr rfl
    intro i _
    have he (r : PuertoDoble k) : (boca C r i).1 = i := by
      simp [boca, sale]
    rcases mismaBoca ((he p).trans (he q).symm) with h'|h'
    · rw [h']
    · rw [h']
      unfold h
      rw [dosOpuestos,hD]

end

/-- Comparación directa con la tabla de dos grados.
A la derecha sólo aparecen los pares reales de los puertos, el signo,
los factores 2 de los sitios cuadráticos y el divisor exponencial. -/
theorem ciclosPorEmparejamientos (S : Finset Linea) {B H : MatPaq}
    (β : TramosB B) (δ : GradosH H) (L : ℕ) (z t : ℂ) :
    ∑ u ∈ (serieTrazas S B H L).claves.image (gradosTraza S β δ L),
      ciclosTraza S β δ L u.1 u.2 * (z^u.1 * t^u.2) =
      ∑ k ∈ range L, (∑ C : CicloPuro k, (-1:ℂ)^(k+1) *
        (∑ u : PuertoDoble k → S, pesoEtiquetado C (0,false) (matrizDe S (valorB β t))
          (matrizDe S (valorH δ z)) u)) /
        (2^(k+1) * ((k+1).factorial:ℂ)) := by
  simp_rw [etiquetasEnPuertos]
  rw [serieCiclosExacta]
  have hh := pesoCicloPuro (ι := ↥S) (matrizDe S (valorB β t)) (matrizDe S (valorH δ z))
  apply sum_congr rfl
  intro k _
  exact (hh k).symm

end
end ReinasMarca
