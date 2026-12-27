import ReinasCorrespondencia

namespace ReinasMarca

section Linea

variable {A : Type*} [CommRing A]

/- Un desarrollo exponencial guarda en la posición j la derivada j-ésima
   en cero, no la derivada dividida por j!. Esto evita dividir en A.
   Multiplicar por η es bajar el índice con su multiplicidad. -/
def porEta (f : ℕ → A) : ℕ → A
  | 0 => 0
  | j+1 => (j+1:A) * f j

def unoD (f : ℕ → A) (j : ℕ) : A := f j + f (j+1)

def expAfin (a b : A) (j : ℕ) : A := (-1:A)^j * (a - (j:A)*b)

theorem expAfinEsProducto (a b : A) :
    expAfin a b = fun j => a * (-1:A)^j + b * porEta (fun i => (-1:A)^i) j := by
  funext j
  cases j with
  | zero => simp [expAfin,porEta]
  | succ i =>
    simp only [expAfin,porEta,pow_succ,Nat.cast_succ]
    ring

/-- (1+∂) e^(−η) (a+bη) = e^(−η) b en todas las posiciones. -/
theorem trasladaAfin (a b : A) : unoD (expAfin a b) = expAfin b 0 := by
  funext j
  simp only [unoD,expAfin,pow_succ,Nat.cast_succ]
  ring

theorem trasladaDos (a b : A) (j : ℕ) :
    unoD^[j+2] (expAfin a b) = 0 := by
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
    trasladaAfin,trasladaAfin]
  induction j with
  | zero => funext i; simp [expAfin]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    simp [unoD]

/-- Para q inverso de p, la acción de 1+∂ sobre el factor f de la
    fuente equivale exactamente a dividirlo por p+η. -/
theorem despejaFuente {p q : A} (hp : p*q = 1) :
    (fun j => p * unoD (expAfin 1 q) j + porEta (unoD (expAfin 1 q)) j) =
      expAfin 1 q := by
  rw [trasladaAfin]
  funext j
  cases j with
  | zero => simp [expAfin,porEta,hp]
  | succ i =>
    simp only [expAfin,porEta,pow_succ,Nat.cast_succ]
    linear_combination -((-1:A)^i) * hp

theorem unicaDivision {p q : A} (hp : p*q = 1) {f g : ℕ → A}
    (h : ∀ j, p * f j + porEta f j = p * g j + porEta g j) : f = g := by
  have cancela {x y : A} (e : p*x = p*y) : x = y := by
    calc
      x = q * (p*x) := by rw [← mul_assoc,mul_comm q p,hp,one_mul]
      _ = q * (p*y) := congrArg (q * ·) e
      _ = y := by rw [← mul_assoc,mul_comm q p,hp,one_mul]
  funext j
  induction j with
  | zero => exact cancela (add_right_cancel (h 0))
  | succ j ih =>
    have eq := h (j+1)
    rw [porEta,porEta,ih] at eq
    exact cancela (add_right_cancel eq)

def contactoLocal (q : A) (j : ℕ) : A :=
  unoD (expAfin 1 q) j - q * expAfin 1 q j

/-- El término local (K'(h+η)-K'(h))f, con p=1+h. La ecuación de g
    expresa (p+η)g=f. Se trabaja después de multiplicar por f. -/
theorem contactoFisico {p q : A} (hp : p*q = 1) {g : ℕ → A}
    (hg : ∀ j, p * g j + porEta g j = expAfin 1 q j) :
    (fun j => g j - q * expAfin 1 q j) = contactoLocal q := by
  have eq : g = unoD (expAfin 1 q) :=
    unicaDivision hp (fun j => (hg j).trans (congrFun (despejaFuente hp) j).symm)
  rw [eq]
  rfl

theorem contactoAfin (q : A) : contactoLocal q = expAfin 0 (-(q^2)) := by
  funext j
  rw [contactoLocal,trasladaAfin]
  unfold expAfin
  ring

def baseLocal (q : A) (k : ℕ) := (unoD^[k] (expAfin 1 q)) 0
def marcaLocal (q : A) (k : ℕ) := (unoD^[k] (contactoLocal q)) 0

theorem evaluaAfin (a b : A) (k : ℕ) :
    (unoD^[k] (expAfin a b)) 0 =
      if k = 0 then a else if k = 1 then b else 0 := by
  rcases k with _|(_|k)
  · simp [expAfin]
  · rw [Function.iterate_one,trasladaAfin]
    simp [expAfin]
  · rw [trasladaDos]
    simp

theorem evaluaBase (q : A) (k : ℕ) :
    baseLocal q k = if k = 0 then 1 else if k = 1 then q else 0 :=
  evaluaAfin _ _ _

theorem evaluaMarca (q : A) (k : ℕ) :
    marcaLocal q k = if k = 0 then 0 else if k = 1 then -(q^2) else 0 := by
  rw [marcaLocal,contactoAfin,evaluaAfin]

/-- Mantener el mismo producto en todos los sumandos evita dividir por
    el peso de una etiqueta repetida, que es cero. -/
theorem marcaPorBase (q : A) (k : ℕ) :
    marcaLocal q k = -((k:A)*q) * baseLocal q k := by
  rw [evaluaBase,evaluaMarca]
  rcases k with _|(_|k) <;> simp [pow_two]

end Linea

end ReinasMarca
