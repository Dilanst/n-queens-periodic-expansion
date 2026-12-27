import ReinasMarca.Contacto
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace ReinasMarca
open PowerSeries
noncomputable section

variable {A : Type*} [CommRing A]

/-- La variable de la serie exterior es η. Los parámetros comunes de las
    líneas, en particular ω, pertenecen al anillo de coeficientes A. -/
def jetEta (f : PowerSeries A) (j : ℕ) : A :=
  (j.factorial:A) * coeff A j f

def trasladoEta (f : PowerSeries A) : PowerSeries A :=
  f + PowerSeries.derivative A f

theorem ordenCeroEta (f : PowerSeries A) :
    jetEta f 0 = constantCoeff A f := by
  rw [jetEta,Nat.factorial_zero,Nat.cast_one,one_mul,coeff_zero_eq_constantCoeff_apply]

theorem trasladaJet (f : PowerSeries A) :
    jetEta (trasladoEta f) = unoD (jetEta f) := by
  funext j
  simp only [jetEta,trasladoEta,map_add,coeff_derivative,unoD,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

theorem trasladaJetIter (f : PowerSeries A) (k : ℕ) :
    jetEta (trasladoEta^[k] f) = unoD^[k] (jetEta f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',trasladaJet,ih]

theorem introduceEta (f : PowerSeries A) :
    jetEta (X * f) = porEta (jetEta f) := by
  funext j
  cases j with
  | zero =>
    rw [ordenCeroEta,map_mul,constantCoeff_X,zero_mul,porEta]
  | succ k =>
    have hc : coeff A (k+1) (X * f) = coeff A k f := by
      simpa only [pow_one,mul_comm f X] using coeff_mul_X_pow f 1 k
    rw [jetEta,hc,porEta,jetEta,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_assoc]

theorem jetSumaEscalada (f g : PowerSeries A) (a : A) :
    jetEta (C A a * f + g) = fun j => a * jetEta f j + jetEta g j := by
  funext j
  simp only [jetEta,map_add,coeff_C_mul]
  ring

variable [Algebra ℚ A]

/-- Deshacer el factorial vale también cuando A es un anillo de series. -/
theorem invFactorialEta (j : ℕ) :
    (j.factorial:A) * algebraMap ℚ A (1 / (j.factorial:ℚ)) = 1 := by
  have hn : (j.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [← map_natCast (algebraMap ℚ A) j.factorial,← map_mul,one_div,mul_inv_cancel₀ hn,map_one]

theorem inyectivoEta : Function.Injective (jetEta (A:=A)) := by
  intro f g he
  apply PowerSeries.ext
  intro j
  have h := congrFun he j
  let r := algebraMap ℚ A (1 / (j.factorial:ℚ))
  have hi : r * (j.factorial:A) = 1 := (mul_comm _ _).trans (invFactorialEta j)
  calc
    _ = r * jetEta f j := by rw [jetEta,← mul_assoc,hi,one_mul]
    _ = r * jetEta g j := by rw [h]
    _ = _ := by rw [jetEta,← mul_assoc,hi,one_mul]

theorem serieExponencialNegativa :
    jetEta (rescale (-1:A) (PowerSeries.exp A)) = fun j => (-1:A)^j := by
  funext j
  rw [jetEta,coeff_rescale,coeff_exp,mul_left_comm,invFactorialEta,mul_one]

def serieAfin (a b : A) : PowerSeries A :=
  (C A a + C A b * X) * rescale (-1:A) (PowerSeries.exp A)

theorem jetDeAfin (a b : A) : jetEta (serieAfin a b) = expAfin a b := by
  rw [serieAfin,add_mul,mul_assoc,jetSumaEscalada,expAfinEsProducto]
  have escala (g : PowerSeries A) : jetEta (C A b * g) = fun j => b * jetEta g j := by
    funext j
    rw [jetEta,coeff_C_mul,jetEta,mul_left_comm]
  rw [escala,introduceEta,serieExponencialNegativa]

theorem cocienteEta {p q : A} (hp : p*q = 1) :
    (C A p + X) * trasladoEta (serieAfin 1 q) = serieAfin 1 q := by
  apply inyectivoEta
  rw [add_mul,jetSumaEscalada,introduceEta,trasladaJet,jetDeAfin]
  exact despejaFuente hp

def serieContacto (q : A) : PowerSeries A :=
  trasladoEta (serieAfin 1 q) - C A q * serieAfin 1 q

theorem jetDeContacto (q : A) : jetEta (serieContacto q) = contactoLocal q := by
  have resta (f : PowerSeries A) :
      jetEta (trasladoEta f - C A q * f) =
        fun j => unoD (jetEta f) j - q * jetEta f j := by
    rw [← trasladaJet]
    funext j
    simp only [jetEta,map_sub,coeff_C_mul]
    ring
  rw [serieContacto,resta,jetDeAfin]
  rfl

theorem leeFuente (q : A) (k : ℕ) :
    constantCoeff A (trasladoEta^[k] (serieAfin 1 q)) = baseLocal q k := by
  rw [← ordenCeroEta,trasladaJetIter,jetDeAfin]
  rfl

theorem leeContactoEta (q : A) (k : ℕ) :
    constantCoeff A (trasladoEta^[k] (serieContacto q)) = marcaLocal q k := by
  rw [← ordenCeroEta,trasladaJetIter,jetDeContacto]
  rfl

end
end ReinasMarca
