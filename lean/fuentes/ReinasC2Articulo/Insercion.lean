import ReinasC2Catalogo

/-! Artículo 6, inserciones. La fuente ordinaria se obtiene con la misma
esperanza gaussiana formal de la identidad factorial. Las dos derivadas
se toman antes de leer los grados pares de ω. -/

namespace ReinasC2Articulo.Insercion
open Finset ReinasMarca ReinasComponentes ReinasC2Respuesta
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

section Interior
open Polynomial

/-- Derivada en la variable interior w₀. La exterior ya tiene `ReinasMarca.dv`. -/
def parcialW : PolVW →+ PolVW where
  toFun p := p.sum (fun n c => monomial n (derivative c))
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (by simp) (by simp)

theorem parcialMono (n : ℕ) (c : Polynomial ℝ) :
    parcialW (monomial n c) = monomial n (derivative c) := by
  exact sum_monomial_index c (fun i a => monomial i (derivative a)) (by simp)

theorem parcialConst (c : Polynomial ℝ) : parcialW (C c) = C (derivative c) := by
  rw [← monomial_zero_left, parcialMono, monomial_zero_left]

theorem parcialV : parcialW varV = 0 := by
  rw [varV,← monomial_one_one_eq_X,parcialMono]
  simp

theorem parcialVar : parcialW varW = 1 := by
  rw [varW,parcialConst,derivative_X,map_one]

theorem parcialEsc (x : ℝ) : parcialW (escP x) = 0 := by
  change parcialW (C (C x)) = 0
  rw [parcialConst,derivative_C,map_zero]

theorem parcialPor (p q : PolVW) : parcialW (p*q) = parcialW p*q + p*parcialW q := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [add_mul,map_add,hp,hr,map_add,add_mul,add_mul]; abel
  | monomial n c =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [mul_add,map_add,hq,hr,map_add,mul_add,mul_add]; abel
    | monomial m d =>
      rw [monomial_mul_monomial,parcialMono,derivative_mul,map_add,
          parcialMono,parcialMono,monomial_mul_monomial,monomial_mul_monomial]

theorem parcialPot (p : PolVW) (n : ℕ) :
    parcialW (p^(n+1)) = ((n+1:ℕ):PolVW)*p^n*parcialW p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),parcialPor,ih,pow_succ]
    push_cast
    ring

/-- La integración en v₀ conmuta con la derivada en w₀. -/
theorem conmuta (p : PolVW) :
    gaussFormal (C (1/4:ℝ)) (parcialW p) = derivative (gaussFormal (C (1/4:ℝ)) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [parcialMono,gauss_monomio,gauss_monomio,← momento_mapa,derivative_mul,
      derivative_C,zero_mul,zero_add]

theorem partesW (p : PolVW) : wick (parcialW p - 2*varW*p) = 0 := by
  have h := gauss_ibp (1/2:ℝ) 2 (by norm_num) (gaussFormal (C (1/4:ℝ)) p)
  rw [map_ofNat] at h
  rw [wick,map_sub,conmuta,varW,← map_ofNat (C : Polynomial ℝ →+* PolVW) 2,
    ← map_mul,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
  exact h

end Interior

open PowerSeries

def dw : Formal →+ Formal where
  toFun f := PowerSeries.mk fun n => parcialW (coeff PolVW n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem leeDw (f : Formal) (k : ℕ) :
    coeff PolVW k (dw f) = parcialW (coeff PolVW k f) :=
  coeff_mk k (fun j => parcialW (coeff PolVW j f))

theorem dwPor (f g : Formal) : dw (f*g) = dw f*g + f*dw g := by
  apply PowerSeries.ext
  intro n
  simp only [leeDw,map_add,coeff_mul,map_sum,parcialPor,sum_add_distrib]

theorem dwConst (p : PolVW) : dw (C PolVW p) = C PolVW (parcialW p) := by
  apply PowerSeries.ext
  intro n
  rw [leeDw,coeff_C,coeff_C]
  split <;> simp

theorem dwUno : dw 1 = 0 := by
  simpa [show parcialW 1 = 0 by simpa using parcialEsc 1] using dwConst 1

theorem dwX : dw X = 0 := by
  apply PowerSeries.ext
  intro n
  rw [leeDw,coeff_X]
  split <;> simp [show parcialW 1 = 0 by simpa using parcialEsc 1]

theorem dwEsc (x : ℝ) : dw (esc x) = 0 := by
  change dw (C PolVW (escP x)) = 0
  rw [dwConst,parcialEsc,map_zero]

theorem dwPot (f : Formal) (k : ℕ) : dw (f^(k+1)) = ((k+1:ℕ):Formal) * f^k * dw f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k+1),dwPor,ih,pow_succ]
    push_cast
    ring

theorem dwParcial (f : Formal) (k : ℕ) :
    dw (parcialExp f (k+1)) = parcialExp f k * dw f := by
  unfold parcialExp
  rw [map_sum,sum_range_succ',sum_mul]
  have e : dw (esc ((Nat.factorial 0:ℝ)⁻¹) * f^0) = 0 := by simp [dwUno]
  rw [e,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [dwPor,dwEsc,zero_mul,zero_add,dwPot,← mul_assoc,← mul_assoc,factorialBaja]

theorem dwExp {f : Formal} (hf : constantCoeff PolVW f = 0) :
    dw (expFis f) = expFis f * dw f := by
  apply PowerSeries.ext
  intro n
  rw [leeDw,igualHasta hf (Nat.le_succ n),← leeDw,dwParcial,coeff_mul,coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have he := Finset.mem_antidiagonal.mp hp
  rw [igualHasta hf (show p.1 ≤ n by omega)]

theorem dwLado (p : PolVW) :
    X*dw (lado p) = C PolVW (parcialW p) * (invEje p - 1 + X*C PolVW p) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul,map_add,map_sub,invEje,coeff_mk]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,leeDw,lado,coeff_mk,coeff_one,
      if_neg (Nat.succ_ne_zero n),coeff_C]
    cases n with
    | zero => simp
    | succ k =>
      have hu : escP (((k+3:ℕ):ℝ)⁻¹) * ((k+3:ℕ):PolVW) = 1 := by
        have hn : ((k+3:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+2)
        rw [← map_natCast escP, ← map_mul, inv_mul_cancel₀ hn,map_one]
      simp only [map_neg,parcialPor,parcialEsc,zero_mul,zero_add,parcialPot,
        if_neg (Nat.succ_ne_zero k),sub_zero,add_zero]
      rw [← mul_assoc,← mul_assoc,hu]
      simp [Nat.succ_eq_add_one]
      ring


def oscilacion : Formal := X * C PolVW varW

theorem diferencialInv (p : PolVW) :
    dw (invEje p) = -X * C PolVW (parcialW p) * invEje p ^ 2 := by
  have h := congrArg dw (invDerecho p)
  rw [dwPor,dwUno,show dw (eje p) = X*C PolVW (parcialW p) by
      rw [eje,map_add,dwUno,dwPor,dwX,dwConst]; ring] at h
  calc
    _ = dw (invEje p) * (eje p*invEje p) := by rw [invDerecho,mul_one]
    _ = (X*C PolVW (parcialW p)*invEje p + eje p*dw (invEje p)) * invEje p -
        X*C PolVW (parcialW p)*invEje p^2 := by ring
    _ = _ := by rw [h]; ring

theorem diferenciaInversas :
    invEje (varV+varW) - invEje (varV-varW) = -2*oscilacion*inversoVW := by
  have hd : eje (varV-varW) - eje (varV+varW) = -2*oscilacion := by
    unfold eje oscilacion
    rw [map_add,map_sub]
    ring
  rw [← hd,inversoVW]
  generalize varV+varW = p
  generalize varV-varW = q
  calc
    _ = (eje q * invEje q)*invEje p - (eje p * invEje p)*invEje q := by
      rw [invDerecho,invDerecho,one_mul,one_mul]
    _ = _ := by ring

theorem dwAccion :
    X*(dw accionVW - 2*C PolVW varW) = -2*oscilacion*inversoVW := by
  rw [accionVW,map_add,mul_sub,mul_add,dwLado,dwLado,← diferenciaInversas]
  simp only [map_add,map_sub,parcialV,parcialVar,map_zero,map_one]
  ring

theorem dwInverso : dw inversoVW = 2*X*oscilacion*inversoVW^2 := by
  calc
    _ = -X*inversoVW*(invEje (varV+varW) - invEje (varV-varW)) := by
      unfold inversoVW
      rw [dwPor,diferencialInv,diferencialInv]
      simp only [map_add,map_sub,parcialV,parcialVar,map_zero,map_one]
      ring
    _ = _ := by rw [diferenciaInversas]; ring

theorem centroCuadrado : (centroVW^2-oscilacion^2)*inversoVW = 1 := by
  have h : centroVW^2-oscilacion^2 = eje (varV+varW) * eje (varV-varW) := by
    unfold centroVW eje oscilacion
    rw [map_add,map_sub]
    ring
  rw [h,inversoVW,mul_mul_mul_comm,invDerecho,invDerecho,one_mul]

def gaussV (f : Formal) := X*(dv f - C PolVW (4*varV)*f)
def gaussW (f : Formal) := X*(dw f - C PolVW (2*varW)*f)
def masa (h : ℕ) := expFis accionVW * inversoVW^h

theorem masaSuc (h : ℕ) : masa (h+1) = masa h * inversoVW := by
  rw [masa,masa,pow_succ,mul_assoc]

theorem relacion (h : ℕ) :
    (centroVW^2-oscilacion^2)*masa (h+1) = masa h := by
  rw [masaSuc,mul_left_comm,centroCuadrado,mul_one]

theorem dvMasa (h : ℕ) :
    gaussV (masa h) =
      2*centroVW*((1-(h:Formal)*X^2)*masa (h+1) - masa h) := by
  unfold gaussV masa
  rw [dvPor,dvExpFis inicialAccion,map_mul,map_ofNat]
  have h₀ : X*dv accionVW = 2*centroVW*(inversoVW-1) + X*(4*C PolVW varV) := by
    rw [← dAccion,mul_sub,sub_add_cancel]
  cases h with
  | zero =>
    rw [pow_zero,dvUno]
    linear_combination expFis accionVW * h₀
  | succ h =>
    rw [dvPot,dInverso]
    linear_combination expFis accionVW * inversoVW^(h+1) * h₀

theorem dwMasa (h : ℕ) :
    gaussW (masa h) =
      -2*oscilacion*(1-(h:Formal)*X^2)*masa (h+1) := by
  unfold gaussW masa
  rw [dwPor,dwExp inicialAccion,map_mul,map_ofNat]
  have h₀ : X*dw accionVW = -2*oscilacion*inversoVW + X*(2*C PolVW varW) := by
    rw [← dwAccion,mul_sub,sub_add_cancel]
  cases h with
  | zero =>
    rw [pow_zero,dwUno]
    linear_combination expFis accionVW * h₀
  | succ h =>
    rw [dwPot,dwInverso]
    linear_combination expFis accionVW * inversoVW^(h+1) * h₀

theorem centroV (h : ℕ) :
    gaussV (centroVW*masa h) = X^2*masa h + centroVW*gaussV (masa h) := by
  have hc : dv centroVW = X := derivEje varV Polynomial.derivative_X
  unfold gaussV
  rw [dvPor,hc]
  ring

theorem centroW (h : ℕ) :
    gaussW (oscilacion*masa h) = X^2*masa h + oscilacion*gaussW (masa h) := by
  have hc : dw oscilacion = X := by
    rw [oscilacion,dwPor,dwX,dwConst,parcialVar,map_one,zero_mul,zero_add,mul_one]
  unfold gaussW
  rw [dwPor,hc]
  ring

theorem combinada (h : ℕ) :
    (1-(h:Formal)*X^2) *
      (gaussV (centroVW*masa (h+1)) + gaussW (oscilacion*masa (h+1))) -
        gaussW (oscilacion*masa h) =
    2*((1-(h:Formal)*X^2)*((1-(h:Formal)*X^2)*masa (h+1))) -
      (2*((1-(h:Formal)*X^2)*masa h) + X^2*masa h) := by
  rw [centroV,centroW,centroW,dvMasa,dwMasa,dwMasa]
  push_cast
  linear_combination 2*(1-(h:Formal)*X^2)*(1-((h:Formal)+1)*X^2)*relacion (h+1)
    - 2*(1-(h:Formal)*X^2)*relacion h


open ReinasUnica (Aux)

/-- Promediar coeficiente a coeficiente con u = ω². -/
def media : Formal →+ Aux where
  toFun f := PowerSeries.mk fun g => (leeW (2*g) f : ℂ)
  map_zero' := by
    apply PowerSeries.ext
    intro g
    simp [leeW,wick_cero]
  map_add' f g := by
    apply PowerSeries.ext
    intro k
    simp [leeW,wick_suma]

theorem leeMedia (f : Formal) (g : ℕ) :
    coeff ℂ g (media f) = (leeW (2*g) f : ℂ) :=
  coeff_mk g (fun k => (leeW (2*k) f : ℂ))

theorem mediaX (f : Formal) : media (X^2*f) = X * media f := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    rw [leeMedia]
    simp only [leeW,Nat.mul_zero,coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,
      constantCoeff_X,zero_pow (by decide : 2 ≠ 0),zero_mul,wick_cero,Complex.ofReal_zero]
  | succ k =>
    rw [leeMedia,coeff_succ_X_mul,leeMedia,show 2*(k+1) = 2*k+2 by omega]
    simp only [leeW,leeExpX]

theorem mediaFactor (f : Formal) (h : ℕ) :
    media ((1-(h:Formal)*X^2)*f) = (1-(h:Aux)*X)*media f := by
  rw [sub_mul,one_mul,map_sub,mul_assoc,← nsmul_eq_mul,map_nsmul,mediaX,nsmul_eq_mul]
  ring

theorem mediaV (f : Formal) : media (gaussV f) = 0 := by
  apply PowerSeries.ext
  intro g
  rw [leeMedia,gaussV,ibpSerie,Complex.ofReal_zero,map_zero]

theorem mediaW (f : Formal) : media (gaussW f) = 0 := by
  apply PowerSeries.ext
  intro g
  rw [leeMedia,gaussW,map_zero]
  unfold leeW
  cases 2*g with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,
      wick_cero,Complex.ofReal_zero]
  | succ k => rw [coeff_succ_X_mul,map_sub,leeDw,coeff_C_mul,partesW,Complex.ofReal_zero]

theorem mediaMasa (h : ℕ) : media (masa h) = Fuente.sin h := rfl

theorem ordinariaBruta (h : ℕ) :
    2*((1-(h:Aux)*X)*((1-(h:Aux)*X)*Fuente.sin (h+1))) =
      2*((1-(h:Aux)*X)*Fuente.sin h) + X*Fuente.sin h := by
  have e := congrArg media (combinada h)
  simp only [map_sub,mediaFactor,map_add,mediaV,mediaW,add_zero,mul_zero,sub_zero,
    two_mul,mediaX,mediaMasa] at e
  simpa only [two_mul] using (sub_eq_zero.mp e.symm)

/-- La rama ordinaria mantiene su propio denominador. El mismo factor
de normalización se cancela en todos los grados. -/
theorem ordinariaNormal (h : ℕ) :
    2*((1-(h:Aux)*X)*((1-(h:Aux)*X)*Fuente.normal (h+1))) =
      2*((1-(h:Aux)*X)*Fuente.normal h) + X*Fuente.normal h := by
  unfold Fuente.normal
  linear_combination (Fuente.sin 0)⁻¹ * ordinariaBruta h


theorem normalUno : 2*Fuente.normal 1 = 2 + X := by
  simpa [Fuente.normalCero] using ordinariaNormal 0

theorem normalDos :
    4*(Fuente.normal 2 - 2*(X*Fuente.normal 2) + X*(X*Fuente.normal 2)) =
      4 - X*X := by
  have h : 2*((1-X)*((1-X)*Fuente.normal 2)) =
      2*((1-X)*Fuente.normal 1)+X*Fuente.normal 1 := by
    simpa using ordinariaNormal 1
  linear_combination 2*h + (2-X)*normalUno

theorem coefUno (g : ℕ) : coeff ℂ (g+2) (Fuente.normal 1) = 0 := by
  have h := congrArg (coeff ℂ (g+2)) normalUno
  rw [← map_ofNat (C ℂ) 2, coeff_C_mul, map_add, coeff_succ_C, coeff_X,
      if_neg (show g+2 ≠ 1 by omega),add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem inicialDos : coeff ℂ 0 (Fuente.normal 2) = 1 := by
  have h := congrArg (coeff ℂ 0) normalDos
  rw [← map_ofNat (C ℂ) 4,coeff_C_mul,map_add,map_sub,two_mul,map_add,coeff_zero_X_mul,
    coeff_zero_X_mul,map_sub,coeff_zero_C,coeff_zero_X_mul] at h
  linear_combination h / 4

theorem unoDos : coeff ℂ 1 (Fuente.normal 2) = 2 := by
  have h := congrArg (coeff ℂ (0+1)) normalDos
  rw [← map_ofNat (C ℂ) 4,coeff_C_mul,map_add,map_sub,two_mul,map_add,coeff_succ_X_mul,
    coeff_succ_X_mul,coeff_zero_X_mul,map_sub,coeff_succ_C,coeff_succ_X_mul,coeff_zero_X,
    inicialDos] at h
  linear_combination h / 4

theorem pasoDos (g : ℕ) :
    4*(coeff ℂ (g+2) (Fuente.normal 2) - 2*coeff ℂ (g+1) (Fuente.normal 2) +
       coeff ℂ g (Fuente.normal 2)) = -(if g = 0 then 1 else 0) := by
  have h := congrArg (coeff ℂ (g+1+1)) normalDos
  rw [← map_ofNat (C ℂ) 4,coeff_C_mul,map_add,map_sub,two_mul,map_add,coeff_succ_X_mul,
    coeff_succ_X_mul,coeff_succ_X_mul,map_sub,coeff_succ_C,coeff_succ_X_mul,coeff_X] at h
  simpa [two_mul] using h

theorem coefDos (g : ℕ) :
    coeff ℂ (g+1) (Fuente.normal 2) = (3*((g:ℂ)+1)+5)/4 := by
  induction g using Nat.twoStepInduction with
  | zero => rw [Nat.zero_add,unoDos]; norm_num
  | one =>
    have h := pasoDos 0
    rw [if_pos rfl,Nat.zero_add,Nat.zero_add,inicialDos,unoDos] at h
    push_cast
    linear_combination h / 4
  | more g hg h1 =>
    have h := pasoDos (g+1)
    rw [if_neg (Nat.succ_ne_zero _),hg,h1] at h
    push_cast at h ⊢
    linear_combination h / 4


section Ramas

open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior ReinasFibras.Insercion
open ReinasC2Catalogo ReinasC2Conjunto
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasRecorte ReinasCorrespondencia ReinasInserta ReinasExtraccion ReinasOperador
open ReinasFibras.Tubo

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- En orden de inserción uno se conservan las dos masas del cotejo.
También sirve para la frontera del resto triangular de cualquier orden. -/
def ordinaria (d v : ℂ) : ℕ → ℂ
  | 0 => d
  | 1 => 2*d-v
  | g+2 => (d-v) * ((3*((g:ℂ)+2)+5)/4)

/-- Diferencia entre la parte factorial y la ordinaria antes de
multiplicar por la serie del fondo marcado. -/
def contacto (d v : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => -d
  | g+2 => -(d-v) * ((3*((g:ℂ)+2)+1)/4)

open ReinasC2Campo.Marca (firma observa abreCentro)

/-- La marca libre es la componente ya identificada en la suma sin sitios.
Se conserva su término cúbico en grado uno. -/
theorem fondoMarcado : Fuente.dif 0 = PowerSeries.mk firma * Fuente.sin 0 := by
  apply PowerSeries.ext
  intro g
  rw [Fuente.dif,Fuente.sin,coeff_mk,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  match g with
  | 0 => simp [diferenciaCero,firma]
  | 1 => simp [ReinasDiscos.valorUno,firma,brutoInicial,Finset.sum_range_succ]
  | g+2 =>
    rw [observa,abreCentro]
    exact ReinasC2Conjunto.Marca.sinSitios (g+2) (g+1) (by omega) (by omega)

theorem escalaMarcada (g : ℕ) :
    coeff ℂ g Fuente.escala = (if g = 0 then 1 else 0) + firma g := by
  rw [Fuente.escala,Fuente.delta,fondoMarcado,mul_assoc,
    PowerSeries.mul_inv_cancel _ Fuente.regular,mul_one,map_add,coeff_one,coeff_mk]

def marcada (d v : ℂ) (g : ℕ) :=
  ∑ i ∈ range (g+1), contacto d v i * ((if g-i = 0 then 1 else 0) + firma (g-i))

theorem fuenteU (k i g : ℕ) :
    Choques.precio Y Fuente.normal k i g =
      ordinaria (Cotejo.dobles Y k i) (Cotejo.repetidas Y k i) g := by
  rw [Choques.precio,Local.localiza,Choques.vacantes,Fuente.normalCero]
  change Cotejo.dobles Y k i * coeff ℂ g (Fuente.normal 2) -
      Cotejo.repetidas Y k i * (coeff ℂ g 1 - 2*coeff ℂ g (Fuente.normal 1) +
        coeff ℂ g (Fuente.normal 2)) = _
  match g with
  | 0 =>
    have hp := congrArg (coeff ℂ 0) normalUno
    rw [two_mul,map_add,map_add,coeff_zero_X,← map_ofNat (PowerSeries.C ℂ) 2,coeff_zero_C] at hp
    rw [ordinaria,coeff_zero_one,inicialDos,two_mul,hp]
    ring
  | 1 =>
    have hp := congrArg (coeff ℂ (0+1)) normalUno
    rw [two_mul,map_add,map_add,coeff_one_X,← map_ofNat (PowerSeries.C ℂ) 2,coeff_succ_C] at hp
    rw [ordinaria,coeff_one,if_neg (by decide : 1 ≠ 0),unoDos,two_mul,hp]
    ring
  | g+2 =>
    rw [ordinaria,coeff_one,if_neg (by omega : g+2 ≠ 0),coefUno,coefDos (g+1)]
    push_cast
    ring

theorem diferencia (k i g : ℕ) :
    Choques.precio Y Fuente.fact k i g - Choques.precio Y Fuente.normal k i g =
      contacto (Cotejo.dobles Y k i) (Cotejo.repetidas Y k i) g := by
  rw [fuenteU]
  cases g with
  | zero =>
    rw [Choques.precio,Fuente.factUno (by decide : 0 ≤ 1),Fuente.factUno (by decide : 1 ≤ 1),
      Fuente.factDos,coeff_zero_one,Local.localiza,ordinaria,contacto,Cotejo.dobles]
    ring
  | succ g =>
    rw [Choques.positivo Y k i _ (Nat.succ_ne_zero _),← Choques.soloDos,
        Local.localiza,Choques.vacantes,Cotejo.dobles,Cotejo.repetidas]
    cases g <;> rw [ordinaria,contacto] <;> ring

theorem fuenteV (k i g : ℕ) :
    Choques.precio Y Compresion.marcaNormal k i g =
      marcada (Cotejo.dobles Y k i) (Cotejo.repetidas Y k i) g := by
  have h : Choques.serie Y Compresion.marcaNormal k i =
      (Choques.serie Y Fuente.fact k i - Choques.serie Y Fuente.normal k i) *
       Fuente.escala := by
    have hc := Choques.sumaFuentes Y k i
    rw [← Choques.factorial] at hc
    linear_combination hc
  rw [← Choques.leeSerie,h,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,marcada]
  exact sum_congr rfl fun j _ => by
    rw [map_sub,Choques.leeSerie,Choques.leeSerie,diferencia,escalaMarcada]

def primera (G : ℕ) : Prop :=
  (∀ g ≤ G, 2 ≤ g →
    ordinaria (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g = Ramas.ordinaria Y g) ∧
  (∀ g ≤ G, 2 ≤ g →
    marcada (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g = Ramas.marcada Y g)

theorem inicial (G : ℕ) : primera Y G ↔ Ramas.inicial Y G := by
  rw [← Ramas.identifica,← Cotejo.inicial]
  have hu (g : ℕ) (hg : 2 ≤ g) :
      Primeras.ordinario Y g = Ramas.ordinaria Y g := by
    rw [← Ramas.ordinariaExacta,Primeras.ordinario,Red.sinAro Y 0 0 g hg]
    rfl
  have he : (∀ g ≤ G, 2 ≤ g →
       ordinaria (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g = Ramas.ordinaria Y g) ↔
      Primeras.sinMarca Y G := by
    unfold Primeras.sinMarca
    exact forall_congr' fun g => forall_congr' fun _ => forall_congr' fun hg => by
      rw [fuenteU,hu g hg]
  unfold primera
  rw [he]
  have hv : (∀ g ≤ G, 2 ≤ g →
       marcada (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g = Ramas.marcada Y g) ↔
      ∀ g ≤ G, 2 ≤ g →
        Choques.precio Y Compresion.marcaNormal 0 0 g = Primeras.conMarca Y g := by
    simp only [fuenteV,Ramas.marcadaExacta]
  rw [hv]
  exact ⟨fun h => ⟨h.1,(Primeras.equivalencia Y h.1).mpr h.2⟩,
    fun h => ⟨h.1,(Primeras.equivalencia Y h.1).mp h.2⟩⟩


/-- Se usa exactamente el recorte del catálogo, incluidos los dos restos
triangulares a partir del segundo orden de inserción. -/
def rama : Prop :=
    (1 < ordenInsercion J n → primera Y (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal
         (Red.podadoU Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → Triangulo.resto Y (Pares.marcada Y) Compresion.marcaNormal
         (Red.podadoV Y a g) a g = 0)

theorem ramaIff : rama Y ↔ EntradaRed.reducida Y := by
  simp only [rama,EntradaRed.reducida,inicial]

/-- Misma rama física para todo el tubo, con la suma sobre todas las hijas. -/
def condicion : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, ReinasFirmada.TieneTubo Z A →
      rama Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, rama (Z.hija d hd)

theorem inserciones : condicion ↔ ReinasC2Catalogo.Inserciones := by
  simp only [condicion,ReinasC2Catalogo.Inserciones,ramaIff]

theorem fila (h : condicion) : ReinasTasas.FilaCuarta 3 :=
  ReinasC2Conjunto.convierte (ReinasC2Respuesta.inserciones.mp
    (ReinasC2Catalogo.inserciones.mp (inserciones.mp h)))

end Ramas


section Exterior

open ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo

/-- Defecto logarítmico de la fila exterior. Se establece la positividad
antes de tomar el logaritmo y se mantienen todas las columnas admisibles. -/
theorem defectoExterior (h : condicion) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∀ (π : OrdenFila n) (t : ℕ) (ht : t < n), t < parada b n → ∀ z,
          ParcialLegal π t z →
          sinSalida π ((para (procesoFisico Λlazos m 3 n) b ρ).F π) t z →
          (procesoFisico Λlazos m 3 n).desvio π t z < ρ →
          0 < ReinasTasas.fila 3 m b ρ π t ht z ∧
          |Real.log (ReinasTasas.fila 3 m b ρ π t ht z)| ≤ C / (n:ℝ)^4 := by
  obtain ⟨ρ₀,hρ₀,hρ⟩ := ReinasC2Articulo.Insercion.fila h b hb hb'
  refine ⟨ρ₀,hρ₀,fun ρ hp hle => ?_⟩
  obtain ⟨m₀,hm₀⟩ := hρ ρ hp hle
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨C,hC,N,hN⟩ := hm₀ m hm
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C)
  refine ⟨2*C,by positivity,max M N,?_⟩
  intro n hn hn' π t ht ht' z hz hs hd
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn')
  have hmn : (M:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left M N) hn)
  have hu : (n:ℝ) ≤ (n:ℝ)^4 := le_self_pow₀ hn₁ (by decide)
  have ha : C/(n:ℝ)^4 ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^4)).mpr
    linarith only [hM,hmn,hu]
  have hf := hN n (le_trans (le_max_right M N) hn) hn' π t ht ht' z hz hs hd
  have he : ReinasInserta.Encierra (ReinasTasas.fila 3 m b ρ π t ht z)
      0 (2*(C/(n:ℝ)^4)) := by
    simpa only [ReinasInserta.Encierra,zero_sub,zero_add] using ReinasInserta.filaExp ha hf
  simpa only [sub_zero,← mul_div_assoc] using ReinasInserta.encierraIff.mp he

end Exterior

end
end ReinasC2Articulo.Insercion
