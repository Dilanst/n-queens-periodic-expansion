import GaussR6G

/-! Comparación con el momento factorial: las formas de los nudos dan la acción, los sustitutos de las
líneas dan las inversas de los dos ejes y la marca da la mitad de su suma. -/
namespace FilasR6.Gau
open Finset MvPolynomial
open ReinasMarca ReinasC2Radios.Wick
open ReinasCoste (pesoNudo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev xF : Formal := PowerSeries.X
abbrev cF : PolVW →+* Formal := PowerSeries.C PolVW

/-- Cambio de escala de la variable. -/
def escala (a : ℝ) : Formal →+* Formal := PowerSeries.rescale (escP a)

theorem leeEscala (a : ℝ) (n : ℕ) (f : Formal) :
    PowerSeries.coeff PolVW n (escala a f) = escP a^n * PowerSeries.coeff PolVW n f :=
  PowerSeries.coeff_rescale _ _ _

theorem escalaC (a : ℝ) (p : PolVW) : escala a (cF p) = cF p := by
  apply PowerSeries.ext
  intro n
  rw [leeEscala,PowerSeries.coeff_C]
  split
  · next h => rw [h,pow_zero,one_mul]
  · rw [mul_zero]

theorem escalaX (a : ℝ) : escala a xF = cF (escP a) * xF := PowerSeries.rescale_X _

theorem formaMas : forma 1 = varV + varW := by simp [forma,varV,varW]
theorem formaMenos : forma (-1) = varV - varW := by simp [forma,varV,varW,sub_eq_add_neg]

section Ejes
variable (a : ℝ) (RL CL : Finset Lin)

def ampT (x : Lin) : ℝ := if x ∈ RL ∪ CL then a else 0
def pendT (x : Lin) : ℝ := if x ∈ RL then 1 else -1
/-- La inversa del eje de una línea, como en la tabla física. -/
def ejeT (x : Lin) : Formal :=
  if x ∈ RL then invEje (varV+varW) else if x ∈ CL then invEje (varV-varW) else 1

local notation "θ" => formas (ampT a RL CL) (pendT RL)
local notation "φ" => linT (ampT a RL CL) (pendT RL)

theorem formasC (c : Tau) : θ (C c) = PowerSeries.map escP c := eval₂Hom_C _ _ _
theorem formasX (p : Pto) : θ (X p) = cF (φ p.2) := eval₂Hom_X' _ _ _
theorem formasT : θ (C tau) = xF := by rw [formasC]; exact PowerSeries.map_X _
theorem formasCte (y : ℝ) : θ (C (cte y)) = cF (escP y) := by
  rw [formasC]; exact PowerSeries.map_C _ _

theorem ejeInverso (x : Lin) : (1 + xF * cF (φ x)) * escala a (ejeT RL CL x) = 1 := by
  have h (p : PolVW) : (1 + xF * cF (escP a * p)) * escala a (invEje p) = 1 := by
    have e := congrArg (escala a) (invDerecho p)
    rw [map_mul,map_one,ReinasMarca.eje,map_add,map_one,map_mul,escalaX,escalaC] at e
    rw [map_mul cF]
    linear_combination e
  unfold linT ampT pendT ejeT
  by_cases h1 : x ∈ RL
  · rw [if_pos (mem_union_left _ h1),if_pos h1,if_pos h1,formaMas,h]
  by_cases h2 : x ∈ CL
  · rw [if_pos (mem_union_right _ h2),if_neg h1,if_neg h1,if_pos h2,formaMenos,h]
  · rw [if_neg (fun h => (mem_union.mp h).elim h1 h2),if_neg h1,if_neg h1,if_neg h2]
    simp

variable {Z : Type} [CommRing Z] (q : Formal →+* Z) {m : ℕ} (hq : q xF^m = 0)

include hq in
theorem invForma (p : Pto) : q (θ (inv tau m (X p))) = q (escala a (ejeT RL CL p.2)) := by
  have h1 := mul_neg_geom_sum (-(xF * cF (φ p.2))) m
  rw [sub_neg_eq_add] at h1
  have h2 := congrArg q h1
  have h0 : q ((-(xF * cF (φ p.2)))^m) = 0 := by
    rw [map_pow,map_neg,map_mul,neg_pow,mul_pow,hq,zero_mul,mul_zero]
  rw [map_mul,map_sub,h0,map_one,sub_zero] at h2
  have h3 := congrArg q (ejeInverso a RL CL p.2)
  rw [map_mul,map_one] at h3
  have e : θ (inv tau m (X p)) = ∑ i ∈ range m, (-(xF * cF (φ p.2)))^i := by
    unfold inv
    simp only [map_sum,map_pow,map_neg,map_mul,formasT,formasX]
  rw [e]
  linear_combination q (escala a (ejeT RL CL p.2)) * h2 -
    q (∑ i ∈ range m, (-(xF * cF (φ p.2)))^i) * h3

/-- Los nudos de una línea, ya con sus dos clases juntas. -/
def fila (B : ℕ) (p : PolVW) : Formal := ∑ l ∈ Icc 3 B, cF (escP (pesoNudo l) * p^l) * xF^(l-2)

theorem formasPot (S : Finset Lin) (B : ℕ) : θ (pot cte tau S B) = ∑ x ∈ S, fila B (φ x) := by
  unfold pot fila
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [C_mul,C_mul,C_sub,C_pow,C_pow]
  simp only [map_add,map_mul,map_sub,map_pow,formasT,formasX,formasCte]
  ring

theorem leeFila {B n : ℕ} (hn : n+2 ≤ B) (p : PolVW) : PowerSeries.coeff PolVW n (fila B p) =
    if n = 0 then 0 else escP (pesoNudo (n+2)) * p^(n+2) := by
  unfold fila
  rw [map_sum]
  have h (l : ℕ) : PowerSeries.coeff PolVW n (cF (escP (pesoNudo l) * p^l) * xF^(l-2)) =
      if n = l-2 then escP (pesoNudo l) * p^l else 0 := PowerSeries.coeff_C_mul_X_pow _ _ _
  simp only [h]
  split
  · next hz =>
    refine sum_eq_zero fun l hl => if_neg ?_
    have := (mem_Icc.mp hl).1
    omega
  · next hz =>
    rw [sum_eq_single (n+2)]
    · rw [if_pos (by omega)]
    · intro l hl hne
      have := (mem_Icc.mp hl).1
      rw [if_neg (by omega)]
    · intro hl
      exact absurd (mem_Icc.mpr ⟨by omega,hn⟩) hl

variable {s : ℕ} (hs : (s:ℝ) * a^2 = 1)

include hs in
theorem filaLado {B n : ℕ} (hn : n+2 ≤ B) (p : PolVW) :
    PowerSeries.coeff PolVW n ((s:Formal) * fila B (escP a * p)) =
      PowerSeries.coeff PolVW n (escala a (lado p)) := by
  rw [leeNatPor,leeFila hn,leeEscala,lado,PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k)]
    have h1 : escP (pesoNudo (k+3)) = (-1)^k * escP (((k+3:ℕ):ℝ)⁻¹) := by
      have h : pesoNudo (k+3) = (-1)^k * ((k+3:ℕ):ℝ)⁻¹ := by
        rw [← pesoPor,mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (k+2)),mul_one]
      rw [h,map_mul,map_pow,map_neg,map_one]
    have h2 : (s:PolVW) * escP a^2 = 1 := by
      rw [← map_natCast escP,← map_pow,← map_mul,hs,map_one]
    change (s:PolVW) * (escP (pesoNudo (k+3)) * (escP a * p)^(k+3)) =
      escP a^(k+1) * -(escP (((k+3:ℕ):ℝ)⁻¹) * (-p)^(k+3))
    rw [h1,neg_pow p,mul_pow]
    linear_combination (-1)^k * escP (((k+3:ℕ):ℝ)⁻¹) * escP a^(k+1) * p^(k+3) * h2

theorem anula {n : ℕ} {f g : Formal} (hq : q xF^n = 0) (h : ∀ k < n, PowerSeries.coeff PolVW k f =
    PowerSeries.coeff PolVW k g) : q f = q g := by
  obtain ⟨c,hc⟩ : xF^n ∣ f - g := PowerSeries.X_pow_dvd_iff.mpr fun k hk => by
    rw [map_sub,h k hk,sub_self]
  rw [← sub_eq_zero,← map_sub,hc,map_mul,map_pow,hq,zero_mul]

variable {S : Finset Lin} (hR : RL ⊆ S) (hC : CL ⊆ S) (hD : Disjoint RL CL)
  (nR : RL.card = s) (nC : CL.card = s) {B : ℕ} (hB : m+1 ≤ B)

include hq hs hR hC hD nR nC hB in
theorem potAccion : q (θ (pot cte tau S B)) = q (escala a accionVW) := by
  have h : θ (pot cte tau S B) =
      (s:Formal) * fila B (escP a * (varV+varW)) + (s:Formal) * fila B (escP a * (varV-varW)) := by
    rw [formasPot,← sum_subset (union_subset hR hC) (fun x _ hx => ?_),sum_union hD]
    · congr 1
      · rw [← nR,← nsmul_eq_mul,← sum_const]
        refine sum_congr rfl fun x hx => ?_
        rw [linT,ampT,pendT,if_pos (mem_union_left _ hx),if_pos hx,formaMas]
      · rw [← nC,← nsmul_eq_mul,← sum_const]
        refine sum_congr rfl fun x hx => ?_
        rw [linT,ampT,pendT,if_pos (mem_union_right _ hx),
          if_neg (Finset.disjoint_right.mp hD hx),formaMenos]
    · unfold fila linT ampT
      refine sum_eq_zero fun l hl => ?_
      have := (mem_Icc.mp hl).1
      rw [if_neg hx,map_zero,zero_mul,zero_pow (by omega),mul_zero,map_zero,zero_mul]
  rw [h]
  refine anula q hq fun k hk => ?_
  rw [accionVW,map_add,map_add,map_add,filaLado a hs (by omega),filaLado a hs (by omega)]

include hq hs hR hC hD nR nC hB in
theorem exAccion : q (θ (exN cte tau S B)) = q (escala a (expFis accionVW)) := by
  have h1 : q (escala a (expFis accionVW)) = q (escala a (parcialExp accionVW B)) :=
    anula q hq fun k hk => by rw [leeEscala,leeEscala,igualHasta inicialAccion (by omega : k ≤ B)]
  rw [h1]
  unfold exN expo parcialExp
  simp only [map_sum,map_mul,map_pow,formasCte,potAccion a RL CL q hq hs hR hC hD nR nC hB]
  refine sum_congr rfl fun k _ => ?_
  rw [show escala a (esc ((k.factorial:ℝ)⁻¹)) = cF (escP ((k.factorial:ℝ)⁻¹)) from escalaC a _]

/-! ### Productos de líneas y lectura final -/

variable (k : Lin → ℕ) {h : ℕ} (kR : ∑ x ∈ RL, k x = h) (kC : ∑ x ∈ CL, k x = h)

include hR hC hD kR kC in
theorem prodEjes : ∏ x ∈ S, ejeT RL CL x ^ k x = inversoVW^h := by
  rw [← prod_subset (union_subset hR hC) (fun x _ hx => by
      rw [ejeT,if_neg (fun hh => hx (mem_union_left _ hh)),if_neg (fun hh => hx (mem_union_right _ hh)),
        one_pow]),prod_union hD,
    productoEnEje (q:=ejeT RL CL) (qR:=invEje (varV+varW)) (fun x hx => if_pos hx) kR,
    productoEnEje (q:=ejeT RL CL) (qR:=invEje (varV-varW)) (fun x hx => by
      rw [ejeT,if_neg (Finset.disjoint_right.mp hD hx),if_pos hx]) kC,inversoVW,mul_pow]

include hq in
theorem formasP (x : Lin) : q (θ (pT tau m x)) = q xF * q (escala a (ejeT RL CL x)) := by
  rw [pT,map_mul,map_mul,formasT,invForma a RL CL q hq]

include hq hR hC hD kR kC in
theorem formasProd : q (θ (∏ x ∈ S, pT tau m x ^ k x)) =
    q xF^(∑ x ∈ S, k x) * q (escala a (inversoVW^h)) := by
  rw [← prodEjes RL CL hR hC hD k kR kC]
  simp only [map_prod,map_pow,formasP a RL CL q hq,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]

/-- Lo que lee una congruencia de orden 2g+n+1 después de n factores de la variable. -/
theorem leeFormas {G : MvPolynomial Pto Tau} (hG : G ∈ supported Tau deNudo) (g n : ℕ) (E : Formal)
    (hE : xF^(2*g+n+1) ∣ θ G - xF^n * escala a E) :
    PowerSeries.coeff ℝ (2*g+n) (gaussL (qT cte tau (dato (ampT a RL CL) (pendT RL))) G) =
      a^(2*g) * leeW (2*g) E := by
  have e := PowerSeries.X_pow_dvd_iff.mp hE (2*g+n) (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero,PowerSeries.coeff_X_pow_mul,leeEscala] at e
  rw [valorFormas _ _ _ hG,leeW,e,← map_pow,wickEsc,leeW]

theorem enNudo {x : Lin} : (X (Modo.nudo,x) : MvPolynomial Pto Tau) ∈ supported Tau deNudo :=
  X_mem_supported.mpr (Or.inl rfl)
theorem enLibre {x : Lin} : (X (Modo.libre,x) : MvPolynomial Pto Tau) ∈ supported Tau deNudo :=
  X_mem_supported.mpr (Or.inr rfl)
theorem enC (c : Tau) : (C c : MvPolynomial Pto Tau) ∈ supported Tau deNudo :=
  (supported Tau deNudo).algebraMap_mem c
theorem enInv {p : MvPolynomial Pto Tau} (hp : p ∈ supported Tau deNudo) :
    inv tau m p ∈ supported Tau deNudo :=
  Subalgebra.sum_mem _ fun _ _ => Subalgebra.pow_mem _ (Subalgebra.neg_mem _
    (Subalgebra.mul_mem _ (enC _) hp)) _
theorem enJota {p : MvPolynomial Pto Tau} (hp : p ∈ supported Tau deNudo) :
    jota tau m p ∈ supported Tau deNudo :=
  Subalgebra.sub_mem _ hp (Subalgebra.mul_mem _ hp (enInv hp))
theorem enEx : exN cte tau S B ∈ supported Tau deNudo := by
  unfold exN expo pot
  refine Subalgebra.sum_mem _ fun _ _ => Subalgebra.mul_mem _ (enC _) (Subalgebra.pow_mem _ ?_ _)
  exact Subalgebra.sum_mem _ fun _ _ => Subalgebra.sum_mem _ fun _ _ => Subalgebra.add_mem _
    (Subalgebra.mul_mem _ (enC _) (Subalgebra.pow_mem _ enNudo _))
    (Subalgebra.mul_mem _ (enC _) (Subalgebra.pow_mem _ enLibre _))
theorem enProd (D : Finset Lin) : (∏ x ∈ D, pT tau m x ^ k x) ∈ supported Tau deNudo :=
  Subalgebra.prod_mem _ fun _ _ => Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (enC _) (enInv enNudo)) _
theorem enResto (y : Lin) : restoMarca tau m S k y ∈ supported Tau deNudo := by
  refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (enProd k _) (Subalgebra.sub_mem _
    (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ enLibre (enInv enLibre)))
    (Subalgebra.mul_mem _ (enC _) (enJota enLibre)))) (Subalgebra.mul_mem _ (enC _)
    (Subalgebra.mul_mem _ (enProd k _) ?_))
  split
  · exact enJota enNudo
  · refine Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ ?_ (enInv enNudo))
    rw [show (2 : MvPolynomial Pto Tau) = C 2 by rw [map_ofNat]]
    exact enC 2

/-- El cociente por la potencia m de la variable. -/
theorem cociente (m : ℕ) (f g : Formal) (h : ∀ {Z : Type} [CommRing Z] (q : Formal →+* Z),
    q xF^m = 0 → q f = q g) : xF^m ∣ f - g := by
  let I : Ideal Formal := Ideal.span {xF^m}
  let q : Formal →+* Formal ⧸ I := Ideal.Quotient.mk I
  have hz : q xF ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (h q hz))

include hs hR hC hD nR nC kR kC in
/-- Sin marca: el valor de los sustitutos es el momento factorial. -/
theorem lecturaSin (g : ℕ) (hB : 2*g + ∑ x ∈ S, k x + 2 ≤ B) :
    PowerSeries.coeff ℝ (2*g + ∑ x ∈ S, k x) (gaussL (qT cte tau (dato (ampT a RL CL) (pendT RL)))
      (exN cte tau S B * ∏ x ∈ S, pT tau (2*g + ∑ x ∈ S, k x + 1) x ^ k x)) =
      a^(2*g) * leeW (2*g) (expFis accionVW * inversoVW^h) := by
  refine leeFormas a RL CL (Subalgebra.mul_mem _ enEx (enProd k _)) g _ _
    (cociente _ _ _ fun q hq => ?_)
  rw [map_mul,map_mul,exAccion a RL CL q hq hs hR hC hD nR nC (by omega),
    formasProd a RL CL q hq hR hC hD k kR kC,map_mul q,map_mul (escala a),map_mul q,map_pow q]
  ring

include hq in
/-- La marca sobre una línea, en términos de la inversa de su eje. -/
theorem formasResto (hk : ∀ x ∈ S, k x ≤ 1) {y : Lin} (hy : y ∈ S) :
    q xF * q (θ (restoMarca tau m S k y)) = q (θ (∏ x ∈ S, pT tau m x ^ k x)) *
      (q (escala a (ejeT RL CL y)) - 1 -
        (k y : Z) * (q xF^2 * q (escala a (ejeT RL CL y)))) := by
  set A := q (escala a (ejeT RL CL y)) with hA
  set f := q (cF (φ y)) with hf
  have hr : (1 + q xF * f) * A = 1 := by
    have e := congrArg q (ejeInverso a RL CL y)
    rwa [map_mul,map_add,map_mul,map_one] at e
  have hi1 : q (θ (inv tau m (X (Modo.nudo,y)))) = A := invForma a RL CL q hq _
  have hi2 : q (θ (inv tau m (X (Modo.libre,y)))) = A := invForma a RL CL q hq _
  have hx1 : q (θ (X (Modo.nudo,y))) = f := by rw [formasX]
  have hx2 : q (θ (X (Modo.libre,y))) = f := by rw [formasX]
  have hP : (∏ x ∈ S, pT tau m x ^ k x) = pT tau m y ^ k y * ∏ x ∈ S.erase y, pT tau m x ^ k x :=
    (mul_prod_erase S _ hy).symm
  have hp1 : q (θ (pT tau m y)) = q xF * A := formasP a RL CL q hq y
  unfold restoMarca jota
  rw [hP,C_pow]
  rcases show k y = 0 ∨ k y = 1 by have := hk y hy; omega with h0|h0
  · rw [h0,if_pos rfl]
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,hi1,hi2,hx1,hx2,hp1,formasT,pow_zero,one_mul,
      Nat.cast_zero,map_one]
    linear_combination -q (θ (∏ x ∈ S.erase y, pT tau m x ^ k x)) * hr
  · rw [h0,if_neg one_ne_zero]
    simp only [map_add,map_mul,map_sub,map_neg,map_pow,hi1,hi2,hx1,hx2,hp1,formasT,pow_one,
      Nat.cast_one,map_one,one_mul,map_ofNat]
    linear_combination (-(q xF * A) - q xF^3 * (1-A)) * q (θ (∏ x ∈ S.erase y, pT tau m x ^ k x)) * hr

include hs hR hC hD nR nC kR kC in
/-- Con marca: la suma sobre los ejes es el contacto menos el fondo. -/
theorem lecturaCon (hk : ∀ x ∈ S, k x ≤ 1) (g : ℕ) (hB : 2*g + ∑ x ∈ S, k x + 2 ≤ B) :
    PowerSeries.coeff ℝ (2*g + ∑ x ∈ S, k x) (gaussL (qT cte tau (dato (ampT a RL CL) (pendT RL)))
      (exN cte tau S B * (C (cte (a^2/2) * tau) *
        ∑ y ∈ RL ∪ CL, restoMarca tau (2*g + ∑ x ∈ S, k x + 1) S k y))) =
      a^(2*g) * (ReinasOperador.marca ReinasMarca.momento h g -
        leeW (2*g) (expFis accionVW * inversoVW^h)) := by
  rw [← leeContacto,← leeResta]
  refine leeFormas a RL CL (Subalgebra.mul_mem _ enEx (Subalgebra.mul_mem _ (enC _)
    (Subalgebra.sum_mem _ fun y _ => enResto k y))) g _ _ (cociente _ _ _ fun {Z} _ q hq => ?_)
  set n := ∑ x ∈ S, k x with hn
  set P := q (θ (∏ x ∈ S, pT tau (2*g+n+1) x ^ k x)) with hP
  set T := q xF with hT
  let U := q (escala a (invEje (varV+varW)))
  let V := q (escala a (invEje (varV-varW)))
  have hu (y : Lin) (hy : y ∈ RL) : q (escala a (ejeT RL CL y)) = U := by rw [ejeT,if_pos hy]
  have hv (y : Lin) (hy : y ∈ CL) : q (escala a (ejeT RL CL y)) = V := by
    rw [ejeT,if_neg (Finset.disjoint_right.mp hD hy),if_pos hy]
  have hlado (D : Finset Lin) (W : Z) (nD : D.card = s) (kD : ∑ x ∈ D, k x = h)
      (hW : ∀ y ∈ D, q (escala a (ejeT RL CL y)) = W) :
      ∑ y ∈ D, (q (escala a (ejeT RL CL y)) - 1 - (k y : Z) * (T^2 * q (escala a (ejeT RL CL y)))) =
        s * (W - 1) - h * (T^2 * W) := by
    rw [← nD,← kD,Nat.cast_sum,sum_mul,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_congr rfl fun y hy => by rw [hW y hy]
  have hsum : T * q (θ (∑ y ∈ RL ∪ CL, restoMarca tau (2*g+n+1) S k y)) =
      P * ((s:Z) * (U-1) - h * (T^2*U) + (s * (V-1) - h * (T^2*V))) := by
    rw [← hlado RL U nR kR hu,← hlado CL V nC kC hv,← sum_union hD,map_sum,map_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun y hy => formasResto a RL CL q hq k hk (union_subset hR hC hy)
  have hUV : U + V = 2 * (q (escala a centroVW) * q (escala a inversoVW)) := by
    have e := congrArg (fun f => q (escala a f)) sumaInversos
    simp only [map_add,map_mul,map_ofNat] at e
    rw [e,mul_assoc]
  have hP' : P = T^n * q (escala a (inversoVW^h)) := formasProd a RL CL q hq hR hC hD k kR kC
  let c := q (cF (escP a))
  let b := q (cF (escP (a^2/2)))
  have hc : (s:Z) * c^2 = 1 := by
    have e := congrArg (fun x => q (cF (escP x))) hs
    simpa only [map_mul,map_pow,map_natCast,map_one] using e
  have hb : 2 * b = c^2 := by
    have e : (2:ℝ) * (a^2/2) = a^2 := by ring
    have e := congrArg (fun x => q (cF (escP x))) e
    simpa only [map_mul,map_pow,map_ofNat] using e
  have hx : q (escala a xF) = c * T := by rw [escalaX,map_mul]
  have hE : q (θ (exN cte tau S B)) = q (escala a (expFis accionVW)) :=
    exAccion a RL CL q hq hs hR hC hD nR nC (by omega)
  have hbT : q (θ (C (cte (a^2/2) * tau))) = b * T := by
    rw [C_mul,map_mul,map_mul,formasCte,formasT]
  have hfin : q (θ (exN cte tau S B * (C (cte (a^2/2) * tau) *
      ∑ y ∈ RL ∪ CL, restoMarca tau (2*g+n+1) S k y))) = q (escala a (expFis accionVW)) * b *
        (P * ((s:Z) * (U-1) - h * (T^2*U) + (s * (V-1) - h * (T^2*V)))) := by
    rw [map_mul,map_mul,map_mul,map_mul,hE,hbT,← hsum]
    ring
  rw [hfin,hP']
  unfold integrando
  simp only [map_mul,map_sub,map_pow,map_natCast,hx]
  set E := q (escala a (expFis accionVW))
  set D := q (escala a centroVW)
  set I := q (escala a inversoVW)
  change _ = T^n * (E * D * I^(h+1) - (c*T)^2 * (h * (E * D * I^(h+1))) - E * I^h)
  have hsb : 2 * (s:Z) * b = 1 := by linear_combination (s:Z) * hb + hc
  linear_combination E * T^n * I^h * ((s:Z) * b - b * h * T^2) * hUV +
    E * T^n * I^h * (D * I - 1) * hsb - E * T^n * I^h * h * T^2 * D * I * hb

end Ejes
end
end FilasR6.Gau
