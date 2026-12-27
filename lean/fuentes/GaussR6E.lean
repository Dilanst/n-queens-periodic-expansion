import GaussR6B

/-! Identidad local de los nudos. Los puertos se reescalan para que cada vértice lleve al menos un
factor t; si t es nilpotente, todas las exponenciales y las inversas son sumas finitas exactas. -/
namespace FilasR6.Gau
open Finset MvPolynomial
open ReinasCoste (pesoNudo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev Lin := ReinasExtraccion.Linea

section Definiciones
variable {R : Type} [CommRing R] (κ : ℝ →+* R) (t : R) (d : Lin → Lin → ℝ)

def signoT : Modo → R
  | .sitio => -1 | .marca => -1 | .nudo => 1 | .libre => 1
def gradoT : Modo → R
  | .sitio => t^2 | _ => 1
def idT : Modo → Modo → R
  | .sitio, .sitio => -t^2
  | .sitio, .nudo => 1 | .nudo, .sitio => 1
  | .sitio, .marca => -t^2 | .marca, .sitio => -t^2
  | .nudo, .marca => 1 | .marca, .nudo => 1
  | .libre, .marca => 1 | .marca, .libre => 1
  | _, _ => 0

/-- La entrada elemental con los puertos reescalados. -/
def qT (p q : Pto) : R := (if p.2 = q.2 then idT t p.1 q.1 else 0) +
  signoT p.1 * signoT q.1 * (gradoT t p.1 * gradoT t q.1) * κ (d p.2 q.2)

theorem qTSim (hd : ∀ x y, d x y = d y x) (p q : Pto) : qT κ t d p q = qT κ t d q p := by
  have h (a b : Modo) : idT t a b = idT t b a := by cases a <;> cases b <;> rfl
  unfold qT
  rw [h p.1,hd p.2]
  by_cases e : p.2 = q.2
  · rw [if_pos e,if_pos e.symm]; ring
  · rw [if_neg e,if_neg (Ne.symm e)]; ring

theorem parejaNudo (x : Lin) (q : Pto) :
    qT κ t d (.sitio,x) q + t^2 * qT κ t d (.nudo,x) q = if q = (.nudo,x) then 1 else 0 := by
  obtain ⟨a,y⟩ := q
  unfold qT
  by_cases h : x = y
  · subst h
    cases a <;> simp [idT,signoT,gradoT] <;> ring
  · have h' : ¬ y = x := fun e => h e.symm
    cases a
    all_goals simp [h,h',signoT,gradoT]
    all_goals ring

theorem parejaMarca (x : Lin) (q : Pto) (hq : q.1 ≠ .marca) :
    qT κ t d (.marca,x) q + qT κ t d (.libre,x) q = (if q = (.nudo,x) then 1 else 0) +
      (if q = (.libre,x) then 1 else 0) - t^2 * (if q = (.sitio,x) then 1 else 0) := by
  obtain ⟨a,y⟩ := q
  unfold qT
  by_cases h : x = y
  · subst h
    cases a <;> simp [idT,signoT,gradoT] at hq ⊢
  · have h' : ¬ y = x := fun e => h e.symm
    cases a <;> simp [h,h',signoT,gradoT] at hq ⊢

/-- Inversa cortada de 1 + t p. -/
def inv (m : ℕ) (p : MvPolynomial Pto R) : MvPolynomial Pto R := ∑ j ∈ range m, (-(C t * p))^j
def jota (m : ℕ) (p : MvPolynomial Pto R) : MvPolynomial Pto R := p - p * inv t m p

/-- Los nudos con sus dos clases de extremos. -/
def pot (S : Finset Lin) (B : ℕ) : MvPolynomial Pto R := ∑ x ∈ S, ∑ l ∈ Icc 3 B,
  (C (κ (pesoNudo l) * t^l) * X (Modo.nudo,x)^l +
    C (κ (pesoNudo l) * (t^(l-2) - t^l)) * X (Modo.libre,x)^l)

def exN (S : Finset Lin) (B : ℕ) : MvPolynomial Pto R :=
  expo (fun k => C (κ ((k.factorial:ℝ)⁻¹))) B (pot κ t S B)

/-- Factor de línea y su sustituto. -/
def yT (x : Lin) : MvPolynomial Pto R := C t + X (Modo.sitio,x)
def pT (m : ℕ) (x : Lin) : MvPolynomial Pto R := C t * inv t m (X (Modo.nudo,x))
end Definiciones

section Identidad
variable {R : Type} [CommRing R] {κ : ℝ →+* R} {t : R} {d : Lin → Lin → ℝ} {m B : ℕ} {S : Finset Lin}

theorem invRel (ht : t^m = 0) (p : MvPolynomial Pto R) : (1 + C t * p) * inv t m p = 1 := by
  have h := mul_neg_geom_sum (-(C t * p)) m
  have h0 : (-(C t * p))^m = 0 := by rw [neg_pow,mul_pow,← C_pow,ht,C_0,zero_mul,mul_zero]
  rw [h0,sub_zero,sub_neg_eq_add] at h
  exact h

theorem invCorta (ht : t^m = 0) (p : MvPolynomial Pto R) {n : ℕ} (hn : m ≤ n+1) :
    C t * inv t n p = C t * inv t m p := by
  have h := mul_neg_geom_sum (-(C t * p)) n
  have h0 : C t * (-(C t * p))^n = 0 := by
    have : t^(n+1) = 0 := pow_eq_zero_of_le hn ht
    rw [neg_pow,mul_pow,show C t * ((-1)^n * (C t ^ n * p^n)) = (-1)^n * (C (t^(n+1)) * p^n) by
      rw [C_pow]; ring,this,C_0,zero_mul,mul_zero]
  change (1 - -(C t * p)) * inv t n p = _ at h
  have k := invRel ht p
  linear_combination C t * inv t m p * h - inv t m p * h0 - C t * inv t n p * k

theorem invDeriva (ht : t^m = 0) (q : Pto) : pderiv q (inv t m (X q)) = -(C t * inv t m (X q)^2) := by
  have h := congrArg (pderiv q) (invRel ht (X q))
  rw [Derivation.leibniz,map_add,pderiv_one,pderiv_C_mul,pderiv_X_self] at h
  simp only [smul_eq_mul,mul_one,zero_add] at h
  have k := invRel ht (X q)
  linear_combination inv t m (X q) * h - pderiv q (inv t m (X q)) * k

theorem invOtra {p q : Pto} (h : p ≠ q) : pderiv q (inv t m (X p)) = 0 := by
  unfold inv
  rw [map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_pow,map_neg,pderiv_C_mul,pderiv_X_of_ne h]
  simp

theorem jotaOtra {p q : Pto} (h : p ≠ q) : pderiv q (jota t m (X p)) = 0 := by
  unfold jota
  rw [map_sub,Derivation.leibniz,invOtra h,pderiv_X_of_ne h]
  simp

theorem pesoPor (l : ℕ) : pesoNudo (l+3) * ((l+3:ℕ):ℝ) = (-1)^l := by
  rw [pesoNudo,show l+3-1 = l+2 by omega,show l+3 = (l+2)+1 by omega,Nat.factorial_succ (l+2)]
  have h1 : (((l+2)+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l+2)
  have h2 : ((l+2).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [Nat.cast_mul]
  field_simp
  ring

/-- Suma de las derivadas de los pesos de nudo de una línea, en cualquiera de las dos clases. -/
theorem sumaPesos (ht : t^m = 0) (hB : m+1 ≤ B) (a : ℕ → R) (c : R)
    (ha : ∀ l, a (l+3) = c * (t^(l+1))) (q : Pto) :
    pderiv q (∑ l ∈ Icc 3 B, C (κ (pesoNudo l) * a l) * X q^l) = C c * jota t m (X q) := by
  have e : ∑ l ∈ Icc 3 B, C (κ (pesoNudo l) * a l) * X q^l =
      ∑ l ∈ range (B-2), C (κ (pesoNudo (l+3)) * a (l+3)) * X q^(l+3) := by
    rw [range_eq_Ico,sum_Ico_add' (fun l => C (κ (pesoNudo l) * a l) * X q^l) 0 (B-2) 3]
    refine sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [mem_Icc,mem_Ico]
    omega
  have h (l : ℕ) : pderiv q (C (κ (pesoNudo (l+3)) * a (l+3)) * X q^(l+3)) =
      C c * X q^2 * (C t * (-(C t * X q))^l) := by
    have hk : (C (κ (pesoNudo (l+3))) : MvPolynomial Pto R) * ((l+3:ℕ):MvPolynomial Pto R) = (-1)^l := by
      rw [← map_natCast (C : R →+* MvPolynomial Pto R),← map_natCast κ,← C_mul,← map_mul,pesoPor]
      simp
    rw [pderiv_C_mul,Derivation.leibniz_pow,pderiv_X_self,ha,Nat.add_sub_assoc (by omega : 1 ≤ 3)]
    simp only [C_mul,C_pow,nsmul_eq_mul,smul_eq_mul,mul_one]
    rw [show (-(C t * X q) : MvPolynomial Pto R)^l = (-1)^l * (C t^l * X q^l) by rw [neg_pow,mul_pow],← hk]
    ring
  rw [e,map_sum]
  simp only [h]
  rw [← mul_sum,← mul_sum]
  change C c * X q^2 * (C t * inv t (B-2) (X q)) = _
  rw [invCorta ht (X q) (by omega)]
  unfold jota
  linear_combination C c * X q * invRel ht (X q)

theorem ajeno (a : ℕ → R) {p q : Pto} (h : p ≠ q) : pderiv q (∑ l ∈ Icc 3 B, C (a l) * X p^l) = 0 := by
  rw [map_sum]
  refine sum_eq_zero fun l _ => ?_
  rw [pderiv_C_mul,Derivation.leibniz_pow,pderiv_X_of_ne h]
  simp

theorem potForma : pot κ t S B = ∑ x ∈ S, (∑ l ∈ Icc 3 B, C (κ (pesoNudo l) * t^l) * X (Modo.nudo,x)^l +
    ∑ l ∈ Icc 3 B, C (κ (pesoNudo l) * (t^(l-2) - t^l)) * X (Modo.libre,x)^l) := by
  unfold pot
  exact sum_congr rfl fun x _ => sum_add_distrib

theorem potNudo (ht : t^m = 0) (hB : m+1 ≤ B) {x : Lin} (hx : x ∈ S) :
    pderiv (Modo.nudo,x) (pot κ t S B) = C (t^2) * jota t m (X (Modo.nudo,x)) := by
  rw [potForma,map_sum,sum_eq_single x]
  · rw [map_add,ajeno (fun l => κ (pesoNudo l) * (t^(l-2) - t^l)) (by simp),add_zero,
      sumaPesos ht hB (fun l => t^l) (t^2) (fun l => by ring)]
  · intro y _ hy
    rw [map_add,ajeno (fun l => κ (pesoNudo l) * (t^(l-2) - t^l)) (by simp),
      ajeno (fun l => κ (pesoNudo l) * t^l) (by simp [hy]),add_zero]
  · exact fun h => absurd hx h

theorem potLibre (ht : t^m = 0) (hB : m+1 ≤ B) {x : Lin} (hx : x ∈ S) :
    pderiv (Modo.libre,x) (pot κ t S B) = C (1-t^2) * jota t m (X (Modo.libre,x)) := by
  rw [potForma,map_sum,sum_eq_single x]
  · rw [map_add,ajeno (fun l => κ (pesoNudo l) * t^l) (by simp),zero_add,
      sumaPesos ht hB (fun l => t^(l-2) - t^l) (1-t^2) (fun l => by
        change t^(l+3-2) - t^(l+3) = _
        rw [show l+3-2 = l+1 by omega]; ring)]
  · intro y _ hy
    rw [map_add,ajeno (fun l => κ (pesoNudo l) * (t^(l-2) - t^l)) (by simp [hy]),
      ajeno (fun l => κ (pesoNudo l) * t^l) (by simp),add_zero]
  · exact fun h => absurd hx h

theorem potAjeno {q : Pto} (h1 : q.1 ≠ .nudo) (h2 : q.1 ≠ .libre) : pderiv q (pot κ t S B) = 0 := by
  rw [potForma,map_sum]
  refine sum_eq_zero fun y _ => ?_
  rw [map_add,ajeno (fun l => κ (pesoNudo l) * t^l) (fun h => h1 (congrArg Prod.fst h).symm),
    ajeno (fun l => κ (pesoNudo l) * (t^(l-2) - t^l)) (fun h => h2 (congrArg Prod.fst h).symm),add_zero]

theorem potDivide : (C t : MvPolynomial Pto R) ∣ pot κ t S B := by
  refine Finset.dvd_sum fun x _ => Finset.dvd_sum fun l hl => ?_
  have h3 := (mem_Icc.mp hl).1
  refine dvd_add (dvd_mul_of_dvd_left (map_dvd C ?_) _) (dvd_mul_of_dvd_left (map_dvd C ?_) _)
  · exact Dvd.dvd.mul_left (dvd_pow_self t (by omega)) _
  · exact Dvd.dvd.mul_left (dvd_sub (dvd_pow_self t (by omega)) (dvd_pow_self t (by omega))) _

theorem exDeriva (ht : t^m = 0) (hB : m+1 ≤ B) (q : Pto) :
    pderiv q (exN κ t S B) = exN κ t S B * pderiv q (pot κ t S B) := by
  refine derivaExpo (fun k => κ ((k.factorial:ℝ)⁻¹)) (fun k => ?_) B _ ?_ q
  · rw [← map_natCast κ,← map_mul,Nat.factorial_succ]
    congr 1
    have h1 : ((k+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2 : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [Nat.cast_mul]
    field_simp
  · have h := pow_dvd_pow_of_dvd (potDivide (κ:=κ) (t:=t) (S:=S) (B:=B)) (B+1)
    rw [← C_pow,pow_eq_zero_of_le (by omega) ht,C_0] at h
    exact zero_dvd_iff.mp h

end Identidad

section Lineas
variable {R : Type} [CommRing R] {κ : ℝ →+* R} {t : R} {d : Lin → Lin → ℝ} {m B : ℕ} {S : Finset Lin}
  (hp : LeyPaso) (hd : ∀ x y, d x y = d y x) (ht : t^m = 0) (hB : m+1 ≤ B)

include hp hd in
/-- El sitio más su nudo es la derivada en el puerto de nudo. Es exacto, sin nudos sumados. -/
theorem cambioNudo (x : Lin) (G : MvPolynomial Pto R) :
    gaussL (qT κ t d) ((X (Modo.sitio,x) + C (t^2) * X (Modo.nudo,x)) * G) =
      gaussL (qT κ t d) (pderiv (Modo.nudo,x) G) := by
  rw [add_mul,mul_assoc,map_add,gaussC,pasoEn hp (qTSim κ t d hd) _ G _ (Subset.refl _),
    pasoEn hp (qTSim κ t d hd) _ G _ (Subset.refl _),mul_sum,← sum_add_distrib]
  have h (q : Pto) : qT κ t d (.sitio,x) q * gaussL (qT κ t d) (pderiv q G) +
      t^2 * (qT κ t d (.nudo,x) q * gaussL (qT κ t d) (pderiv q G)) =
      if q = (Modo.nudo,x) then gaussL (qT κ t d) (pderiv q G) else 0 := by
    rw [← mul_assoc,← add_mul,parejaNudo,ite_mul,one_mul,zero_mul]
  simp only [h]
  rw [sum_ite_eq']
  split
  · rfl
  · rename_i hn
    rw [pderiv_eq_zero_of_not_mem_vars hn,map_zero]

include hp hd in
theorem cambioMarca (x : Lin) (G : MvPolynomial Pto R) (hG : ∀ y, pderiv (Modo.marca,y) G = 0) :
    gaussL (qT κ t d) (X (Modo.marca,x) * G) = -gaussL (qT κ t d) (X (Modo.libre,x) * G) +
      gaussL (qT κ t d) (pderiv (Modo.nudo,x) G) + gaussL (qT κ t d) (pderiv (Modo.libre,x) G) -
      t^2 * gaussL (qT κ t d) (pderiv (Modo.sitio,x) G) := by
  have he (q : Pto) : (∑ r ∈ G.vars, if r = q then gaussL (qT κ t d) (pderiv r G) else 0) =
      gaussL (qT κ t d) (pderiv q G) := by
    rw [sum_ite_eq']
    split
    · rfl
    · rename_i hn
      rw [pderiv_eq_zero_of_not_mem_vars hn,map_zero]
  rw [← he (.nudo,x),← he (.libre,x),← he (.sitio,x),pasoEn hp (qTSim κ t d hd) _ G _ (Subset.refl _),
    pasoEn hp (qTSim κ t d hd) _ G _ (Subset.refl _),mul_sum,← sum_neg_distrib,← sum_add_distrib,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q.1 = .marca
  · obtain ⟨a,y⟩ := q
    obtain rfl : a = .marca := hq
    simp [hG y]
  · have h := parejaMarca κ t d x q hq
    have h' (P : Prop) [Decidable P] (z : R) : (if P then z else 0) = (if P then 1 else 0) * z := by
      split <;> simp
    rw [h' (q = (.nudo,x)),h' (q = (.libre,x)),h' (q = (.sitio,x))]
    linear_combination gaussL (qT κ t d) (pderiv q G) * h

local notation "𝓔" => gaussL (qT κ t d)
local notation "ex" => exN κ t S B

include hp hd ht hB in
/-- Con los nudos sumados, un factor de línea se cambia por su sustituto y una derivada. -/
theorem cambioLinea {x : Lin} (hx : x ∈ S) (F : MvPolynomial Pto R) :
    𝓔 (ex * (yT t x * F)) = 𝓔 (ex * (pT t m x * F)) + 𝓔 (ex * pderiv (Modo.nudo,x) F) := by
  have h := cambioNudo (κ:=κ) (t:=t) hp hd x (ex * F)
  rw [Derivation.leibniz,exDeriva ht hB,potNudo ht hB hx,smul_eq_mul,smul_eq_mul,map_add] at h
  have e : ex * (yT t x * F) = (X (Modo.sitio,x) + C (t^2) * X (Modo.nudo,x)) * (ex * F) -
      F * (ex * (C (t^2) * jota t m (X (Modo.nudo,x)))) + ex * (pT t m x * F) := by
    unfold yT pT jota
    rw [C_pow]
    linear_combination -(ex * F * C t) * invRel ht (X (Modo.nudo,x))
  rw [e,map_add,map_sub,h]
  ring

theorem yQuieta (x y : Lin) : pderiv (Modo.nudo,x) (yT t y : MvPolynomial Pto R) = 0 := by
  rw [yT,map_add,pderiv_C,pderiv_X_of_ne (by simp),add_zero]

include ht in
theorem pDeriva (x : Lin) : pderiv (Modo.nudo,x) (pT t m x : MvPolynomial Pto R) = -(pT t m x)^2 := by
  rw [pT,pderiv_C_mul,invDeriva ht]
  ring

include hp hd ht hB in
/-- Baja el grado de una línea en uno y transforma el factor que la acompaña. -/
theorem baja {x : Lin} (hx : x ∈ S) (k : ℕ) (f H : MvPolynomial Pto R)
    (hH : pderiv (Modo.nudo,x) H = 0) :
    𝓔 (ex * (yT t x^(k+1) * (f * H))) =
      𝓔 (ex * (yT t x^k * ((pT t m x * f + pderiv (Modo.nudo,x) f) * H))) := by
  rw [pow_succ',mul_assoc,cambioLinea hp hd ht hB hx,← map_add]
  rw [Derivation.leibniz,Derivation.leibniz_pow,yQuieta,Derivation.leibniz,hH]
  simp only [smul_eq_mul,mul_zero,smul_zero,add_zero,zero_add]
  exact congrArg _ (by ring)

include hp hd ht hB in
theorem unaLinea {x : Lin} (hx : x ∈ S) (k : ℕ) (H : MvPolynomial Pto R)
    (hH : pderiv (Modo.nudo,x) H = 0) :
    𝓔 (ex * (yT t x^k * H)) = if k ≤ 1 then 𝓔 (ex * (pT t m x^k * H)) else 0 := by
  have h1 (k : ℕ) := baja (κ:=κ) hp hd ht hB hx k 1 H hH
  simp only [one_mul,mul_one,pderiv_one,add_zero] at h1
  rcases k with _|_|k
  · simp
  · rw [if_pos (by omega),h1]
    simp
  · rw [if_neg (by omega),h1,baja hp hd ht hB hx k _ H hH,pDeriva ht]
    rw [show pT t m x * pT t m x + -pT t m x^2 = 0 by ring]
    simp

include hp hd ht hB in
/-- El caso de la marca sobre su propia línea. -/
theorem lineaMarca {x : Lin} (hx : x ∈ S) (k : ℕ) (H : MvPolynomial Pto R)
    (hH : pderiv (Modo.nudo,x) H = 0) :
    𝓔 (ex * ((yT t x^k * jota t m (X (Modo.nudo,x)) - (k:MvPolynomial Pto R) * yT t x^(k-1)) * H)) =
      if k ≤ 1 then 𝓔 (ex * ((if k = 0 then jota t m (X (Modo.nudo,x)) else
        1 - 2 * inv t m (X (Modo.nudo,x))) * H)) else 0 := by
  set a := inv t m (X (Modo.nudo,x)) with ha
  set J := jota t m (X (Modo.nudo,x)) with hJ
  have hr : (1 + C t * X (Modo.nudo,x)) * a = 1 := invRel ht _
  have hda : pderiv (Modo.nudo,x) a = -(C t * a^2) := invDeriva ht _
  have hPJ : pT t m x * J = 1 - 2*a + a^2 := by
    rw [hJ,pT,jota,← ha]
    linear_combination (1-a) * hr
  have hdJ : pderiv (Modo.nudo,x) J = 1 - a^2 := by
    rw [hJ,jota,← ha,map_sub,Derivation.leibniz,hda,pderiv_X_self]
    simp only [smul_eq_mul,mul_one]
    linear_combination a * hr
  have hs (k : ℕ) (c f g : MvPolynomial Pto R) : ex * ((yT t x^k * f - c * g) * H) =
      ex * (yT t x^k * (f * H)) - ex * (c * g * H) := by ring
  rcases k with _|_|k
  · simp
  · rw [if_pos (by omega),if_neg (by omega),hs,map_sub,baja hp hd ht hB hx 0 J H hH,hPJ,hdJ,← map_sub]
    refine congrArg _ ?_
    push_cast
    ring
  · rw [if_neg (by omega),hs,map_sub,baja hp hd ht hB hx (k+1) J H hH,hPJ,hdJ,
      show 1 - 2*a + a^2 + (1-a^2) = 2 - 2*a by ring,baja hp hd ht hB hx k _ H hH]
    have h2 : pT t m x * (2-2*a) + pderiv (Modo.nudo,x) (2-2*a) = 2 * pT t m x := by
      have e2 : pderiv (Modo.nudo,x) (2 : MvPolynomial Pto R) = 0 := by
        rw [show (2 : MvPolynomial Pto R) = C 2 by rw [map_ofNat],pderiv_C]
      rw [map_sub,Derivation.leibniz,e2,hda,pT,← ha]
      simp only [smul_eq_mul]
      ring
    have h3 := baja (κ:=κ) hp hd ht hB hx k 1 H hH
    simp only [one_mul,mul_one,pderiv_one,add_zero] at h3
    have h4 : 𝓔 (ex * (((k+1+1:ℕ):MvPolynomial Pto R) * yT t x^(k+1+1-1) * H)) =
        ((k+1+1:ℕ):R) * 𝓔 (ex * (yT t x^k * (pT t m x * H))) := by
      rw [← h3,← gaussC,Nat.add_sub_cancel,map_natCast C]
      exact congrArg _ (by ring)
    have h5 : 𝓔 (ex * (yT t x^k * (2 * pT t m x * H))) = 2 * 𝓔 (ex * (yT t x^k * (pT t m x * H))) := by
      rw [← gaussC,map_ofNat C]
      exact congrArg _ (by ring)
    rw [h2,h4,h5]
    cases k with
    | zero => push_cast; ring
    | succ k =>
      rw [baja hp hd ht hB hx k _ H hH,pDeriva ht,
        show pT t m x * pT t m x + -pT t m x^2 = 0 by ring]
      simp

end Lineas
end
end FilasR6.Gau
