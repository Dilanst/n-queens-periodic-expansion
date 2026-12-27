import GaussR6E

/-! Todas las líneas a la vez, sin marca y con ella, y paso a series de potencias reales. -/
namespace FilasR6.Gau
open Finset MvPolynomial
open ReinasCoste (pesoNudo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

section Lineas
variable {R : Type} [CommRing R] {κ : ℝ →+* R} {t : R} {d : Lin → Lin → ℝ} {m B : ℕ} {S : Finset Lin}
  (hp : LeyPaso) (hd : ∀ x y, d x y = d y x) (ht : t^m = 0) (hB : m+1 ≤ B)

local notation "𝓔" => gaussL (qT κ t d)
local notation "ex" => exN κ t S B

theorem prodAjeno (f : Lin → MvPolynomial Pto R) (k : Lin → ℕ) (D : Finset Lin) (q : Pto)
    (h : ∀ x ∈ D, pderiv q (f x) = 0) : pderiv q (∏ x ∈ D, f x ^ k x) = 0 := by
  induction D using Finset.induction_on with
  | empty => rw [prod_empty,pderiv_one]
  | @insert x D hx ih =>
    rw [prod_insert hx,Derivation.leibniz,Derivation.leibniz_pow,h x (mem_insert_self _ _),
      ih (fun y hy => h y (mem_insert_of_mem hy))]
    simp

theorem yAjena (x : Lin) {q : Pto} (h : (Modo.sitio,x) ≠ q) : pderiv q (yT t x : MvPolynomial Pto R) = 0 := by
  rw [yT,map_add,pderiv_C,pderiv_X_of_ne h,add_zero]

theorem pAjena (x : Lin) {q : Pto} (h : (Modo.nudo,x) ≠ q) :
    pderiv q (pT t m x : MvPolynomial Pto R) = 0 := by
  rw [pT,pderiv_C_mul,invOtra h,mul_zero]

include hp hd ht hB in
theorem varias (k : Lin → ℕ) (D : Finset Lin) (hD : D ⊆ S) : ∀ H : MvPolynomial Pto R,
    (∀ x ∈ D, pderiv (Modo.nudo,x) H = 0) →
    𝓔 (ex * ((∏ x ∈ D, yT t x ^ k x) * H)) =
      if ∀ x ∈ D, k x ≤ 1 then 𝓔 (ex * ((∏ x ∈ D, pT t m x ^ k x) * H)) else 0 := by
  induction D using Finset.induction_on with
  | empty => intro H _; simp
  | @insert x D hx ih =>
    intro H hH
    have hS := hD (mem_insert_self x D)
    have h1 : pderiv (Modo.nudo,x) ((∏ y ∈ D, yT t y ^ k y) * H) = 0 := by
      rw [Derivation.leibniz,hH x (mem_insert_self _ _),
        prodAjeno _ k D _ (fun y _ => yAjena y (by simp))]
      simp
    rw [prod_insert hx,prod_insert hx,mul_assoc,unaLinea hp hd ht hB hS (k x) _ h1]
    have h2 := ih ((subset_insert x D).trans hD) (pT t m x ^ k x * H) (fun y hy => by
      have hxy : x ≠ y := fun e => hx (e ▸ hy)
      rw [Derivation.leibniz,Derivation.leibniz_pow,hH y (mem_insert_of_mem hy),
        pAjena x (by simp [hxy])]
      simp)
    rw [show pT t m x ^ k x * ((∏ y ∈ D, yT t y ^ k y) * H) =
      (∏ y ∈ D, yT t y ^ k y) * (pT t m x ^ k x * H) by ring,h2]
    have hi : (∀ y ∈ insert x D, k y ≤ 1) ↔ k x ≤ 1 ∧ ∀ y ∈ D, k y ≤ 1 := forall_mem_insert _ _ _
    by_cases hk : k x ≤ 1
    · by_cases hh : ∀ y ∈ D, k y ≤ 1
      · rw [if_pos hk,if_pos hh,if_pos (hi.mpr ⟨hk,hh⟩)]
        exact congrArg _ (by ring)
      · rw [if_pos hk,if_neg hh,if_neg (fun h => hh (hi.mp h).2)]
    · rw [if_neg hk,if_neg (fun h => hk (hi.mp h).1)]

variable (t m) in
/-- Lo que queda de la marca sobre la línea y, ya sin sitios. -/
def restoMarca (S : Finset Lin) (k : Lin → ℕ) (y : Lin) : MvPolynomial Pto R :=
  (∏ x ∈ S, pT t m x ^ k x) * (-(X (Modo.libre,y) * inv t m (X (Modo.libre,y))) -
      C (t^2) * jota t m (X (Modo.libre,y))) +
    C (t^2) * ((∏ x ∈ S.erase y, pT t m x ^ k x) * if k y = 0 then jota t m (X (Modo.nudo,y)) else
      1 - 2 * inv t m (X (Modo.nudo,y)))

include hp hd ht hB in
theorem marcada (k : Lin → ℕ) {y : Lin} (hy : y ∈ S) :
    𝓔 (X (Modo.marca,y) * (ex * ∏ x ∈ S, yT t x ^ k x)) =
      if ∀ x ∈ S, k x ≤ 1 then 𝓔 (ex * restoMarca t m S k y) else 0 := by
  set Y := ∏ x ∈ S, (yT t x : MvPolynomial Pto R) ^ k x with hY
  set L := ∏ x ∈ S.erase y, (yT t x : MvPolynomial Pto R) ^ k x with hL
  have hYL : Y = yT t y ^ k y * L := (mul_prod_erase S _ hy).symm
  have hdY (q : Pto) (hq : q.1 ≠ .sitio) : pderiv q Y = 0 :=
    prodAjeno _ k S q fun x _ => yAjena x (fun h => hq (congrArg Prod.fst h).symm)
  have hdL (q : Pto) (hq : ∀ x ∈ S.erase y, (Modo.sitio,x) ≠ q) : pderiv q L = 0 :=
    prodAjeno _ k _ q fun x hx => yAjena x (hq x hx)
  have hs : pderiv (Modo.sitio,y) Y = (k y:MvPolynomial Pto R) * yT t y ^ (k y-1) * L := by
    have h1 : pderiv (Modo.sitio,y) (yT t y : MvPolynomial Pto R) = 1 := by
      rw [yT,map_add,pderiv_C,pderiv_X_self,zero_add]
    rw [hYL,Derivation.leibniz,Derivation.leibniz_pow,h1,hdL _ (fun x hx h =>
      (mem_erase.mp hx).1 (congrArg Prod.snd h))]
    simp only [smul_eq_mul,mul_zero,zero_add,nsmul_eq_mul,mul_one]
    ring
  have hm (x : Lin) : pderiv (Modo.marca,x) (ex * Y) = 0 := by
    rw [Derivation.leibniz,exDeriva ht hB,potAjeno (by simp) (by simp),hdY _ (by simp)]
    simp
  rw [cambioMarca hp hd y _ hm,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
    exDeriva ht hB,exDeriva ht hB,exDeriva ht hB,potNudo ht hB hy,potLibre ht hB hy,
    potAjeno (by simp) (by simp),hdY _ (by simp),hdY _ (by simp),hs]
  set F : MvPolynomial Pto R := X (Modo.libre,y) with hF
  set N : MvPolynomial Pto R := X (Modo.nudo,y) with hN
  let G := -(F * inv t m F) - C (t^2) * jota t m F
  have e1 := varias (κ:=κ) hp hd ht hB k S (Subset.refl _) G (fun x _ => by
    simp only [G]
    rw [map_sub,map_neg,Derivation.leibniz,invOtra (by simp),pderiv_X_of_ne (by simp),pderiv_C_mul,
      jotaOtra (by simp)]
    simp)
  have e2 := lineaMarca (κ:=κ) hp hd ht hB hy (k y) L (hdL _ (fun x _ => by simp))
  have e3 := varias (κ:=κ) hp hd ht hB k (S.erase y) (erase_subset _ _)
    (if k y = 0 then jota t m N else 1 - 2 * inv t m N) (fun x hx => by
      have hxy : y ≠ x := (mem_erase.mp hx).1.symm
      split
      · exact jotaOtra (by simp [hxy])
      · have e : pderiv (Modo.nudo,x) (2 : MvPolynomial Pto R) = 0 := by
          rw [show (2 : MvPolynomial Pto R) = C 2 by rw [map_ofNat],pderiv_C]
        rw [map_sub,pderiv_one,Derivation.leibniz,e,invOtra (by simp [hxy])]
        simp)
  have hsum : -𝓔 (F * (ex * Y)) + 𝓔 (ex • (0 : MvPolynomial Pto R) + Y • (ex * (C (t^2) * jota t m N))) +
      𝓔 (ex • (0 : MvPolynomial Pto R) + Y • (ex * (C (1-t^2) * jota t m F))) -
      t^2 * 𝓔 (ex • ((k y:MvPolynomial Pto R) * yT t y ^ (k y-1) * L) + Y • (ex * 0)) =
      𝓔 (ex * (Y * G)) + t^2 * 𝓔 (ex * ((yT t y ^ k y * jota t m N -
        (k y:MvPolynomial Pto R) * yT t y ^ (k y-1)) * L)) := by
    rw [← gaussC,← gaussC,← map_neg,← map_add,← map_add,← map_sub,← map_add]
    refine congrArg _ ?_
    simp only [G,smul_eq_mul]
    rw [hYL,C_sub,C_1]
    have hj : jota t m F = F - F * inv t m F := rfl
    rw [hj]
    ring
  rw [hsum,e1,e2]
  by_cases hk : k y ≤ 1
  · rw [if_pos hk,mul_comm (ite _ _ _) L,e3]
    by_cases hh : ∀ x ∈ S.erase y, k x ≤ 1
    · have ha : ∀ x ∈ S, k x ≤ 1 := fun x hx => by
        by_cases hxy : x = y
        · exact hxy ▸ hk
        · exact hh x (mem_erase.mpr ⟨hxy,hx⟩)
      rw [if_pos hh,if_pos ha,if_pos ha,← gaussC,← map_add]
      exact congrArg _ (by unfold restoMarca; ring)
    · have ha : ¬ ∀ x ∈ S, k x ≤ 1 := fun h => hh fun x hx => h x (mem_of_mem_erase hx)
      rw [if_neg hh,if_neg ha,if_neg ha,mul_zero,add_zero]
  · have ha : ¬ ∀ x ∈ S, k x ≤ 1 := fun h => hk (h y hy)
    rw [if_neg hk,if_neg ha,if_neg ha,mul_zero,add_zero]

end Lineas

section Natural
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (κ : ℝ →+* R) (t : R)
  (d : Lin → Lin → ℝ) (m B : ℕ) (S : Finset Lin)

theorem qTLleva (p q : Pto) : f (qT κ t d p q) = (1 : Pto → R') p * (1 : Pto → R') q *
    qT (f.comp κ) (f t) d p q := by
  have h1 (a : Modo) : f (signoT a) = signoT a := by cases a <;> simp [signoT]
  have h2 (a : Modo) : f (gradoT t a) = gradoT (f t) a := by cases a <;> simp [gradoT]
  have h3 (a b : Modo) : f (idT t a b) = idT (f t) a b := by cases a <;> cases b <;> simp [idT]
  unfold qT
  rw [Pi.one_apply,Pi.one_apply,one_mul,one_mul,map_add,map_mul,map_mul,map_mul,map_mul,h1,h1,h2,h2,
    apply_ite f,h3,map_zero]
  rfl

theorem valorLleva (F : MvPolynomial Pto R) :
    f (gaussL (qT κ t d) F) = gaussL (qT (f.comp κ) (f t) d) (lleva f 1 F) :=
  cambia f 1 (qTLleva f κ t d) F

theorem equis (p : Pto) : lleva f 1 (X p : MvPolynomial Pto R) = X p := by
  rw [llevaX,Pi.one_apply,C_1,one_mul]

theorem invLleva (p : MvPolynomial Pto R) : lleva f 1 (inv t m p) = inv (f t) m (lleva f 1 p) := by
  unfold inv
  simp only [map_sum,map_pow,map_neg,map_mul,llevaC]

theorem jotaLleva (p : MvPolynomial Pto R) : lleva f 1 (jota t m p) = jota (f t) m (lleva f 1 p) := by
  unfold jota
  rw [map_sub,map_mul,invLleva]

theorem exLleva : lleva f 1 (exN κ t S B) = exN (f.comp κ) (f t) S B := by
  have h : lleva f 1 (pot κ t S B) = pot (f.comp κ) (f t) S B := by
    unfold pot
    simp only [map_sum,map_add,map_mul,map_pow,llevaC,equis,map_sub]
    rfl
  unfold exN expo
  simp only [map_sum,map_mul,map_pow,llevaC,h]
  rfl

theorem yLleva (x : Lin) : lleva f 1 (yT t x) = yT (f t) x := by
  rw [yT,map_add,llevaC,equis]; rfl

theorem pLleva (x : Lin) : lleva f 1 (pT t m x) = pT (f t) m x := by
  rw [pT,map_mul,llevaC,invLleva,equis]; rfl

theorem restoLleva (k : Lin → ℕ) (y : Lin) :
    lleva f 1 (restoMarca t m S k y) = restoMarca (f t) m S k y := by
  unfold restoMarca
  simp only [map_add,map_mul,map_sub,map_neg,map_prod,map_pow,llevaC,equis,pLleva,jotaLleva,invLleva]
  rw [apply_ite (lleva f 1),map_sub,map_mul,jotaLleva,invLleva,equis,map_one,map_ofNat]

end Natural

/-! ### La misma identidad en ℝ[[τ]], hasta el orden m -/

abbrev Tau := PowerSeries ℝ
abbrev tau : Tau := PowerSeries.X
abbrev cte : ℝ →+* Tau := PowerSeries.C ℝ

section Series
variable (hp : LeyPaso) {d : Lin → Lin → ℝ} (hd : ∀ x y, d x y = d y x) {m B : ℕ} (hB : m+1 ≤ B)
  (S : Finset Lin) (k : Lin → ℕ)

include hp hd hB

theorem sinMarcaT : tau^m ∣ gaussL (qT cte tau d) (exN cte tau S B * ∏ x ∈ S, yT tau x ^ k x) -
    if ∀ x ∈ S, k x ≤ 1 then gaussL (qT cte tau d) (exN cte tau S B * ∏ x ∈ S, pT tau m x ^ k x) else 0 := by
  let I : Ideal Tau := Ideal.span {tau^m}
  let q : Tau →+* Tau ⧸ I := Ideal.Quotient.mk I
  have hz : q tau ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := varias (κ:=q.comp cte) hp hd hz hB k S (Subset.refl _) 1 (fun _ _ => pderiv_one)
  simp only [mul_one] at h
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
  change q _ = q _
  rw [apply_ite q,map_zero,valorLleva,valorLleva]
  simp only [map_mul (lleva q 1),map_prod (lleva q 1),map_pow (lleva q 1),exLleva,yLleva,pLleva]
  exact h

theorem conMarcaT {y : Lin} (hy : y ∈ S) :
    tau^m ∣ gaussL (qT cte tau d) (X (Modo.marca,y) * (exN cte tau S B * ∏ x ∈ S, yT tau x ^ k x)) -
      if ∀ x ∈ S, k x ≤ 1 then gaussL (qT cte tau d) (exN cte tau S B * restoMarca tau m S k y) else 0 := by
  let I : Ideal Tau := Ideal.span {tau^m}
  let q : Tau →+* Tau ⧸ I := Ideal.Quotient.mk I
  have hz : q tau ^ m = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := marcada (κ:=q.comp cte) hp hd hz hB k hy
  refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)
  change q _ = q _
  rw [apply_ite q,map_zero,valorLleva,valorLleva]
  simp only [map_mul (lleva q 1),map_prod (lleva q 1),map_pow (lleva q 1),exLleva,yLleva,restoLleva,equis]
  exact h

end Series
end
end FilasR6.Gau
