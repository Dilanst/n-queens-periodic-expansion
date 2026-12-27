import GaussR6H
import GaussR6C

/-! Paso de los coeficientes de `DosL` a series de Laurent en τ, con u = τ² y los puertos reescalados. -/
namespace FilasR6.Gau
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

def dobla : Lau →+* Lau := HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2:ℤ))
  (fun a b h => by simpa using h) (fun a b => by simp)

/-- Se lee el grado cero en z y se pone u = τ². -/
def baja0 : DosL →+* Lau := dobla.comp (PowerSeries.constantCoeff Lau)
def subeT : Tau →+* Lau :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map Complex.ofRealHom)

abbrev tL : Lau := HahnSeries.single 1 1
abbrev kL : ℝ →+* Lau := subeT.comp cte
def tI : Lau := HahnSeries.single (-1) 1

theorem tLI : tL * tI = 1 := by
  rw [tI,HahnSeries.single_mul_single]
  simp

theorem leeBaja0 (X : DosL) (g : ℤ) : (baja0 X).coeff (2*g) = leeL X 0 g := by
  rw [leeL,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact HahnSeries.embDomain_coeff

theorem leeSubeT (f : Tau) (n : ℕ) : (subeT f).coeff (n:ℤ) = ((PowerSeries.coeff ℝ n f : ℝ) : ℂ) := by
  unfold subeT
  rw [RingHom.comp_apply,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_map]
  rfl

theorem subeTau : subeT tau = tL := by
  unfold subeT
  rw [RingHom.comp_apply,PowerSeries.map_X,HahnSeries.ofPowerSeries_X]

theorem kLForma (x : ℝ) : kL x = HahnSeries.C (x:ℂ) := by
  change subeT (cte x) = _
  unfold subeT
  rw [RingHom.comp_apply,PowerSeries.map_C,HahnSeries.ofPowerSeries_C]
  rfl

theorem bajaFija (c : ℂ) : baja0 (sube (fija c)) = HahnSeries.C c := by
  unfold baja0 sube fija
  rw [RingHom.comp_apply,RingHom.comp_apply,PowerSeries.map_C,PowerSeries.constantCoeff_C,
    HahnSeries.ofPowerSeries_C]
  exact HahnSeries.embDomainRingHom_C

theorem bajaNum (x : ℝ) : baja0 (num (x:ℂ)) = kL x := by rw [num,bajaFija,kLForma]

theorem bajaU : baja0 (sube u) = tL^2 := by
  unfold baja0 sube u
  rw [RingHom.comp_apply,PowerSeries.map_C,PowerSeries.constantCoeff_C,HahnSeries.ofPowerSeries_X]
  refine HahnSeries.embDomain_single.trans ?_
  rw [pow_two,HahnSeries.single_mul_single]
  simp

theorem bajaUi : baja0 ui = tI^2 := by
  unfold baja0 ui
  rw [RingHom.comp_apply,PowerSeries.constantCoeff_C]
  refine HahnSeries.embDomain_single.trans ?_
  rw [tI,pow_two,HahnSeries.single_mul_single]
  simp

def pesoPto (p : Pto) : Lau := if p.1 = .sitio then tI else tL

section Entrada
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (d : Lin → Lin → ℝ)
  (hd : ∀ x y, (if x ∈ A.S ∧ y ∈ A.S then totalPaq (A.E x y) else 0) = (d x y : ℂ))

include hd in
theorem bajaQ0 (p q : Pto) : baja0 (Q0 A p q) = pesoPto p * pesoPto q * qT kL tL d p q := by
  have hc : baja0 (sube (campoE A p.2 q.2)) = tL^2 * kL (d p.2 q.2) := by
    rw [kLForma,← hd,campoE]
    split
    · rw [map_mul,map_mul,bajaFija,bajaU,mul_comm]
    · simp
  have h1 := tLI
  have hs (a : Modo) : baja0 (signoM a) = signoT a := by cases a <;> simp [signoM,signoT]
  have hi (a b : Modo) : baja0 (identidad a b) = pesoPto (a,p.2) * pesoPto (b,q.2) * idT tL a b := by
    cases a <;> cases b <;> simp only [identidad,pesoPto,idT,map_neg,map_one,map_zero,bajaU,if_true,
      if_false,reduceCtorEq,mul_zero]
    all_goals first
      | linear_combination -h1
      | linear_combination (tL*tI+1) * h1
      | linear_combination tL^2 * h1
      | ring
  have hg (p : Pto) : pesoPto p * gradoT tL p.1 = tL := by
    obtain ⟨a,x⟩ := p
    cases a <;> simp only [pesoPto,gradoT,if_true,if_false,reduceCtorEq,mul_one]
    linear_combination tL * h1
  have hi' : baja0 (if p.2 = q.2 then identidad p.1 q.1 else 0) =
      pesoPto p * pesoPto q * (if p.2 = q.2 then idT tL p.1 q.1 else 0) := by
    by_cases h : p.2 = q.2
    · rw [if_pos h,if_pos h]; exact hi p.1 q.1
    · rw [if_neg h,if_neg h,map_zero,mul_zero]
  rw [q0Forma,map_add,map_mul,map_mul,hs,hs,hc,hi',qT]
  linear_combination -(signoT p.1 * signoT q.1 * kL (d p.2 q.2) * tL) * hg q -
    (signoT p.1 * signoT q.1 * kL (d p.2 q.2) * pesoPto q * gradoT tL q.1) * hg p

/-- El cambio de puertos completo. -/
def cambioP : MvPolynomial Pto DosL →+* MvPolynomial Pto Lau := lleva baja0 pesoPto

include hd in
theorem leeCambio (F : MvPolynomial Pto DosL) (G : MvPolynomial Pto Tau) (n : ℕ)
    (h : MvPolynomial.C (tL^n) * cambioP F = lleva subeT 1 G) (g : ℕ) :
    leeL (gaussL (Q0 A) F) 0 g = ((PowerSeries.coeff ℝ (2*g+n) (gaussL (qT cte tau d) G) : ℝ) : ℂ) := by
  have h1 : tL^n * baja0 (gaussL (Q0 A) F) = subeT (gaussL (qT cte tau d) G) := by
    rw [valorLleva,← h,subeTau,gaussC,cambia baja0 pesoPto (bajaQ0 A d hd)]
    rfl
  have hn : tL^n = HahnSeries.single (n:ℤ) 1 := by
    rw [HahnSeries.single_pow]
    simp
  rw [← leeBaja0,← leeSubeT,← h1,hn,show ((2*g+n:ℕ):ℤ) = 2*(g:ℤ) + (n:ℤ) by push_cast; ring,
    HahnSeries.coeff_single_mul_add,one_mul]

end Entrada

section Vertices
variable {s : ℕ} {K : ℝ} {M : Motor s K}

theorem cambioC (c : DosL) : cambioP (MvPolynomial.C c) = MvPolynomial.C (baja0 c) := llevaC _ _ _
theorem cambioX (p : Pto) : cambioP (MvPolynomial.X p) = MvPolynomial.C (pesoPto p) * MvPolynomial.X p :=
  llevaX _ _ _

theorem repartoLibre {P : Type} [CommRing P] (w v i x y : P) (h : v * i = 1) (j : ℕ) :
    w * (i^2-1) * (v * y)^(j+2) + w * (v * x)^(j+2) =
      w * v^(j+2) * x^(j+2) + w * (v^j - v^(j+2)) * y^(j+2) := by
  linear_combination w * y^(j+2) * v^j * (v * i + 1) * h

theorem cambioNudos (B : ℕ) : cambioP (nudosM M B) = pot kL tL (lineasDe M.T) B := by
  have h1 := tLI
  unfold nudosM familia pot
  rw [sum_product,Fintype.sum_bool,← sum_add_distrib,sum_product,map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := (mem_Icc.mp hl).1
  simp only [vertice,Vertice.mono,List.map_replicate,List.prod_replicate,if_true,Bool.false_eq_true,
    if_false,mul_one,map_add,map_mul,map_pow,map_sub,map_one,cambioC,cambioX,bajaNum,bajaUi]
  rw [show pesoPto (Modo.libre,x) = tL from rfl,show pesoPto (Modo.nudo,x) = tL from rfl]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ l by omega)
  rw [Nat.add_sub_cancel]
  have h2 : (MvPolynomial.C tL * MvPolynomial.C tI : MvPolynomial Pto Lau) = 1 := by
    rw [← MvPolynomial.C_mul,h1,MvPolynomial.C_1]
  exact repartoLibre _ _ _ _ _ h2 j

/-- La exponencial de los nudos, término a término. -/
theorem cambioEx (B : ℕ) : cambioP (∑ n ∈ range (B+1), MvPolynomial.C (fac n) * nudosM M B ^ n) =
    exN kL tL (lineasDe M.T) B := by
  unfold exN expo
  rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul,map_pow,cambioC,cambioNudos]
  refine congrArg (fun c => MvPolynomial.C c * _) ?_
  refine Eq.trans ?_ (bajaNum _)
  rw [fac]
  push_cast
  rfl

/-- Los factores de línea, contados por línea. -/
theorem cambioLineas (S : Finset Lin) (l : List Lin) (hl : ∀ x ∈ l, x ∈ S) :
    MvPolynomial.C (tL^l.length) *
      cambioP ((l.map fun x => 1 + MvPolynomial.X (Modo.sitio,x)).prod) =
      ∏ x ∈ S, yT tL x ^ (l : Multiset Lin).count x := by
  have h1 : MvPolynomial.C (tL^l.length) *
      cambioP ((l.map fun x => 1 + MvPolynomial.X (Modo.sitio,x)).prod) =
      (l.map fun x => (yT tL x : MvPolynomial Pto Lau)).prod := by
    clear hl
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← ih,map_mul,map_add,map_one,
        cambioX,List.length_cons,pow_succ,MvPolynomial.C_mul,show pesoPto (Modo.sitio,x) = tI from rfl,yT]
      have h2 : (MvPolynomial.C tL * MvPolynomial.C tI : MvPolynomial Pto Lau) = 1 := by
        rw [← MvPolynomial.C_mul,tLI,MvPolynomial.C_1]
      linear_combination MvPolynomial.C (tL^l.length) * MvPolynomial.X (Modo.sitio,x) *
        cambioP ((l.map fun x => 1 + MvPolynomial.X (Modo.sitio,x)).prod) * h2
  have h2 := Finset.prod_multiset_map_count (l : Multiset Lin) (fun x => (yT tL x : MvPolynomial Pto Lau))
  rw [Multiset.map_coe,Multiset.prod_coe] at h2
  rw [h1,h2]
  refine Finset.prod_subset (fun x hx => hl x (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hx)))
    fun x _ hx => ?_
  rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h)),pow_zero]

theorem subeEx (S : Finset Lin) (B : ℕ) : lleva subeT 1 (exN cte tau S B) = exN kL tL S B := by
  rw [exLleva,subeTau]

theorem subeY (S : Finset Lin) (k : Lin → ℕ) :
    lleva subeT 1 (∏ x ∈ S, yT tau x ^ k x) = ∏ x ∈ S, yT tL x ^ k x := by
  simp only [map_prod,map_pow,yLleva,subeTau]

end Vertices
end
end FilasR6.Gau
