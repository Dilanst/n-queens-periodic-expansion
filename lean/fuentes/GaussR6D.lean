import GaussR6C

/-! Ley de absorción. La igualdad se demuestra en el cociente por z^(N+1), donde es exacta. -/
namespace FilasR6.Gau
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

abbrev zL : DosL := PowerSeries.X
theorem subeZ1 : sube (PowerSeries.X : Dos) = zL := PowerSeries.map_X _

theorem leeModulo {n : ℕ} {X Y : DosL} (h : zL^n ∣ X - Y) {a : ℕ} (ha : a < n) (g : ℤ) :
    leeL X a g = leeL Y a g := by
  have e := PowerSeries.X_pow_dvd_iff.mp h a ha
  rw [map_sub] at e
  rw [leeL,leeL,sub_eq_zero.mp e]

theorem potencia {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι Dos)
    (h : ∀ i j, (PowerSeries.X:Dos) ∣ B i j) (n : ℕ) (i j : ι) : (PowerSeries.X:Dos)^n ∣ (B^n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => mul_dvd_mul (ih i k) (h k j)

theorem sitioDivide (i j : ReinasExtraccion.Linea) : (PowerSeries.X:Dos) ∣ sitio A.δ i j := by
  refine Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right ?_ _
  rw [pow_succ]
  exact dvd_mul_left _ _

def Hm : Matrix A.S A.S Dos := matriz A.S (sitio A.δ)
def Bm : Matrix A.S A.S Dos := matriz A.S (base A.β)
def Gm : Matrix A.S A.S Dos := giro A.S A.β A.δ

theorem giroForma : Gm A = -(Bm A) * Hm A := by
  rw [Gm,giro,neg_one_smul,Matrix.neg_mul]
  rfl

theorem mitad : num (1/2) + num (1/2) = 1 := by
  rw [num,← map_add,← map_add]
  norm_num

def pie (i : A.S) : Pto := (Modo.sitio,i.1)

/-- Vértice cuadrático con pesos cualesquiera; `cuadro` es el caso de la tabla de sitios. -/
def cuadroCon (H : Matrix A.S A.S Dos) : MvPolynomial Pto DosL := cuad (pie A) (H.map sube) (num (1/2))

theorem cuadroForma : cuadro A = cuadroCon A (Hm A) := by
  unfold cuadro cuadroCon cuad
  rw [← sum_coe_sort A.S (fun i => ∑ j ∈ A.S, MvPolynomial.C (num (1/2) * sube (sitio A.δ i j)) *
    (MvPolynomial.X (Modo.sitio,i) * MvPolynomial.X (Modo.sitio,j)))]
  refine sum_congr rfl fun i _ => ?_
  exact (sum_coe_sort A.S (fun j => MvPolynomial.C (num (1/2) * sube (sitio A.δ i.1 j)) *
    (MvPolynomial.X (Modo.sitio,i.1) * MvPolynomial.X (Modo.sitio,j)))).symm

/-- Funcional con los cuadrados dentro. -/
def fi (F : MvPolynomial Pto DosL) : DosL :=
  gaussL (Q0 A) (expo (fun k => MvPolynomial.C (fac k)) A.N (cuadro A) * F)

theorem fiForma (F : MvPolynomial Pto DosL) :
    ∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k * F) = fi A F := by
  unfold fi expo
  rw [sum_mul,map_sum]
  exact sum_congr rfl fun k _ => by rw [mul_assoc,gaussC]; rfl

section Cociente
variable (hp : LeyPaso) (ht : Tramos A)

theorem haceCero {R : Type} [CommRing R] {f : DosL →+* R} {n : ℕ} (hz : f zL ^ n = 0) {X : DosL}
    (h : zL^n ∣ X) : f X = 0 := by
  obtain ⟨Y,rfl⟩ := h
  rw [map_mul,map_pow,hz,zero_mul]

theorem subeDivide {n : ℕ} {X : Dos} (h : (PowerSeries.X:Dos)^n ∣ X) : zL^n ∣ sube X := by
  have := map_dvd sube h
  rwa [map_pow,subeZ1] at this

theorem llevaUno {R : Type} [CommRing R] (f : DosL →+* R) (H : Matrix A.S A.S Dos) :
    lleva f 1 (cuadroCon A H) = cuad (pie A) (H.map (f.comp sube)) (f (num (1/2))) := by
  unfold cuadroCon cuad
  simp only [map_sum,map_mul,llevaC,llevaX,Pi.one_apply,MvPolynomial.C_1,one_mul]
  rfl

include hp ht in
theorem absorbeEn {R : Type} [CommRing R] (f : DosL →+* R) (hz : f zL ^ (A.N+1) = 0)
    (F : MvPolynomial Pto DosL) : f (fi A F) = f (fi A 1) * f (gauss (QC A) F) := by
  let Hz : Matrix A.S A.S R := (Hm A).map (f.comp sube)
  let Q := fun p q => f (Q0 A p q)
  let W := fun p q => f (QC A p q)
  have he : Function.Injective (pie A) := fun i j h => Subtype.ext (congrArg Prod.snd h)
  have hS : sitiosM (pie A) Q = (-(Bm A)).map (f.comp sube) := by
    apply Matrix.ext
    intro i j
    change f (Q0 A (Modo.sitio,i.1) (Modo.sitio,j.1)) = f (sube _)
    rw [sitioSitio A ht]
    rfl
  have hG : sitiosM (pie A) Q * Hz = (Gm A).map (f.comp sube) := by
    rw [hS,giroForma,Matrix.map_mul]
  have hpot (l : ℕ) : ((Gm A).map (f.comp sube))^l = ((Gm A)^l).map (f.comp sube) :=
    (map_pow (RingHom.mapMatrix (f.comp sube)) (Gm A) l).symm
  have hM : (sitiosM (pie A) Q * Hz)^(A.N+1) = 0 := by
    rw [hG,hpot]
    apply Matrix.ext
    intro i j
    exact haceCero hz (subeDivide (potencia (Gm A) (positivo A.S A.β A.δ) _ i j))
  have hC : (cuad (pie A) Hz (f (num (1/2))))^(A.N+1) = 0 := by
    have hd : MvPolynomial.C (f zL) ∣ cuad (pie A) Hz (f (num (1/2))) := by
      refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
      refine map_dvd MvPolynomial.C (Dvd.dvd.mul_left ?_ _)
      change f zL ∣ f (sube (sitio A.δ i.1 j.1))
      rw [← subeZ1]
      exact map_dvd f (map_dvd sube (sitioDivide A i.1 j.1))
    have := pow_dvd_pow_of_dvd hd (A.N+1)
    rw [← map_pow,hz,map_zero] at this
    exact zero_dvd_iff.mp this
  have hv : vestido (pie A) Q Hz A.N = (Hm A * ∑ l ∈ range A.N, Gm A ^ l).map (f.comp sube) := by
    have h0 : (Hm A * Gm A ^ A.N).map (f.comp sube) = 0 := by
      apply Matrix.ext
      intro i j
      refine haceCero hz (subeDivide ?_)
      rw [Matrix.mul_apply,pow_succ']
      exact Finset.dvd_sum fun k _ => mul_dvd_mul (sitioDivide A i.1 k.1)
        (potencia (Gm A) (positivo A.S A.β A.δ) _ k j)
    have h1 : (∑ l ∈ range (A.N+1), (Gm A).map (f.comp sube) ^ l) =
        (∑ l ∈ range (A.N+1), Gm A ^ l).map (f.comp sube) := by
      simp only [hpot]
      exact (map_sum (RingHom.mapMatrix (f.comp sube)) (fun l => Gm A ^ l) (range (A.N+1))).symm
    unfold vestido
    rw [hG]
    refine (congrArg (Hz * ·) h1).trans ?_
    change (Hm A).map (f.comp sube) * _ = _
    rw [← Matrix.map_mul,sum_range_succ,mul_add]
    rw [Matrix.map_add _ (map_add (f.comp sube)),h0,add_zero]
  have key := absorbe (R:=R) he (H:=Hz) (Q:=Q) (m:=f (num (1/2)))
    (fun i j => congrArg (f.comp sube) (A.sim.2.2 i.1 j.1))
    (by rw [← map_add,mitad,map_one]) hp (fun p q => congrArg f (q0Sim A p q))
    (c:=fun k => f (fac k)) (fun k => by rw [← map_natCast f,← map_mul,facSucesor]) hC hM W
    (fun p q => congrArg f (aristaSim A p q)) (fun p q => by
      change f (QC A p q) = _
      rw [qcForma A ht,map_add,map_sum,hv]
      refine congrArg₂ (·+·) rfl (sum_congr rfl fun i _ => ?_)
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul,map_mul]
      rfl) (lleva f 1 F)
  have hE : lleva f 1 (expo (fun k => MvPolynomial.C (fac k)) A.N (cuadro A)) =
      expo (fun k => MvPolynomial.C (f (fac k))) A.N (cuad (pie A) Hz (f (num (1/2)))) := by
    unfold expo
    rw [map_sum,cuadroForma]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul,llevaC,map_pow,llevaUno]
  have h1 (P : MvPolynomial Pto DosL) : f (gaussL (Q0 A) P) = gaussL Q (lleva f 1 P) :=
    cambia f 1 (fun p q => by rw [Pi.one_apply,Pi.one_apply,one_mul,one_mul]) P
  have h2 (P : MvPolynomial Pto DosL) : f (gaussL (QC A) P) = gaussL W (lleva f 1 P) :=
    cambia f 1 (fun p q => by rw [Pi.one_apply,Pi.one_apply,one_mul,one_mul]) P
  rw [fi,fi,mul_one,h1,h1,map_mul,hE,key]
  exact congrArg (_ * ·) (h2 F).symm

include hp ht in
theorem absorbeCociente (F : MvPolynomial Pto DosL) :
    zL^(A.N+1) ∣ fi A F - fi A 1 * gauss (QC A) F := by
  let I : Ideal DosL := Ideal.span {zL^(A.N+1)}
  let q : DosL →+* DosL ⧸ I := Ideal.Quotient.mk I
  have hz : q zL ^ (A.N+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := absorbeEn A hp ht q hz F
  rw [← map_mul] at h
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)

end Cociente
/-! ### El factor común y su ecuación -/

/-- Las series sin z, dentro de las de Laurent. -/
def quietas : Subring DosL := (sube.comp (PowerSeries.C Aux)).range

theorem hafEn {α R : Type} [CommRing R] (Q : α → α → R) (S : Subring R) (n : ℕ) :
    ∀ l : List α, l.length = n → (∀ p ∈ l, ∀ q ∈ l, Q p q ∈ S) → haf Q l ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl h
    cases l with
    | nil => rw [hafNada]; exact S.one_mem
    | cons p l =>
      rw [hafAbre]
      refine S.sum_mem fun i _ => S.mul_mem (h p (by simp) _ (List.mem_cons_of_mem _ (List.get_mem l i))) ?_
      have hs (q : α) (hq : q ∈ l.eraseIdx i) : q ∈ l := (List.eraseIdx_sublist l i).subset hq
      refine ih (l.eraseIdx i).length ?_ _ rfl fun a ha b hb =>
        h a (List.mem_cons_of_mem _ (hs a ha)) b (List.mem_cons_of_mem _ (hs b hb))
      have := List.length_eraseIdx_le l i
      simp only [List.length_cons] at hl
      omega

def primaM (H : Matrix A.S A.S Dos) : Matrix A.S A.S Dos := fun i j => dz (H i j)

theorem abreCuadro (H : Matrix A.S A.S Dos) (k : ℕ) (G : MvPolynomial Pto DosL) :
    gaussL (Q0 A) (cuadro A ^ k * (cuadroCon A H * G)) = ∑ i, ∑ j, num (1/2) * sube (H i j) *
      gaussL (Q0 A) (cuadro A ^ k * (MvPolynomial.X (pie A i) * (MvPolynomial.X (pie A j) * G))) := by
  unfold cuadroCon cuad
  rw [sum_mul,mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← gaussC]
  congr 1
  change _ = MvPolynomial.C (num (1/2) * sube (H i j)) * _
  simp only [Matrix.map_apply]
  ring

variable (ht : Tramos A)
include ht

theorem baseQuieta (i j : A.S) : ∃ y : Aux, Bm A i j = PowerSeries.C Aux y := by
  refine ⟨(if i.1 = j.1 then 1 else 0) - PowerSeries.C ℂ (totalPaq (A.E i.1 j.1)) * PowerSeries.X,?_⟩
  change base A.β i.1 j.1 = _
  rw [baseForma A ht _ _ i.2 j.2,map_sub,map_mul]
  by_cases h : i.1 = j.1 <;> simp [h,fija,u]

/-- El valor de una potencia es una serie ordinaria y su derivada en z cambia un sitio por el suyo. -/
theorem valorPotencia (k : ℕ) : ∀ m : Pto →₀ ℕ, (∀ p ∈ m.support, p.1 = Modo.sitio ∧ p.2 ∈ A.S) →
    ∃ Y : Dos, gaussL (Q0 A) (cuadro A ^ k * MvPolynomial.monomial m 1) = sube Y ∧
      sube (dz Y) = (k:DosL) * gaussL (Q0 A) (cuadro A ^ (k-1) *
        (cuadroCon A (primaM A (Hm A)) * MvPolynomial.monomial m 1)) := by
  induction k with
  | zero =>
    intro m hm
    have h : haf (Q0 A) (Finsupp.toMultiset m).toList ∈ quietas := by
      refine hafEn _ _ _ _ rfl fun p hp q hq => ?_
      have hp' := hm p ((Finsupp.mem_toMultiset m p).mp (Multiset.mem_toList.mp hp))
      have hq' := hm q ((Finsupp.mem_toMultiset m q).mp (Multiset.mem_toList.mp hq))
      obtain ⟨a,i⟩ := p
      obtain ⟨b,j⟩ := q
      obtain ⟨rfl,hi⟩ := hp'
      obtain ⟨rfl,hj⟩ := hq'
      obtain ⟨y,hy⟩ := baseQuieta A ht ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨-y,?_⟩
      rw [sitioSitio A ht ⟨i,hi⟩ ⟨j,hj⟩]
      change sube (PowerSeries.C Aux (-y)) = sube (-Bm A ⟨i,hi⟩ ⟨j,hj⟩)
      rw [hy,map_neg]
    obtain ⟨y,hy⟩ := h
    refine ⟨PowerSeries.C Aux y,?_,?_⟩
    · rw [pow_zero,one_mul,gaussMonomio,one_mul]
      exact hy.symm
    · rw [show dz (PowerSeries.C Aux y) = 0 from PowerSeries.derivative_C _,map_zero,Nat.cast_zero,zero_mul]
  | succ k ih =>
    intro m hm
    have hx (i j : A.S) : ∃ Y : Dos, gaussL (Q0 A) (cuadro A ^ k * (MvPolynomial.X (pie A i) *
          (MvPolynomial.X (pie A j) * MvPolynomial.monomial m 1))) = sube Y ∧
        sube (dz Y) = (k:DosL) * gaussL (Q0 A) (cuadro A ^ (k-1) * (cuadroCon A (primaM A (Hm A)) *
          (MvPolynomial.X (pie A i) * (MvPolynomial.X (pie A j) * MvPolynomial.monomial m 1)))) := by
      have e : (MvPolynomial.X (pie A i) * (MvPolynomial.X (pie A j) * MvPolynomial.monomial m 1) :
          MvPolynomial Pto DosL) =
          MvPolynomial.monomial (Finsupp.single (pie A i) 1 + (Finsupp.single (pie A j) 1 + m)) 1 := by
        rw [MvPolynomial.X,MvPolynomial.X,MvPolynomial.monomial_mul,MvPolynomial.monomial_mul,
          one_mul,one_mul]
      rw [e]
      refine ih _ fun p hp => ?_
      rcases mem_union.mp (Finsupp.support_add hp) with h|h
      · rw [mem_singleton.mp (Finsupp.support_single_subset h)]; exact ⟨rfl,i.2⟩
      rcases mem_union.mp (Finsupp.support_add h) with h|h
      · rw [mem_singleton.mp (Finsupp.support_single_subset h)]; exact ⟨rfl,j.2⟩
      · exact hm p h
    choose Y h1 h2 using hx
    have hd (c : ℂ) (U V : Dos) : dz (fija c * U * V) = fija c * dz U * V + fija c * U * dz V := by
      have h : dz (fija c) = 0 := PowerSeries.derivative_C _
      rw [dzProducto,dzProducto,h]
      ring
    refine ⟨∑ i, ∑ j, fija (1/2) * Hm A i j * Y i j,?_,?_⟩
    · conv_lhs => rw [pow_succ,mul_assoc]
      nth_rewrite 2 [cuadroForma]
      rw [abreCuadro,sumaSube]
      refine sum_congr rfl fun i _ => ?_
      rw [sumaSube]
      refine sum_congr rfl fun j _ => ?_
      rw [h1,map_mul,map_mul]
      rfl
    · have e1 : ((k+1:ℕ):DosL) * gaussL (Q0 A) (cuadro A ^ (k+1-1) *
          (cuadroCon A (primaM A (Hm A)) * MvPolynomial.monomial m 1)) =
          gaussL (Q0 A) (cuadro A ^ k * (cuadroCon A (primaM A (Hm A)) * MvPolynomial.monomial m 1)) +
          (k:DosL) * gaussL (Q0 A) (cuadro A ^ (k-1) * (cuadroCon A (Hm A) *
            (cuadroCon A (primaM A (Hm A)) * MvPolynomial.monomial m 1))) := by
        rw [Nat.add_sub_cancel,Nat.cast_succ,add_mul,one_mul,add_comm]
        congr 1
        cases k with
        | zero => rw [Nat.cast_zero,zero_mul,zero_mul]
        | succ k =>
          rw [Nat.add_sub_cancel,← cuadroForma,pow_succ,mul_assoc]
      rw [e1,abreCuadro,abreCuadro,mul_sum,← sum_add_distrib,map_sum,sumaSube]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum,← sum_add_distrib,map_sum,sumaSube]
      refine sum_congr rfl fun j _ => ?_
      rw [hd,map_add,map_mul,map_mul,map_mul,map_mul,h1,h2]
      rw [show (MvPolynomial.X (pie A i) * (MvPolynomial.X (pie A j) *
        (cuadroCon A (primaM A (Hm A)) * MvPolynomial.monomial m 1)) : MvPolynomial Pto DosL) =
          cuadroCon A (primaM A (Hm A)) * (MvPolynomial.X (pie A i) * (MvPolynomial.X (pie A j) *
            MvPolynomial.monomial m 1)) by ring]
      change _ + num (1/2) * sube (Hm A i j) * _ = _
      rw [mul_left_comm (k:DosL)]
      rfl

/-- El factor común es una serie ordinaria; su derivada es el funcional con un sitio derivado. -/
theorem factorComun : ∃ W : Dos, fi A 1 = sube W ∧
    zL^A.N ∣ sube (dz W) - fi A (cuadroCon A (primaM A (Hm A))) := by
  choose Y h1 h2 using fun k => valorPotencia A ht k 0 (by simp)
  have h0 : (MvPolynomial.monomial (0 : Pto →₀ ℕ) (1:DosL)) = 1 := rfl
  simp only [h0,mul_one] at h1 h2
  refine ⟨∑ k ∈ range (A.N+1), fija ((k.factorial:ℂ)⁻¹) * Y k,?_,?_⟩
  · rw [← fiForma,sumaSube]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_one,map_mul,← h1]
    rfl
  · have hd (k : ℕ) : sube (dz (fija ((k.factorial:ℂ)⁻¹) * Y k)) = fac k * ((k:DosL) *
        gaussL (Q0 A) (cuadro A ^ (k-1) * cuadroCon A (primaM A (Hm A)))) := by
      have h : dz (fija ((k.factorial:ℂ)⁻¹)) = 0 := PowerSeries.derivative_C _
      rw [dzProducto,h,← h2,mul_zero,add_zero,map_mul]
      rfl
    have e : sube (dz (∑ k ∈ range (A.N+1), fija ((k.factorial:ℂ)⁻¹) * Y k)) = ∑ k ∈ range A.N,
        fac k * gaussL (Q0 A) (cuadro A ^ k * cuadroCon A (primaM A (Hm A))) := by
      rw [map_sum,sumaSube,sum_range_succ',hd 0,Nat.cast_zero,zero_mul,mul_zero,add_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [hd,← mul_assoc,mul_comm (fac _),facSucesor,Nat.add_sub_cancel]
    have hz : zL^A.N ∣ gaussL (Q0 A) (cuadro A ^ A.N * cuadroCon A (primaM A (Hm A))) := by
      have hc : MvPolynomial.C zL ∣ cuadro A := by
        refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
        refine map_dvd MvPolynomial.C (Dvd.dvd.mul_left ?_ _)
        rw [← subeZ1]
        exact map_dvd sube (sitioDivide A i j)
      obtain ⟨P,hP⟩ := pow_dvd_pow_of_dvd hc A.N
      rw [hP,← map_pow,mul_assoc,gaussC]
      exact dvd_mul_right _ _
    rw [e,← fiForma,sum_range_succ,sub_add_eq_sub_sub]
    change zL^A.N ∣ _ - ∑ k ∈ range A.N, fac k * gaussL (Q0 A) _ - fac A.N * gaussL (Q0 A) _
    rw [sub_self,zero_sub]
    exact dvd_neg.mpr (Dvd.dvd.mul_left hz _)

omit ht in
theorem traspone (H : Matrix A.S A.S Dos) (hh : ∀ i j, H i j = H j i) (P : Matrix A.S A.S Dos) :
    ∑ i, ∑ j, H i j * P i j = Matrix.trace (P * H) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hh i j,mul_comm]

/-- La entrada absorbida entre dos sitios es la serie geométrica del giro. -/
theorem qcSitios (i j : A.S) : QC A (pie A i) (pie A j) =
    sube (((∑ l ∈ range (A.N+1), Gm A ^ l) * -Bm A) i j) := by
  have hm : (∑ l ∈ range (A.N+1), Gm A ^ l) * -Bm A =
      -Bm A + -Bm A * (Hm A * ∑ l ∈ range A.N, Gm A ^ l) * -Bm A := by
    rw [geom_sum_succ,add_mul,one_mul,add_comm,← Matrix.mul_assoc (-Bm A) (Hm A),← giroForma]
  rw [qcForma A ht,hm,Matrix.add_apply,map_add]
  refine congrArg₂ (·+·) (sitioSitio A ht i j) ?_
  rw [Matrix.mul_apply,sumaSube,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply,sum_mul,sumaSube]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul,map_mul]
  exact congrArg₂ (·*·) (congrArg₂ (·*·) (sitioSitio A ht i a) rfl) (sitioSitio A ht k j)

omit ht in
theorem dosPuertos {α R : Type} [CommRing R] (hp : LeyPaso) {Q : α → α → R} (hs : ∀ a b, Q a b = Q b a)
    (p q : α) : gaussL Q (MvPolynomial.X p * MvPolynomial.X q) = Q p q := by
  rw [pasoEn hp hs p _ {q} (fun r hr => by
    obtain ⟨c,hc,h⟩ := (MvPolynomial.mem_vars r).mp hr
    rw [mem_singleton.mp (Finsupp.support_single_subset hc)] at h
    exact Finsupp.support_single_subset h),sum_singleton,MvPolynomial.pderiv_X_self,gauss1,mul_one]

theorem derivadaVestida (hp : LeyPaso) : gauss (QC A) (cuadroCon A (primaM A (Hm A))) =
    sube (dz (circulos (Gm A) A.N) + fija (1/2) * Matrix.trace (Gm A ^ A.N * prima (Gm A))) := by
  have hB : prima (-Bm A) = 0 := by
    apply Matrix.ext
    intro i j
    obtain ⟨y,hy⟩ := baseQuieta A ht i j
    change dz (-Bm A i j) = 0
    rw [hy,map_neg]
    exact neg_eq_zero.mpr (PowerSeries.derivative_C _)
  have hg : prima (Gm A) = -Bm A * primaM A (Hm A) := by
    rw [giroForma,primaPor,hB,Matrix.zero_mul,zero_add]
    rfl
  have h1 : gauss (QC A) (cuadroCon A (primaM A (Hm A))) = sube (fija (1/2) *
      ∑ i, ∑ j, primaM A (Hm A) i j * ((∑ l ∈ range (A.N+1), Gm A ^ l) * -Bm A) i j) := by
    change gaussL (QC A) _ = _
    unfold cuadroCon cuad
    rw [map_sum,mul_sum,sumaSube]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum,mul_sum,sumaSube]
    refine sum_congr rfl fun j _ => ?_
    rw [gaussC,dosPuertos hp (aristaSim A),qcSitios A ht,map_mul,map_mul,← mul_assoc]
    rfl
  have h2 : Matrix.trace ((∑ l ∈ range (A.N+1), Gm A ^ l) * -Bm A * primaM A (Hm A)) =
      2 * dz (circulos (Gm A) A.N) + Matrix.trace (Gm A ^ A.N * prima (Gm A)) := by
    rw [derivaCirculos,Matrix.mul_assoc,← hg,sum_mul,Matrix.trace_sum,sum_range_succ]
  have hf : fija (1/2) * 2 = 1 := by
    rw [show (2:Dos) = fija 2 by rw [map_ofNat],← map_mul]
    norm_num
  have hh (i j : A.S) : primaM A (Hm A) i j = primaM A (Hm A) j i :=
    congrArg dz (A.sim.2.2 i.1 j.1)
  rw [h1,traspone A _ hh,h2,mul_add,← mul_assoc,hf,one_mul]

omit ht in
/-- Ley de absorción: el factor común es el de los ciclos puros. -/
theorem leyAbsorcion (hp : LeyPaso) : LeyAbsorcion := by
  intro s K M A ht
  obtain ⟨W,hW,hd⟩ := factorComun A ht
  refine ⟨W,fun F a ha g => ?_,fun G a ha g _ => ?_⟩
  · rw [fiForma,← hW]
    exact leeModulo (absorbeCociente A hp ht F) (Nat.lt_succ_of_le ha) g
  · have hc : dos M.ciclos = circulos (Gm A) A.N :=
      (congrArg dos (funext fun a => funext fun g => A.puro a g)).trans
        (ReinasCierreDos.Productos.abarca A.S A.β A.δ A.N)
    have h1 := absorbeCociente A hp ht (cuadroCon A (primaM A (Hm A)))
    rw [hW,derivadaVestida A ht hp] at h1
    have h2 : zL^A.N ∣ sube (fija (1/2) * Matrix.trace (Gm A ^ A.N * prima (Gm A))) := by
      refine subeDivide (Dvd.dvd.mul_left ?_ _)
      refine Finset.dvd_sum fun i _ => ?_
      rw [Matrix.diag_apply,Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (potencia (Gm A) (positivo A.S A.β A.δ) _ i k) _
    have h3 : zL^A.N ∣ sube (dz W) - sube (dz (dos M.ciclos) * W) := by
      rw [hc]
      have e : sube (dz W) - sube (dz (circulos (Gm A) A.N) * W) =
          (sube (dz W) - fi A (cuadroCon A (primaM A (Hm A)))) +
          (fi A (cuadroCon A (primaM A (Hm A))) - sube W * sube (dz (circulos (Gm A) A.N) +
            fija (1/2) * Matrix.trace (Gm A ^ A.N * prima (Gm A)))) +
          sube W * sube (fija (1/2) * Matrix.trace (Gm A ^ A.N * prima (Gm A))) := by
        rw [map_mul,map_add sube (dz (circulos (Gm A) A.N))]
        ring
      rw [e]
      exact dvd_add (dvd_add hd ((pow_dvd_pow _ (Nat.le_succ _)).trans h1)) (Dvd.dvd.mul_left h2 _)
    have h4 := leeModulo h3 ha (g:ℤ)
    rwa [leeSube,leeSube] at h4

end
end FilasR6.Gau
