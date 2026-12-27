import FilasR6Meta

/-! Ensamblaje: las leyes de FilasR6Meta implican la ley general de pesos, y ésta implica
`ReinasC2Absorcion.filas` y la hoja. Aquí no se demuestra ninguna de las leyes. -/
namespace FilasR6
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open ReinasC2Pesos.Ventanas (todos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-! ## Paso entre las dos lecturas -/

theorem leeSube (X : Dos) (a g : ℕ) : leeL (sube X) a (g:ℤ) = lee X a g := by
  unfold leeL sube lee
  rw [PowerSeries.coeff_map]
  exact HahnSeries.ofPowerSeries_apply_coeff _ _

theorem subeNegativo (X : Dos) (a : ℕ) (g : ℤ) (hg : g < 0) : leeL (sube X) a g = 0 := by
  unfold leeL sube
  rw [PowerSeries.coeff_map]
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_range
  rintro ⟨n,hn⟩
  have : ((n:ℕ):ℤ) = g := by simpa using hn
  omega

def bajar (X : DosL) : Dos := dos (fun a g => leeL X a (g:ℤ))

theorem extL {X Y : DosL} (h : ∀ a g, leeL X a g = leeL Y a g) : X = Y := by
  apply PowerSeries.ext
  intro a
  apply HahnSeries.ext
  funext g
  exact h a g

theorem subeBaja (X : DosL) (h : ∀ a g, leeL X a g ≠ 0 → 0 ≤ g) : sube (bajar X) = X := by
  apply extL
  intro a g
  by_cases hg : g < 0
  · rw [subeNegativo _ _ _ hg]
    by_contra hn
    exact absurd (h a g (Ne.symm hn)) (not_le.mpr hg)
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hg)
    rw [leeSube,bajar,leeDos]

theorem subeInyecta : Function.Injective sube := by
  intro X Y h
  apply extDos
  intro a g
  rw [← leeSube,← leeSube,h]

theorem leeLSuma {ι : Type} (S : Finset ι) (F : ι → DosL) (a : ℕ) (g : ℤ) :
    leeL (∑ i ∈ S, F i) a g = ∑ i ∈ S, leeL (F i) a g := by
  unfold leeL
  rw [map_sum]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,HahnSeries.coeff_add,ih]

theorem leeBajar (X : DosL) (a g : ℕ) : lee (bajar X) a g = leeL X a (g:ℤ) := leeDos _ a g

/-! ## Coste 5a+2g y ventanas -/

def Cuesta (c : ℕ) (X : Dos) : Prop := ∀ a g, lee X a g ≠ 0 → c ≤ 5*a+2*g

theorem Cuesta.por {c d : ℕ} {X Y : Dos} (h : Cuesta c X) (k : Cuesta d Y) : Cuesta (c+d) (X*Y) := by
  intro a g hn
  rw [leePor] at hn
  obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨j,hj,hn⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h1 := h _ _ (left_ne_zero_of_mul hn)
  have h2 := k _ _ (right_ne_zero_of_mul hn)
  have := mem_range.mp hi
  have := mem_range.mp hj
  omega

theorem numeroNoNulo (n : ℕ) : ((n+1:ℕ):Dos) ≠ 0 := by
  intro h
  have := congrArg (fun X => lee X 0 0) h
  rw [show ((n+1:ℕ):Dos) = fija ((n+1:ℕ):ℂ) by rw [map_natCast]] at this
  have e := leeFija ((n+1:ℕ):ℂ) 1 0 0
  rw [mul_one] at e
  simp only [e,leeUno,and_self,if_true,mul_one,leeCero] at this
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) this

section Euler
/-- La derivada en z, término a término en la variable que cuenta vértices. -/
def termino (F : PowerSeries Dos) : PowerSeries Dos :=
  PowerSeries.mk fun n => dz (PowerSeries.coeff Dos n F)

abbrev dt := PowerSeries.derivative Dos

theorem terminoPor (F G : PowerSeries Dos) : termino (F*G) = termino F * G + F * termino G := by
  apply PowerSeries.ext
  intro n
  simp only [termino,PowerSeries.coeff_mk,map_add,PowerSeries.coeff_mul,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [dzProducto]
  ring

theorem terminoResta (F G : PowerSeries Dos) : termino (F-G) = termino F - termino G := by
  apply PowerSeries.ext
  intro n
  simp only [termino,PowerSeries.coeff_mk,map_sub]

theorem dzNat (n : ℕ) : dz ((n:Dos)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,map_add,ih,dzUno,add_zero]

theorem terminoDt (F : PowerSeries Dos) : termino (dt F) = dt (termino F) := by
  apply PowerSeries.ext
  intro n
  simp only [termino,PowerSeries.coeff_mk,PowerSeries.coeff_derivative]
  have e : dz ((n:Dos)+1) = 0 := by rw [map_add,dzNat,dzUno,add_zero]
  rw [dzProducto,e,mul_zero,zero_add,mul_comm]

theorem unica (V F : PowerSeries Dos) (h : dt F = V * F)
    (h0 : PowerSeries.coeff Dos 0 F = 0) : F = 0 := by
  have aux : ∀ n, PowerSeries.coeff Dos n F = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
        have e := congrArg (PowerSeries.coeff Dos n) h
        rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul,
          sum_eq_zero (fun p hp => by
            rw [ih p.2 (by have := mem_antidiagonal.mp hp; omega),mul_zero])] at e
        have hn := numeroNoNulo n
        push_cast at hn
        exact (mul_eq_zero.mp e).resolve_right hn
  exact PowerSeries.ext fun n => by rw [aux,map_zero]

/-- De la recurrencia con raíz se pasa a la derivada logarítmica, por unicidad y no por biyección. -/
theorem euler {z w : ℕ → Dos} (h0 : z 0 = 1)
    (h : ∀ n, ((n+1:ℕ):Dos) * z (n+1) = ∑ k ∈ range (n+1), ((k+1:ℕ):Dos) * w k * z (n-k)) (n : ℕ) :
    dz (z n) = ∑ k ∈ range n, dz (w k) * z (n-(k+1)) := by
  let Z := PowerSeries.mk z
  let W : PowerSeries Dos := PowerSeries.X * PowerSeries.mk w
  have e : dt Z = dt W * Z := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Z,W,PowerSeries.coeff_derivative,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
    rw [mul_comm]
    have := h n
    push_cast at this
    rw [this]
    exact sum_congr rfl fun k _ => by ring
  have hh : termino Z - termino W * Z = 0 := by
    refine unica (dt W) _ ?_ ?_
    · have hd : dt (termino Z - termino W * Z) =
          termino (dt Z) - (termino (dt W) * Z + termino W * dt Z) := by
        rw [map_sub,terminoDt,terminoDt]
        congr 1
        rw [show dt (termino W * Z) = termino W * dt Z + Z * dt (termino W) from
          PowerSeries.derivativeFun_mul _ _]
        ring
      rw [hd,e,terminoPor]
      ring
    · simp [termino,Z,W,h0,dzUno]
  have hc := congrArg (PowerSeries.coeff Dos n) (sub_eq_zero.mp hh)
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ'] at hc
  simp only [termino,Z,W,PowerSeries.coeff_mk,PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_X_mul,map_zero,zero_mul,add_zero] at hc
  exact hc
end Euler

theorem ventanaU {z w : ℕ → Dos} (h0 : z 0 = 1)
    (h : ∀ n, ((n+1:ℕ):Dos) * z (n+1) = ∑ k ∈ range (n+1), ((k+1:ℕ):Dos) * w k * z (n-k))
    (hz : ∀ n, Cuesta n (z n)) (hw : ∀ n, Cuesta (n+1) (w n)) (B a g : ℕ) (hb : 5*(a+1)+2*g ≤ B) :
    lee (dz (∑ n ∈ range (B+1), z n)) a g =
      lee (dz (∑ n ∈ range B, w n) * ∑ n ∈ range (B+1), z n) a g := by
  have hc (k j : ℕ) (hk : B ≤ k+j) : lee (dz (w k) * z j) a g = 0 := by
    by_contra hn
    rw [leePor] at hn
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨l,hl,hn⟩ := exists_ne_zero_of_sum_ne_zero hn
    have h1 := left_ne_zero_of_mul hn
    rw [leeD] at h1
    have h1 := hw k _ _ (right_ne_zero_of_mul h1)
    have h2 := hz j _ _ (right_ne_zero_of_mul hn)
    have := mem_range.mp hi
    have := mem_range.mp hl
    omega
  rw [map_sum,map_sum,leeFin,sum_mul,leeFin]
  simp_rw [euler h0 h,leeFin,mul_sum,leeFin]
  exact triangulo (fun k j => lee (dz (w k) * z j) a g) hc

theorem ventanaV {z v y : ℕ → Dos} (h : ∀ n, y n = ∑ k ∈ range (n+1), v k * z (n-k))
    (hz : ∀ n, Cuesta n (z n)) (hv : ∀ n, Cuesta (n+1) (v n)) (B a g : ℕ) (hb : 5*a+2*g ≤ B) :
    lee (∑ n ∈ range (B+1), y n) a g =
      lee ((∑ n ∈ range B, v n) * ∑ n ∈ range (B+1), z n) a g := by
  have hc (k j : ℕ) (hk : B ≤ k+j) : lee (v k * z j) a g = 0 := by
    by_contra hn
    have := ((hv k).por (hz j)) a g hn
    omega
  have t := triangulo (L:=B+1) (fun k j => lee (v k * z j) a g) (fun i j hh => hc i j (by omega))
  rw [sum_range_succ'] at t
  simp only [sum_range_zero,add_zero,range_zero,sum_empty,Nat.add_sub_add_right] at t
  rw [leeFin,sum_mul,leeFin]
  simp_rw [h,leeFin,mul_sum,leeFin]
  rw [t,sum_range_succ,sum_eq_zero (s:=range (B+1+1)) (fun j _ => hc B j (by omega)),add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_range_succ,hc k (B+1) (by omega),add_zero]

/-! ## El funcional es lineal y la entrada es simétrica -/

section Lineal
variable {α R : Type} [CommRing R] (Q : α → α → R)

theorem gaussMas (F G : MvPolynomial α R) : gauss Q (F+G) = gauss Q F + gauss Q G := by
  unfold gauss
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem gaussCero : gauss Q (0 : MvPolynomial α R) = 0 := Finsupp.sum_zero_index

theorem gaussSuma {ι : Type} (S : Finset ι) (F : ι → MvPolynomial α R) :
    gauss Q (∑ i ∈ S, F i) = ∑ i ∈ S, gauss Q (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [gaussCero]
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi,gaussMas,ih]

theorem gaussEscala (c : R) (F : MvPolynomial α R) :
    gauss Q (MvPolynomial.C c * F) = c * gauss Q F := by
  rw [← MvPolynomial.smul_eq_C_mul]
  unfold gauss
  refine (Finsupp.sum_smul_index (g:=F) (b:=c)
    (h:=fun m c => c * haf Q (Finsupp.toMultiset m).toList) (fun _ => zero_mul _)).trans ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun m _ => mul_assoc _ _ _

theorem gaussUno : gauss Q (1 : MvPolynomial α R) = 1 := by
  unfold gauss
  rw [show (1 : MvPolynomial α R) = MvPolynomial.monomial 0 1 from rfl]
  refine (Finsupp.sum_single_index (zero_mul _)).trans ?_
  simp [haf]
end Lineal

section Motor
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

theorem caminosSim (t : Perfil) (i j : ReinasExtraccion.Linea) :
    caminos A t.swap j i = caminos A t i j := by
  unfold caminos
  by_cases h : i ∈ A.S ∧ j ∈ A.S
  · rw [dif_pos h,dif_pos h.symm,← finita,← finita]
    exact simetrica A.S A.β A.δ A.E A.N A.sim t ⟨i,h.1⟩ ⟨j,h.2⟩
  · rw [dif_neg h,dif_neg (fun k => h k.symm)]

theorem identidadSim (a b : Modo) : identidad a b = identidad b a := by
  cases a <;> cases b <;> rfl

theorem camposSim (a b : Modo) (i j : ReinasExtraccion.Linea) :
    (∑ t : Perfil, extremo a t.1 * extremo b t.2 * sube (caminos A t i j)) =
      ∑ t : Perfil, extremo b t.1 * extremo a t.2 * sube (caminos A t j i) := by
  refine sum_equiv (Equiv.prodComm Bool Bool) (fun _ => by simp only [mem_univ]) fun t _ => ?_
  have e : caminos A ((Equiv.prodComm Bool Bool) t) j i = caminos A t i j := caminosSim A t i j
  rw [e,mul_comm (extremo a t.1)]
  rfl

theorem aristaSim (p q : Pto) : QC A p q = QC A q p := by
  unfold QC arista
  refine congrArg₂ (·+·) ?_ ?_
  · rw [identidadSim p.1 q.1]
    by_cases h : p.2 = q.2
    · rw [if_pos h,if_pos h.symm]
    · rw [if_neg h,if_neg (Ne.symm h)]
  · exact congrArg₂ (·*·) (mul_comm _ _) (camposSim A p.1 q.1 p.2 q.2)

theorem numMul (a b : ℂ) : num (a*b) = num a * num b := by simp only [num,map_mul]

theorem facPaso (n k : ℕ) (hk : k ≤ n) :
    fac n * ((n.choose k : ℕ) : DosL) = fac k * fac (n-k) := by
  have e : ((n.choose k : ℕ) : DosL) = num (n.choose k) := by
    rw [num,map_natCast,map_natCast]
  rw [e,fac,fac,fac,← numMul,← numMul]
  apply congrArg num
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h3 : ((n-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  field_simp
  rw [← h]
  push_cast
  ring

theorem facSucesor (k : ℕ) : ((k+1:ℕ):DosL) * fac (k+1) = fac k := by
  have e : ((k+1:ℕ) : DosL) = num ((k+1:ℕ):ℂ) := by rw [num,map_natCast,map_natCast]
  rw [e,fac,fac,← numMul]
  apply congrArg num
  have h2 : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h3 : ((k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ]
  push_cast at h3 ⊢
  field_simp

theorem totalCero (B : ℕ) : total A B 0 = 1 := by
  rw [total,pow_zero,gaussUno,mul_one,fac]
  simp [num]

theorem abreFamilia {α R ι : Type} [CommRing R] (I : Finset ι) (v : ι → Vertice α R) (n : ℕ) :
    familia I v ^ (n+1) = ∑ i ∈ I, (v i).mono * familia I v ^ n := by
  rw [pow_succ',← sum_mul]
  rfl

/-- La recurrencia con raíz en un vértice cualquiera, con los divisores ya repartidos. -/
theorem raizU (h : LeyRaiz) (B n : ℕ) :
    ((n+1:ℕ):DosL) * total A B (n+1) =
      ∑ k ∈ range (n+1), ((k+1:ℕ):DosL) * conexaU A B k * total A B (n-k) := by
  rw [total,← mul_assoc,facSucesor,abreFamilia,gaussSuma,mul_sum]
  simp_rw [h Pto DosL (Indice M) (QC A) (aristaSim A)]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [conexaU,← mul_assoc,facSucesor,total,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e := facPaso n k hk'
  calc
    _ = (fac n * ((n.choose k : ℕ) : DosL)) * conexa (QC A) (indices M B) (vertice M) (vertice M i) k *
        gauss (QC A) (vertices M B ^ (n-k)) := by ring
    _ = _ := by rw [e]; ring

def totalV (B n : ℕ) : DosL :=
  fac n * gauss (QC A) ((∑ x ∈ lineasMarca M, (marcaEn M x).mono) * vertices M B ^ n)

theorem raizV (h : LeyRaiz) (B n : ℕ) :
    totalV A B n = ∑ k ∈ range (n+1), conexaV A B k * total A B (n-k) := by
  rw [totalV,sum_mul,gaussSuma,mul_sum]
  simp_rw [h Pto DosL (Indice M) (QC A) (aristaSim A),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  rw [conexaV,total,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e := facPaso n k hk'
  calc
    _ = (fac n * ((n.choose k : ℕ) : DosL)) * conexa (QC A) (indices M B) (vertice M) (marcaEn M i) k *
        gauss (QC A) (vertices M B ^ (n-k)) := by ring
    _ = _ := by rw [e]; ring

end Motor

/-! ## Las series del motor y la tabla física en una ventana -/

section Ventana
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

def zD (B n : ℕ) : Dos := bajar (total A B n)
def wD (B n : ℕ) : Dos := bajar (conexaU A B n)
def vD (B n : ℕ) : Dos := bajar (conexaV A B n)
def yD (B n : ℕ) : Dos := ∑ k ∈ range (n+1), vD A B k * zD A B (n-k)

variable (hO : LeyOrden)
include hO
theorem subeZ (B n : ℕ) : sube (zD A B n) = total A B n :=
  subeBaja _ fun a g h => ((hO A B n a g).1 h).1
theorem subeW (B n : ℕ) : sube (wD A B n) = conexaU A B n :=
  subeBaja _ fun a g h => ((hO A B n a g).2.1 h).1
theorem subeV (B n : ℕ) : sube (vD A B n) = conexaV A B n :=
  subeBaja _ fun a g h => ((hO A B n a g).2.2 h).1
theorem costeZ (B n : ℕ) : Cuesta n (zD A B n) := by
  intro a g h
  have := ((hO A B n a g).1 (by rwa [← leeBajar])).2
  omega
theorem costeW (B n : ℕ) : Cuesta (n+1) (wD A B n) := by
  intro a g h
  have := ((hO A B n a g).2.1 (by rwa [← leeBajar])).2
  omega
theorem costeV (B n : ℕ) : Cuesta (n+1) (vD A B n) := by
  intro a g h
  have := ((hO A B n a g).2.2 (by rwa [← leeBajar])).2
  omega

theorem subeY (hR : LeyRaiz) (B n : ℕ) : sube (yD A B n) = totalV A B n := by
  rw [yD,raizV A hR,map_sum]
  exact sum_congr rfl fun k _ => by rw [map_mul,subeV A hO,subeZ A hO]

theorem bajaU (hR : LeyRaiz) (B n : ℕ) : ((n+1:ℕ):Dos) * zD A B (n+1) =
    ∑ k ∈ range (n+1), ((k+1:ℕ):Dos) * wD A B k * zD A B (n-k) := by
  apply subeInyecta
  rw [map_mul,map_natCast,subeZ A hO,raizU A hR,map_sum]
  exact sum_congr rfl fun k _ => by
    rw [map_mul,map_mul,map_natCast,subeW A hO,subeZ A hO]

theorem ceroZ (B : ℕ) : zD A B 0 = 1 := by
  apply subeInyecta
  rw [subeZ A hO,totalCero,map_one]

def Zt (B : ℕ) : Dos := ∑ n ∈ range (B+1), zD A B n
def Yt (B : ℕ) : Dos := ∑ n ∈ range (B+1), yD A B n
def Wt (B : ℕ) : Dos := ∑ n ∈ range B, wD A B n
def Vt (B : ℕ) : Dos := ∑ n ∈ range B, vD A B n

omit hO in
theorem corte (m : Bool) {L a g : ℕ} (hl : a+3*g ≤ L) :
    lee (if m then serieV M L else serieU M L) a g = (s:ℂ)^g *
      ((∑ D ∈ todos M m (a+3*g), Red.abierta A D a g) + if m then 0 else M.ciclos a g) := by
  rw [ReinasC2Pesos.Fibras.exacta M m L a g hl,
    ← ReinasC2Pesos.Fibras.exacta M m (a+3*g) a g le_rfl,ReinasC2Pesos.Ventanas.lectura]
  apply congrArg (fun q => (s:ℂ)^g * (q + _))
  exact sum_congr rfl fun D hD =>
    (Red.conserva A D ((ReinasC2Pesos.Ventanas.mem_todos M m _ D).mp hD).1 a g).symm

omit hO in
theorem serieCiclos (hC : LeyCatalogo) (N G B : ℕ) (hb : 5*N+2*G+2 ≤ B) :
    Cerca (N+1) G (serieU M (N+3*G)) (dilata s (Wt A B + dos M.ciclos)) := by
  intro a ha g hg
  have h := corte A false (L:=N+3*G) (a:=a) (g:=g) (by omega)
  simp only [Bool.false_eq_true,if_false] at h
  rw [h,leeDilata,ReinasUnica.leeSuma,leeDos,(hC A a g B (by omega)).1,leeLSuma,Wt,leeFin]
  simp only [wD,leeBajar]

omit hO in
theorem serieMarca (hC : LeyCatalogo) (N G B : ℕ) (hb : 5*N+2*G+2 ≤ B) :
    Cerca (N+1) G (serieV M (N+3*G)) (dilata s (Vt A B)) := by
  intro a ha g hg
  have h := corte A true (L:=N+3*G) (a:=a) (g:=g) (by omega)
  simp only [if_true,add_zero] at h
  rw [h,leeDilata,(hC A a g B (by omega)).2,leeLSuma,Vt,leeFin]
  simp only [vD,leeBajar]

omit hO in
theorem reparteF (B : ℕ) : gauss (QC A) (∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n) =
    ∑ n ∈ range (B+1), total A B n := by
  rw [gaussSuma]
  exact sum_congr rfl fun n _ => gaussEscala _ _ _

omit hO in
theorem reparteV (B : ℕ) : gauss (QC A) ((∑ y ∈ lineasMarca M, (marcaEn M y).mono) *
      ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n) =
    ∑ n ∈ range (B+1), totalV A B n := by
  rw [mul_sum,gaussSuma]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm,gaussEscala]
  rfl

variable {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {r : ℝ}
    {ν : ℕ → ReinasExtraccion.Linea}
open ReinasC2Pesos.Comun (fisica tabla)
open ReinasC2Pesos (Formula.masa)

theorem masas (hR : LeyRaiz) (hF : LeyFisica) (h : Realiza A U L R C x r ν) (G B : ℕ)
    (hb : 5*A.N+2*G+2 ≤ B) {W : Dos}
    (hW : ∀ F : MvPolynomial Pto DosL, ∀ a ≤ A.N, ∀ g : ℤ,
      leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k * F)) a g =
        leeL (sube W * gauss (QC A) F) a g) :
    Cerca (A.N+1) G (dos (ReinasC2Pesos.Formula.masa (tabla U L R x r) false))
      (dilata s (W * Zt A B)) ∧
    Cerca (A.N+1) G (dos (ReinasC2Pesos.Formula.masa (tabla U L R x r) true))
      (dilata s (W * Yt A B)) := by
  constructor
  · intro a ha g hg
    rw [leeDos,(hF A h a (Nat.le_of_lt_succ ha) g B (by omega)).1,hW _ a (Nat.le_of_lt_succ ha),
      reparteF,leeDilata,← leeSube,map_mul,Zt,map_sum]
    simp only [subeZ A hO]
  · intro a ha g hg
    rw [leeDos,(hF A h a (Nat.le_of_lt_succ ha) g B (by omega)).2,hW _ a (Nat.le_of_lt_succ ha),
      reparteV,leeDilata,← leeSube,map_mul,Yt,map_sum]
    simp only [subeY A hO hR]

omit hO in
theorem dilataCerca {N G : ℕ} {X Y : Dos} (h : Cerca N G X Y) :
    Cerca N G (dilata s X) (dilata s Y) := by
  intro a ha g hg
  rw [leeDilata,leeDilata,h a ha g hg]

end Ventana

/-- Ensamblaje principal. -/
theorem leyPesos (hR : LeyRaiz) (hC : LeyCatalogo) (hO : LeyOrden) (hA : LeyAbsorcion)
    (hF : LeyFisica) : LeyPesos := by
  intro s K M A U L R C x r ν h m a ha g
  let G := g
  let B := 5*(A.N+1)+2*G+2
  obtain ⟨W,hW,hD⟩ := hA A h.tramos
  obtain ⟨h0,h1⟩ := masas A hO hR hF h G B (by omega) hW
  have hu := serieCiclos A hC A.N G B (by omega)
  have hv := serieMarca A hC A.N G B (by omega)
  have eU : Cerca A.N G (dz (Zt A B)) (dz (Wt A B) * Zt A B) := fun i hi j hj =>
    ventanaU (ceroZ A hO B) (bajaU A hO hR B) (costeZ A hO B) (costeW A hO B) B i j (by omega)
  have eV : Cerca (A.N+1) G (Yt A B) (Vt A B * Zt A B) := fun i hi j hj =>
    ventanaV (fun _ => rfl) (costeZ A hO B) (costeV A hO B) B i j (by omega)
  have ins : ReinasComponentes.Inserta A.N G (serieU M (A.N+3*G))
      (ReinasC2Pesos.Formula.masa (ReinasC2Pesos.Comun.tabla U L R x r) false) := by
    apply ReinasComponentes.insertaSerie.mpr
    have k1 : Cerca A.N G (dz (W * Zt A B)) (dz (Wt A B + dos M.ciclos) * (W * Zt A B)) := by
      rw [dzProducto,map_add]
      have p := (eU.por W).mas ((hD G).por (Zt A B))
      rw [show W * dz (Zt A B) + Zt A B * dz W = dz (Zt A B) * W + dz W * Zt A B by ring]
      refine p.trans ?_
      rw [show dz (Wt A B) * Zt A B * W + dz (dos M.ciclos) * W * Zt A B =
        (dz (Wt A B) + dz (dos M.ciclos)) * (W * Zt A B) by ring]
      exact Cerca.refl _
    have k2 := dilataCerca (s:=s) k1
    rw [map_mul (dilata s) (dz (Wt A B + dos M.ciclos)),escalaDz s (W * Zt A B),
      escalaDz s (Wt A B + dos M.ciclos)] at k2
    refine h0.deriva.trans (k2.trans ?_)
    refine (Cerca.por hu.deriva.sim _).trans ?_
    rw [mul_comm,mul_comm (dz (serieU M (A.N+3*G)))]
    exact Cerca.por h0.baja.sim _
  have une : ReinasComponentes.Une A.N G (serieV M (A.N+3*G))
      (ReinasC2Pesos.Formula.masa (ReinasC2Pesos.Comun.tabla U L R x r) false)
      (ReinasC2Pesos.Formula.masa (ReinasC2Pesos.Comun.tabla U L R x r) true) := by
    apply ReinasComponentes.uneSerie.mpr
    have k1 : Cerca (A.N+1) G (W * Yt A B) (Vt A B * (W * Zt A B)) := by
      rw [show W * Yt A B = Yt A B * W by ring,
        show Vt A B * (W * Zt A B) = Vt A B * Zt A B * W by ring]
      exact eV.por W
    have k2 := dilataCerca (s:=s) k1
    rw [map_mul (dilata s) (Vt A B)] at k2
    refine h1.trans (k2.trans ?_)
    refine (Cerca.por hv.sim _).trans ?_
    rw [mul_comm,mul_comm (serieV M (A.N+3*G))]
    exact Cerca.por h0.sim _
  rw [ReinasC2Pesos.Formula.masaU] at ins une
  rw [ReinasC2Pesos.Formula.masaV] at une
  have hc := (ReinasComponentes.cotejoBruto M h.fondo h.regular r A.N G).mpr ⟨ins,une⟩
  rw [Red.interior]
  exact (ReinasC2Pesos.Comun.correspondencia M h.fondo h.regular r A.N G).mp hc m a ha g le_rfl

/-- Padre e hijas, el enunciado de la biblioteca. -/
theorem filas (hR : LeyRaiz) (hC : LeyCatalogo) (hO : LeyOrden) (hA : LeyAbsorcion)
    (hF : LeyFisica) (hY : LeyRama) : ReinasC2Absorcion.filas := by
  intro n t j J p b B K A r L _ _ _ _ _ _ _ _ _ Z _
  have paso : ∀ {s : ℕ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
      (Y : ReinasRefina.DatosRama n s J p b B K r D L R C w), rama Y := by
    intro s D L R C w Y m a ha g _ _
    refine leyPesos hR hC hO hA hF (datosFila Y) (hY Y) m a ?_ g
    cases m
    · simp only [Bool.false_eq_true,if_false] at ha ⊢
      exact ha.2
    · simp only [if_true] at ha ⊢
      exact ha.2
  exact ⟨paso _,fun _ _ => paso _⟩

/-- La hoja de torres con la misma ley, para un motor que realice la tabla equilibrada. -/
theorem hoja (hR : LeyRaiz) (hC : LeyCatalogo) (hO : LeyOrden) (hA : LeyAbsorcion)
    (hF : LeyFisica) {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)
    {T : Fin s → Fin s → ℝ} (hs : 0 < s) (hf : ∀ i, ∑ j, T i j = 1) {ρ : ℝ}
    (h : RealizaHoja A T ρ) {N : ℕ} (hN : N ≤ A.N) (G : ℕ) :
    ReinasC2Absorcion.hoja A T ρ N G := by
  obtain ⟨ν,h⟩ := h
  intro m a ha g _
  rw [← ReinasC2Pesos.Torres.brutaExacta hs hf]
  refine leyPesos hR hC hO hA hF A h m a ?_ g
  cases m
  · simp only [Bool.false_eq_true,if_false] at ha ⊢
    omega
  · simp only [if_true] at ha ⊢
    omega


/-! ## La ley de la rama se cumple para todo dato de rama -/

section Rama
open ReinasMetas.Exterior (viva nombre columna margenVivo inyectivo)
open ReinasRefina (DatosRama)
open ReinasMascara (cuatro cardCuatro)
open ReinasRamas (Balance.motor)

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
    (Y : DatosRama n s J p b B K r D L R C w)

theorem formaAtomo {e : Finset ℕ} (he : e ∈ ReinasCorrespondencia.catalogo n D) :
    (∃ q : Fin n × Fin n, e = cuatro q.1 q.2) ∨ (∃ k, 2*n ≤ k ∧ e = {k}) ∨
      ∃ i j, i < n ∧ n ≤ j ∧ j < 2*n ∧ e = {i,j} := by
  rcases mem_union.mp he with h|h
  · rcases mem_union.mp (mem_filter.mp h).1 with h|h
    · obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨q,rfl⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact Or.inr (Or.inl ⟨k,(mem_filter.mp hk).2,rfl⟩)
  · obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hh
    exact Or.inr (Or.inr ⟨i,j,(enFilas.mp h1).2,(enColumnas.mp h2).2.1,(enColumnas.mp h2).2.2,rfl⟩)

include Y in
theorem ejesPorNombre {k : ℕ} (hk : k ∈ L) : k ∈ R ∪ C ↔ k < 2*n := by
  have par : ∀ i ∈ R, ∀ j ∈ C, i < 2*n ∧ j < 2*n := by
    intro i hi j hj
    have hne : i ≠ j := fun h => Finset.disjoint_left.mp Y.H.separa hi (h ▸ hj)
    have hc : ({i,j} : Finset ℕ).card = 2 := card_pair hne
    rcases formaAtomo (Y.H.pares i hi j hj) with ⟨q,h⟩|⟨k,_,h⟩|⟨a,c,h1,h2,h3,h⟩
    · rw [h,cardCuatro] at hc; omega
    · rw [h,card_singleton] at hc; omega
    · have hi' : i ∈ ({a,c} : Finset ℕ) := h ▸ mem_insert_self i {j}
      have hj' : j ∈ ({a,c} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self j)
      simp only [mem_insert,mem_singleton] at hi' hj'
      omega
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < C.card by rw [Y.H.nc]; exact Y.hs)
      exact (par k h j hj).1
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by rw [Y.H.nr]; exact Y.hs)
      exact (par i hi k h).2
  · intro h
    by_contra hn
    have h1 : k ∉ R := fun x => hn (mem_union_left _ x)
    have h2 : k ∉ C := fun x => hn (mem_union_right _ x)
    have hc : ({k} : Finset ℕ).card = 1 := card_singleton k
    rcases formaAtomo (Y.H.vac k hk h1 h2) with ⟨q,h'⟩|⟨j,hj,h'⟩|⟨a,c,h3,h4,h5,h'⟩
    · rw [h',cardCuatro] at hc; omega
    · have := singleton_injective h'
      omega
    · rw [h',card_pair (by omega)] at hc; omega

theorem nombreEje (k : ℕ) : ((nombre n k).1 = .R ∨ (nombre n k).1 = .C) ↔ k < 2*n := by
  unfold nombre
  split_ifs <;> simp <;> omega

theorem lineaTablero (i : ReinasExtraccion.Linea) (f : Fam) :
    i ∈ ((ReinasMetas.Exterior.tablero n s L).lineas f).image (fun x => (f,x)) ↔
      i.1 = f ∧ i ∈ ReinasMetas.Exterior.soporte n L := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨rfl,(ReinasRamas.Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) (f,x)).mp hx⟩
  · rintro ⟨rfl,h⟩
    exact mem_image.mpr ⟨i.2,(ReinasRamas.Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) i).mpr h,rfl⟩

theorem lineasRama (i : ReinasExtraccion.Linea) :
    i ∈ lineasDe (Balance.motor Y).T ↔ i ∈ (datosFila Y).S := by
  change i ∈ (univ : Finset Fam).biUnion (fun f =>
    ((ReinasMetas.Exterior.tablero n s L).lineas f).image (fun x => (f,x))) ↔
      i ∈ ReinasMetas.Exterior.soporte n L
  simp only [mem_biUnion,mem_univ,true_and,lineaTablero,exists_eq_left']

theorem ejesRama : lineasMarca (Balance.motor Y) = (R ∪ C).image (nombre n) := by
  ext i
  change i ∈ ({Fam.R,Fam.C} : Finset Fam).biUnion (fun f =>
    ((ReinasMetas.Exterior.tablero n s L).lineas f).image (fun x => (f,x))) ↔ _
  simp only [mem_biUnion,lineaTablero,mem_insert,mem_singleton]
  constructor
  · rintro ⟨f,hf,rfl,h⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ ((ejesPorNombre Y hk).mpr ((nombreEje k).mp hf))
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have hl : k ∈ L := (union_subset Y.H.filas Y.H.cols) hk
    exact ⟨_,(nombreEje k).mpr ((ejesPorNombre Y hl).mp hk),rfl,mem_image_of_mem _ hl⟩

theorem tramosRama : Tramos (datosFila Y) := by
  intro i _ j _
  have e (q : Bool → Dos) : tramo (datosFila Y).β q i j =
      (if i = j then 1 else 0) * q false -
        fija (totalPaq ((datosFila Y).E i j)) * u * q true := by
    change tramo (tramosTorres (ReinasMetas.Exterior.soporte n R)
      (ReinasMetas.Exterior.soporte n C) s) q i j = (if i = j then 1 else 0) * q false -
        fija (totalPaq (eTorres (ReinasMetas.Exterior.soporte n R)
          (ReinasMetas.Exterior.soporte n C) s i j)) * u * q true
    unfold tramo tramosTorres pTorres
    simp only [unePaq,sum_sigma,sum_range_succ,range_zero,sum_empty,zero_add,eTorres,totalPaq]
    simp only [if_true,one_ne_zero,if_false,atomoPaq,escalaPaq,sum_singleton]
    by_cases h : i = j <;> simp [h]
    ring
  constructor
  · rw [e]; simp [punta]
  · rw [e]; simp [punta]

theorem regularFibra {e : Finset ℕ} (he : e ∈ fibrasFila (ReinasCorrespondencia.catalogo n D) L) :
    AnalyticAt ℂ (viva L Y.x e) 0 :=
  ReinasC2Pesos.Ramas.regular Y e (mem_filter.mp he).1

theorem paresRama {i j : ℕ} : sitio (datosFila Y).δ (nombre n i) (nombre n j) =
    if i = j then 0 else ∑ k ∈ range (datosFila Y).N,
      fija (∑ e ∈ (fibrasFila (ReinasCorrespondencia.catalogo n D) L).filter (fun e => i ∈ e ∧ j ∈ e),
        escalon (2*r) (viva L Y.x e) k) * PowerSeries.X^(k+1) := by
  let I := fibrasFila (ReinasCorrespondencia.catalogo n D) L
  let N := ordenInsercion J n
  have e0 : sitio (datosFila Y).δ (nombre n i) (nombre n j) =
      ∑ k ∈ range N, ∑ e ∈ I, fija (escalon (2*r) (ReinasDiscos.columnasGram (columna n)
        (viva L Y.x) (nombre n i) (nombre n j) e) k) * PowerSeries.X^(k+1) := by
    change (∑ q ∈ range N ×ˢ I, _) = _
    rw [sum_product]
    rfl
  rw [e0]
  split
  next h =>
    subst h
    refine sum_eq_zero fun k _ => sum_eq_zero fun e _ => ?_
    have hz : ReinasDiscos.columnasGram (columna n) (viva L Y.x) (nombre n i) (nombre n i) e =
        fun _ => 0 := by funext z; simp [ReinasDiscos.columnasGram]
    rw [hz,escalon,ReinasExtraccion.jetNulo,mul_zero,map_zero,zero_mul]
  next h =>
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul,← map_sum,sum_filter]
    apply congrArg (fun q => fija q * _)
    refine sum_congr rfl fun e he => ?_
    have hn : nombre n i ≠ nombre n j := fun q => h (inyectivo n q)
    have hz : ReinasDiscos.columnasGram (columna n) (viva L Y.x) (nombre n i) (nombre n j) e =
        fun z => (if i ∈ e ∧ j ∈ e then (1:ℂ) else 0) * viva L Y.x e z := by
      funext z
      simp only [ReinasDiscos.columnasGram,if_neg hn,ReinasMetas.Exterior.leeColumna]
      by_cases h1 : i ∈ e <;> by_cases h2 : j ∈ e <;> simp [h1,h2]
    rw [hz,escalon,jetEscala _ (regularFibra Y he)]
    split <;> simp [escalon]

theorem sitioRama (F : Finset Fam) (q : Fin n × Fin n) : polSitio (Balance.motor Y) F q =
    if cuatro q.1 q.2 ∈ fibrasFila (ReinasCorrespondencia.catalogo n D) L then
      ∑ k ∈ range (datosFila Y).N, fija (escalon (2*r) (viva L Y.x (cuatro q.1 q.2)) k) *
        PowerSeries.X^(k+1) else 0 := by
  have e0 : polSitio (Balance.motor Y) F q = ∑ k ∈ range (ordenInsercion J n), ∑ a : Unit,
      fija (escalon (2*r) (ReinasMetas.Exterior.sitio (ReinasCorrespondencia.catalogo n D) L
        (viva L Y.x) F q.1 q.2 a) k) * PowerSeries.X^(k+1) := by
    change (∑ q ∈ range (ordenInsercion J n) ×ˢ (univ : Finset Unit), _) = _
    rw [sum_product]
    rfl
  rw [e0]
  simp only [univ_unique,sum_singleton,ReinasMetas.Exterior.sitio]
  split
  · rfl
  · refine sum_eq_zero fun k _ => ?_
    rw [escalon,ReinasExtraccion.jetNulo,mul_zero,map_zero,zero_mul]

theorem nombresCuatro (q : Fin n × Fin n) : (cuatro q.1 q.2).image (nombre n) =
    (univ : Finset Fam).image (fun f => (Balance.motor Y).T.linea f q) := by
  change ReinasMetas.Exterior.soporte n (cuatro q.1 q.2) = _
  rw [ReinasMetas.Exterior.nombresCasilla]
  have hu : (univ : Finset Fam) = {.R,.C,.D,.A} := rfl
  rw [hu]
  simp only [image_insert,image_singleton]
  rfl

theorem cuatroInyecta (q t : Fin n × Fin n) (h : cuatro q.1 q.2 = cuatro t.1 t.2) : q = t := by
  have e := congrArg (ReinasMetas.Exterior.soporte n) h
  rw [ReinasMetas.Exterior.nombresCasilla,ReinasMetas.Exterior.nombresCasilla] at e
  have h1 : (Fam.R,(q.1.val:ℤ)) ∈ ({(.R, (t.1.val:ℤ)), (.C, (t.2.val:ℤ)), (.D, (t.1.val:ℤ) - t.2.val),
      (.A, (t.1.val:ℤ) + t.2.val)} : Finset ReinasExtraccion.Linea) := e ▸ mem_insert_self _ _
  have h2 : (Fam.C,(q.2.val:ℤ)) ∈ ({(.R, (t.1.val:ℤ)), (.C, (t.2.val:ℤ)), (.D, (t.1.val:ℤ) - t.2.val),
      (.A, (t.1.val:ℤ) + t.2.val)} : Finset ReinasExtraccion.Linea) :=
    e ▸ mem_insert_of_mem (mem_insert_self _ _)
  simp only [mem_insert,mem_singleton,Prod.mk.injEq,reduceCtorEq,false_and,true_and,or_false,
    false_or] at h1 h2
  exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))

/-- La ley de la rama, sin ninguna hipótesis: padre e hijas realizan sus propios datos. -/
theorem leyRama : LeyRama := by
  intro n s J p b B K r D L R C w Y
  refine ⟨Y.H,ReinasC2Pesos.Ramas.regular Y,?_,?_,?_,(inyectivo n).injOn,rfl,lineasRama Y,
    ejesRama Y,tramosRama Y,?_,?_,?_⟩
  · intro e he
    rcases formaAtomo he with ⟨q,rfl⟩|⟨k,_,rfl⟩|⟨i,j,_,_,_,rfl⟩
    · exact card_pos.mp (by rw [cardCuatro]; norm_num)
    · exact singleton_nonempty _
    · exact insert_nonempty _ _
  · intro e _ h
    funext z
    exact if_neg h
  · filter_upwards [Y.hm] with z hz
    exact margenVivo hz
  · intro i _ j _
    change (∑ _ ∈ ({()} : Finset Unit), _) = _
    rw [sum_singleton]
    rfl
  · exact fun i _ j _ => paresRama Y
  · refine ⟨fun q => cuatro q.1 q.2,fun q F _ => sitioRama Y F q,fun q _ => nombresCuatro Y q,
      fun q t _ h => cuatroInyecta q t h,?_⟩
    intro e he hc
    rcases formaAtomo (mem_filter.mp he).1 with ⟨q,h⟩|⟨k,_,h⟩|⟨i,j,h1,h2,_,h⟩
    · exact ⟨q,h.symm⟩
    · rw [h,card_singleton] at hc; omega
    · rw [h,card_pair (by omega)] at hc; omega


end Rama

/-- El enunciado, a partir de las cinco leyes que quedan. -/
theorem filasDeCinco (hR : LeyRaiz) (hC : LeyCatalogo) (hO : LeyOrden) (hA : LeyAbsorcion)
    (hF : LeyFisica) : ReinasC2Absorcion.filas := filas hR hC hO hA hF leyRama

/-- El reparto en cuatro partes independientes. -/
theorem filasDeTareas (t1 : LeyCatalogo) (t2 : LeyRaiz ∧ LeyPaso ∧ LeyOrden)
    (t3 : LeyPaso → LeyAbsorcion ∧ LeyNudos) (t4 : LeyNudos → LeyFisica) :
    ReinasC2Absorcion.filas :=
  filasDeCinco t2.1 t1 t2.2.2 (t3 t2.2.1).1 (t4 (t3 t2.2.1).2)

end
end FilasR6

#print axioms FilasR6.leyPesos
#print axioms FilasR6.filas
#print axioms FilasR6.hoja
#print axioms FilasR6.leyRama
#print axioms FilasR6.filasDeCinco
#print axioms FilasR6.filasDeTareas
