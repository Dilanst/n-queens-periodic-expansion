import EnsamblaFilas

/-! Física, primera parte: el orden del funcional elemental. Un solo lema (`gaussEn`), con una filtración
cualquiera, da a la vez la cota de orden en 5a+2g y que los nudos no contienen la variable z. -/
namespace FilasR6.Fis
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-! ## Filtraciones -/

section Filtro
variable {α R : Type} [CommRing R]

/-- Filtración multiplicativa y decreciente de los coeficientes. -/
structure Filtro (V : ℤ → AddSubgroup R) : Prop where
  uno : (1:R) ∈ V 0
  por : ∀ {c d : ℤ} {x y : R}, x ∈ V c → y ∈ V d → x*y ∈ V (c+d)
  baja : ∀ {c d : ℤ}, c ≤ d → V d ≤ V c

variable {V : ℤ → AddSubgroup R}

theorem Filtro.pot (hV : Filtro V) {c : ℤ} {x : R} (h : x ∈ V c) (n : ℕ) : x^n ∈ V (n*c) := by
  induction n with
  | zero => simpa using hV.uno
  | succ n ih =>
    rw [pow_succ,show ((n+1:ℕ):ℤ)*c = n*c+c by push_cast; ring]
    exact hV.por ih h

theorem hafEn (hV : Filtro V) {w : α → ℤ} {Q : α → α → R} (hQ : ∀ p q, Q p q ∈ V (w p + w q)) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → haf Q l ∈ V (l.map w).sum := by
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    simpa [haf] using hV.uno
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simpa [haf] using hV.uno
    | cons p l =>
      rw [haf]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      have e : (l.map w).sum = w (l.get i) + ((l.eraseIdx i).map w).sum := by
        have h := ((List.getElem_cons_eraseIdx_perm i.2).map w).sum_eq
        rw [← h,List.map_cons,List.sum_cons]
        rfl
      rw [List.map_cons,List.sum_cons,e,← add_assoc]
      refine hV.por (hQ _ _) (ih _ ?_)
      have := List.length_eraseIdx_le l i
      simp only [List.length_cons] at hl
      omega

/-- Peso de un monomio. -/
def pesoM (w : α → ℤ) (m : α →₀ ℕ) : ℤ := ((Finsupp.toMultiset m).map w).sum

theorem pesoMas (w : α → ℤ) (m k : α →₀ ℕ) : pesoM w (m+k) = pesoM w m + pesoM w k := by
  simp only [pesoM,map_add,Multiset.map_add,Multiset.sum_add]

theorem pesoLista (w : α → ℤ) (m : α →₀ ℕ) :
    ((Finsupp.toMultiset m).toList.map w).sum = pesoM w m := by
  unfold pesoM
  conv_rhs => rw [← Multiset.coe_toList (Finsupp.toMultiset m)]
  rw [Multiset.map_coe,Multiset.sum_coe]

/-- Todos los términos del polinomio, con sus puertos, tienen grado al menos c. -/
def Grado (V : ℤ → AddSubgroup R) (w : α → ℤ) (c : ℤ) (F : MvPolynomial α R) : Prop :=
  ∀ m, MvPolynomial.coeff m F ∈ V (c - pesoM w m)

variable {w : α → ℤ} {c d : ℤ} {F G : MvPolynomial α R}

theorem Grado.mas (h : Grado V w c F) (k : Grado V w c G) : Grado V w c (F+G) := fun m => by
  rw [MvPolynomial.coeff_add]; exact (V _).add_mem (h m) (k m)

theorem Grado.resta (h : Grado V w c F) (k : Grado V w c G) : Grado V w c (F-G) := fun m => by
  rw [MvPolynomial.coeff_sub]; exact (V _).sub_mem (h m) (k m)

theorem Grado.suma {ι : Type} (S : Finset ι) (F : ι → MvPolynomial α R)
    (h : ∀ i ∈ S, Grado V w c (F i)) : Grado V w c (∑ i ∈ S, F i) := fun m => by
  rw [MvPolynomial.coeff_sum]; exact AddSubgroup.sum_mem _ fun i hi => h i hi m

theorem Grado.menor (hV : Filtro V) (hc : c ≤ d) (h : Grado V w d F) : Grado V w c F :=
  fun m => hV.baja (by omega) (h m)

theorem Grado.por (hV : Filtro V) (h : Grado V w c F) (k : Grado V w d G) :
    Grado V w (c+d) (F*G) := fun m => by
  rw [MvPolynomial.coeff_mul]
  refine AddSubgroup.sum_mem _ fun q hq => ?_
  have e := hV.por (h q.1) (k q.2)
  rwa [show c - pesoM w q.1 + (d - pesoM w q.2) = c + d - pesoM w m by
    rw [← mem_antidiagonal.mp hq,pesoMas]; ring] at e

theorem Grado.cte {x : R} (h : x ∈ V c) : Grado V w c (MvPolynomial.C x) := fun m => by
  rw [MvPolynomial.coeff_C]
  split
  next e => subst e; simpa [pesoM] using h
  next => exact (V _).zero_mem

theorem Grado.pto (hV : Filtro V) (p : α) : Grado V w (w p) (MvPolynomial.X p) := fun m => by
  rw [MvPolynomial.coeff_X']
  split
  next e => subst e; simpa [pesoM] using hV.uno
  next => exact (V _).zero_mem

theorem Grado.uno (hV : Filtro V) : Grado V w 0 (1 : MvPolynomial α R) := by
  rw [← MvPolynomial.C_1]; exact Grado.cte hV.uno

theorem Grado.lista (hV : Filtro V) (l : List α) :
    Grado V w (l.map w).sum (l.map MvPolynomial.X : List (MvPolynomial α R)).prod := by
  induction l with
  | nil => simpa using Grado.uno hV
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    exact (Grado.pto hV p).por hV ih

theorem Grado.pot (hV : Filtro V) (h : Grado V w c F) (n : ℕ) : Grado V w (n*c) (F^n) := by
  induction n with
  | zero => simpa using Grado.uno hV
  | succ n ih =>
    rw [pow_succ,show ((n+1:ℕ):ℤ)*c = n*c+c by push_cast; ring]
    exact ih.por hV h

/-- El único lema de orden: el funcional conserva la filtración. -/
theorem gaussEn (hV : Filtro V) {Q : α → α → R} (hQ : ∀ p q, Q p q ∈ V (w p + w q))
    (h : Grado V w c F) : gauss Q F ∈ V c := by
  unfold gauss
  refine AddSubgroup.sum_mem _ fun m _ => ?_
  have e := hV.por (h m) (hafEn hV hQ _ _ le_rfl : haf Q (Finsupp.toMultiset m).toList ∈ _)
  rwa [pesoLista,sub_add_cancel] at e
/-- Exponencial truncada, con el inverso del factorial e. -/
def ex (e : ℕ → R) (B : ℕ) (F : MvPolynomial α R) : MvPolynomial α R :=
  ∑ n ∈ range (B+1), MvPolynomial.C (e n) * F^n

/-- La ley exponencial, con el exceso de los truncamientos en grado mayor que B. -/
theorem exSuma (hV : Filtro V) {e : ℕ → R} (he : ∀ n, e n ∈ V 0)
    (hp : ∀ n k, k ≤ n → e n * (n.choose k : R) = e k * e (n-k)) (B : ℕ)
    (hF : Grado V w 1 F) (hG : Grado V w 1 G) :
    Grado V w (B+1) (ex e B F * ex e B G - ex e B (F+G)) := by
  let f : ℕ → ℕ → MvPolynomial α R := fun k j =>
    MvPolynomial.C (e k) * F^k * (MvPolynomial.C (e j) * G^j)
  have e1 : ex e B F * ex e B G = ∑ k ∈ range (B+1), ∑ j ∈ range (B+1), f k j := by
    unfold ex; rw [sum_mul_sum]
  have e2 : ex e B (F+G) = ∑ k ∈ range (B+1), ∑ j ∈ range (B+1-k), f k j := by
    unfold ex
    rw [← sum_range_diag_flip]
    refine sum_congr rfl fun n _ => ?_
    rw [add_pow,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have h' := congrArg (MvPolynomial.C (σ:=α)) (hp n k (Nat.le_of_lt_succ (mem_range.mp hk)))
    rw [map_mul,map_mul,map_natCast] at h'
    simp only [f]
    linear_combination (F^k*G^(n-k)) * h'
  have hf (k j : ℕ) : Grado V w (k+j) (f k j) := by
    have h := ((Grado.cte (w:=w) (he k)).por hV (hF.pot hV k)).por hV
      ((Grado.cte (w:=w) (he j)).por hV (hG.pot hV j))
    exact h.menor hV (by omega)
  rw [e1,e2,← sum_sub_distrib]
  refine Grado.suma _ _ fun k hk => ?_
  rw [← sum_range_add_sum_Ico (f k) (Nat.sub_le (B+1) k),add_sub_cancel_left]
  refine Grado.suma _ _ fun j hj => (hf k j).menor hV ?_
  have := (mem_Ico.mp hj).1
  have := mem_range.mp hk
  omega

theorem exGrado (hV : Filtro V) {e : ℕ → R} (he : ∀ n, e n ∈ V 0) (B : ℕ) (hF : Grado V w 1 F) :
    Grado V w 0 (ex e B F) := by
  refine Grado.suma _ _ fun n _ => ?_
  exact ((Grado.cte (w:=w) (he n)).por hV (hF.pot hV n)).menor hV (by omega)
end Filtro

/-! ## Las dos filtraciones del motor -/

theorem leeLResta (X Y : DosL) (a : ℕ) (g : ℤ) : leeL (X-Y) a g = leeL X a g - leeL Y a g := by
  unfold leeL; rw [map_sub,HahnSeries.coeff_sub]

theorem leeLPor {X Y : DosL} {a : ℕ} {g : ℤ} (h : leeL (X*Y) a g ≠ 0) :
    ∃ i j p q, i+j = a ∧ p+q = g ∧ leeL X i p ≠ 0 ∧ leeL Y j q ≠ 0 := by
  unfold leeL at h
  rw [PowerSeries.coeff_mul] at h
  have e : (∑ p ∈ antidiagonal a, PowerSeries.coeff Lau p.1 X * PowerSeries.coeff Lau p.2 Y).coeff g =
      ∑ p ∈ antidiagonal a, (PowerSeries.coeff Lau p.1 X * PowerSeries.coeff Lau p.2 Y).coeff g :=
    map_sum (HahnSeries.coeff.addMonoidHom g) _ _
  rw [e] at h
  obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [HahnSeries.coeff_mul] at h
  obtain ⟨q,hq,h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1,p.2,q.1,q.2,mem_antidiagonal.mp hp,(mem_addAntidiagonal.mp hq).2.2,
    left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

/-- Series cuyo orden pa+qg es al menos c. -/
def orden (p q c : ℤ) : AddSubgroup DosL where
  carrier := {X | ∀ (a : ℕ) (g : ℤ), leeL X a g ≠ 0 → c ≤ p*a+q*g}
  zero_mem' := fun a g h => absurd (by simp [leeL]) h
  add_mem' := fun {X Y} h k a g hn => by
    by_cases e : leeL X a g = 0
    · refine k a g fun e' => hn ?_
      unfold leeL at e e' ⊢
      rw [map_add,HahnSeries.coeff_add,e,e',add_zero]
    · exact h a g e
  neg_mem' := fun {X} h a g hn => h a g fun e => hn (by
    unfold leeL at e ⊢
    rw [map_neg,HahnSeries.coeff_neg,e,neg_zero])

/-- Coste 5a+2g y altura a. -/
abbrev coste := orden 5 2
abbrev altura := orden 1 0

theorem leeUnoL {a : ℕ} {g : ℤ} (h : leeL 1 a g ≠ 0) : a = 0 ∧ g = 0 := by
  unfold leeL at h
  rw [PowerSeries.coeff_one] at h
  split at h
  next ha =>
    rw [HahnSeries.coeff_one] at h
    split at h
    next hg => exact ⟨ha,hg⟩
    next => exact absurd rfl h
  next => simp at h

theorem filtroOrden (p q : ℤ) : Filtro (orden p q) where
  uno := fun a g h => by
    obtain ⟨rfl,rfl⟩ := leeUnoL h
    simp
  por := fun h k a g hn => by
    obtain ⟨i,j,p,q,rfl,rfl,h1,h2⟩ := leeLPor hn
    have := h _ _ h1
    have := k _ _ h2
    push_cast
    linarith
  baja := fun hc _ h a g hn => hc.trans (h a g hn)

theorem filtroCoste : Filtro coste := filtroOrden 5 2
theorem filtroAltura : Filtro altura := filtroOrden 1 0

/-- Series sin la variable z. -/
def fijas (_ : ℤ) : AddSubgroup DosL := (PowerSeries.C Lau).range.toAddSubgroup

theorem filtroFijas : Filtro fijas where
  uno := (PowerSeries.C Lau).range.one_mem
  por := fun h k => (PowerSeries.C Lau).range.mul_mem h k
  baja := fun _ => le_rfl

theorem mem_fijas {c : ℤ} (x : Lau) : PowerSeries.C Lau x ∈ fijas c := ⟨x,rfl⟩

theorem enCoste {c g : ℤ} (hc : c ≤ 2*g) (x : ℂ) :
    PowerSeries.C Lau (HahnSeries.single g x) ∈ coste c := by
  intro a k h
  unfold leeL at h
  rw [PowerSeries.coeff_C] at h
  split at h
  next ha =>
    by_cases e : k = g
    · omega
    · rw [HahnSeries.coeff_single_of_ne e] at h; exact absurd rfl h
  next => simp at h

/-! ## Entradas elementales y vértices -/

theorem subeU : sube u = PowerSeries.C Lau (HahnSeries.single 1 1) := by
  unfold sube u
  rw [PowerSeries.map_C]
  exact congrArg _ (HahnSeries.ofPowerSeries_X)

theorem numC (c : ℂ) : num c = PowerSeries.C Lau (HahnSeries.single 0 c) := by
  unfold num sube fija
  rw [RingHom.comp_apply,PowerSeries.map_C]
  exact congrArg _ (HahnSeries.ofPowerSeries_C _)

theorem porU (c : ℂ) (g k : ℤ) (x : ℂ) : PowerSeries.C Lau (HahnSeries.single g c) *
    PowerSeries.C Lau (HahnSeries.single k x) = PowerSeries.C Lau (HahnSeries.single (g+k) (c*x)) := by
  rw [← map_mul,HahnSeries.single_mul_single]

/-- Peso de un puerto en la cota de orden. -/
def pw : Pto → ℤ
  | (.sitio,_) => -1 | (.nudo,_) => 1 | (.libre,_) => 1 | (.marca,_) => 1

section Motor
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

theorem elementalU (t : Perfil) (i j : ReinasExtraccion.Linea) :
    ∃ c : ℂ, sube (elemental A t i j) = PowerSeries.C Lau (HahnSeries.single 1 c) := by
  unfold elemental
  split
  · have e : ReinasCierreDos.Productos.mon (punta t.1) (punta t.2) ReinasCorrespondencia.elemental =
        u * punta t.1 true * punta t.2 true := by
      simp [ReinasCierreDos.Productos.mon,cuenta,letra,gCamino,ReinasCorrespondencia.elemental,longitud]
    refine ⟨totalPaq (A.E i j) * (if true = t.1 then 1 else 0) * (if true = t.2 then 1 else 0),?_⟩
    unfold directa
    rw [e,map_mul,show sube (fija (totalPaq (A.E i j))) = num (totalPaq (A.E i j)) from rfl,numC,
      map_mul,map_mul,subeU]
    unfold punta
    split_ifs <;> simp only [map_one,map_zero,mul_one,mul_zero,porU,zero_add,HahnSeries.single_eq_zero]
  · exact ⟨0,by simp⟩

theorem signoEn (V : ℤ → AddSubgroup DosL) (hV : Filtro V) (m : Modo) : signoM m ∈ V 0 := by
  cases m <;> simp only [signoM] <;> first | exact hV.uno | exact (V 0).neg_mem hV.uno

theorem extremoEn (V : ℤ → AddSubgroup DosL) (hV : Filtro V) (hu : sube u ∈ V 2) (m : Modo) (b : Bool) :
    extremo m b ∈ V 0 := by
  cases m <;> cases b <;> simp only [extremo] <;>
    first | exact hV.uno | exact (V 0).zero_mem | exact hV.baja (by norm_num) hu

theorem identidadEn (V : ℤ → AddSubgroup DosL) (hV : Filtro V) (hu : sube u ∈ V 2) (p q : Pto) :
    identidad p.1 q.1 ∈ V (pw p + pw q) := by
  obtain ⟨m,i⟩ := p
  obtain ⟨k,j⟩ := q
  cases m <;> cases k <;> simp only [identidad,pw] <;>
    first
    | exact (V _).zero_mem
    | exact hV.baja (by norm_num) hV.uno
    | exact hV.baja (by norm_num) hu
    | exact hV.baja (by norm_num) ((V 0).neg_mem hV.uno)
    | exact hV.baja (by norm_num) ((V 2).neg_mem hu)

/-- Las entradas elementales valen en toda filtración en la que u cueste dos. -/
theorem entradaEn (V : ℤ → AddSubgroup DosL) (hV : Filtro V)
    (hu : ∀ c : ℂ, PowerSeries.C Lau (HahnSeries.single 1 c) ∈ V 2) (p q : Pto) :
    Q0 A p q ∈ V (pw p + pw q) := by
  have h1 : sube u ∈ V 2 := by rw [subeU]; exact hu 1
  unfold Q0 arista
  refine (V _).add_mem ?_ ?_
  · split
    · exact identidadEn V hV h1 p q
    · exact (V _).zero_mem
  · have hp : ∀ p : Pto, pw p ≤ 1 := fun ⟨m,i⟩ => by cases m <;> norm_num [pw]
    refine hV.baja (d:=0+0+(0+0+2)) (by have := hp p; have := hp q; omega) ?_
    refine hV.por (hV.por (signoEn V hV _) (signoEn V hV _)) (AddSubgroup.sum_mem _ fun t _ => ?_)
    obtain ⟨c,hc⟩ := elementalU A t p.2 q.2
    rw [hc]
    exact hV.por (hV.por (extremoEn V hV h1 _ _) (extremoEn V hV h1 _ _)) (hu c)

theorem entradaCoste (p q : Pto) : Q0 A p q ∈ coste (pw p + pw q) :=
  entradaEn A coste filtroCoste (fun c => enCoste (by norm_num) c) p q

theorem entradaFija (p q : Pto) : Q0 A p q ∈ fijas (pw p + pw q) :=
  entradaEn A fijas filtroFijas (fun _ => mem_fijas _) p q

theorem numCoste (c : ℂ) : num c ∈ coste 0 := by rw [numC]; exact enCoste (by norm_num) c

theorem zOrden (p q : ℤ) : (PowerSeries.X : DosL) ∈ orden p q p := by
  intro a g h
  unfold leeL at h
  rw [PowerSeries.coeff_X] at h
  split at h
  next ha =>
    rw [HahnSeries.coeff_one] at h
    split at h
    next hg => simp [ha,hg]
    next => exact absurd rfl h
  next => simp at h

theorem pesosNudo (V : ℤ → AddSubgroup DosL) (hV : Filtro V)
    (hn : ∀ (g : ℤ) (c : ℂ), PowerSeries.C Lau (HahnSeries.single g c) ∈ V (2*g))
    {i : Bool × ReinasExtraccion.Linea × ℕ} (hl : 3 ≤ i.2.2) :
    Grado V pw 1 (vertice M (.inr i)).mono := by
  obtain ⟨b,x,l⟩ := i
  have e1 : num (pesoNudo l : ℂ) ∈ V 0 := by rw [numC]; exact hn 0 _
  have hl' : (3:ℤ) ≤ l := by exact_mod_cast hl
  unfold Vertice.mono vertice
  dsimp only
  have h2 : num (pesoNudo l : ℂ) * (if b then ui - 1 else 1) ∈ V (0 + -2) := by
    refine hV.por e1 ?_
    split
    · have h := hn (-1) 1
      rw [show (2:ℤ)*(-1) = -2 by norm_num] at h
      exact (V _).sub_mem h (hV.baja (by norm_num) hV.uno)
    · exact hV.baja (by norm_num) hV.uno
  have e := (Grado.cte (w:=pw) h2).por hV (Grado.lista hV (List.replicate l
    (if b then Modo.libre else Modo.nudo,x)))
  refine e.menor hV ?_
  rw [List.map_replicate,List.sum_replicate]
  cases b <;> simp [pw] <;> omega

theorem gradoNudos (V : ℤ → AddSubgroup DosL) (hV : Filtro V)
    (hn : ∀ (g : ℤ) (c : ℂ), PowerSeries.C Lau (HahnSeries.single g c) ∈ V (2*g)) (B : ℕ) :
    Grado V pw 1 (nudosM M B) := by
  refine Grado.suma _ _ fun i hi => pesosNudo V hV hn ?_
  exact (mem_Icc.mp (mem_product.mp (mem_product.mp hi).2).2).1

theorem gradoMarca (V : ℤ → AddSubgroup DosL) (hV : Filtro V)
    (hn : ∀ (g : ℤ) (c : ℂ), PowerSeries.C Lau (HahnSeries.single g c) ∈ V (2*g)) :
    Grado V pw 0 (∑ y ∈ lineasMarca M, (marcaEn M y).mono) := by
  refine Grado.suma _ _ fun y _ => ?_
  unfold Vertice.mono marcaEn
  dsimp only
  have e1 : num (((1/(2*M.T.s) : ℝ)) : ℂ) ∈ V 0 := by rw [numC]; exact hn 0 _
  refine ((Grado.cte (w:=pw) e1).por hV (Grado.lista hV [(Modo.marca,y)])).menor hV ?_
  simp [pw]

theorem costeSingle (g : ℤ) (c : ℂ) : PowerSeries.C Lau (HahnSeries.single g c) ∈ coste (2*g) :=
  enCoste le_rfl c

theorem serieOrden {p : ℤ} (hp : 0 ≤ p) (q : ℤ) {ι : Type} (S : Finset ι) (c : ι → ℂ) (k : ι → ℕ) :
    sube (∑ b ∈ S, fija (c b) * (PowerSeries.X:Dos)^(k b+1)) ∈ orden p q p := by
  rw [map_sum]
  refine AddSubgroup.sum_mem _ fun b _ => ?_
  rw [map_mul,map_pow,show sube (PowerSeries.X:Dos) = PowerSeries.X from PowerSeries.map_X _]
  refine (filtroOrden p q).baja (d:=0+((k b+1:ℕ):ℤ)*p) (by push_cast; nlinarith [Int.natCast_nonneg (k b)]) ?_
  refine (filtroOrden p q).por ?_ ((filtroOrden p q).pot (zOrden p q) _)
  intro a g h
  change leeL (num (c b)) a g ≠ 0 at h
  rw [numC] at h
  unfold leeL at h
  rw [PowerSeries.coeff_C] at h
  split at h
  next ha =>
    by_cases e : g = 0
    · simp [ha,e]
    · rw [HahnSeries.coeff_single_of_ne e] at h; exact absurd rfl h
  next => simp at h

theorem gradoSitio (F : Finset Fam) (p : Fin M.T.n × Fin M.T.n) :
    Grado coste pw 1 (vertice M (.inl (F,p))).mono := by
  unfold Vertice.mono vertice
  dsimp only
  have h5 : sube (polSitio M F p) ∈ coste 5 := serieOrden (by norm_num) _ _ _ _
  refine ((Grado.cte (w:=pw) h5).por filtroCoste (Grado.lista filtroCoste _)).menor filtroCoste ?_
  have hl : ((familias.filter (· ∈ F)).map fun f => (Modo.sitio,M.T.linea f p)).length ≤ 4 := by
    rw [List.length_map]; exact List.length_filter_le _ _
  have hs : ∀ l : List Pto, (∀ q ∈ l, q.1 = .sitio) → (l.map pw).sum = -(l.length:ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro h
      rw [List.map_cons,List.sum_cons,ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
      have hq : pw q = -1 := by
        obtain ⟨m,i⟩ := q
        obtain rfl : m = .sitio := h _ List.mem_cons_self
        rfl
      rw [hq,List.length_cons]
      push_cast; ring
  rw [hs _ fun q hq => by obtain ⟨f,_,rfl⟩ := List.mem_map.mp hq; rfl]
  omega

theorem gradoCuadro : Grado coste pw 1 (cuadro A) := by
  refine Grado.suma _ _ fun i _ => Grado.suma _ _ fun j _ => ?_
  have h : sube (sitio A.δ i j) ∈ coste 5 := serieOrden (by norm_num) _ _ _ _
  have e := (Grado.cte (w:=pw) (filtroCoste.por (numCoste (1/2)) h)).por filtroCoste
    ((Grado.pto filtroCoste (Modo.sitio,i)).por filtroCoste (Grado.pto filtroCoste (Modo.sitio,j)))
  exact e.menor filtroCoste (by simp [pw])

/-! ### La altura en z, con todos los puertos de peso nulo -/

theorem fijaAltura {c : ℤ} {X : DosL} (h : X ∈ fijas c) : X ∈ altura 0 := by
  obtain ⟨y,rfl⟩ := h
  intro a g _
  simp

theorem alturaFija {w : Pto → ℤ} {c : ℤ} {F : MvPolynomial Pto DosL} (h : Grado fijas w c F) :
    Grado altura (fun _ => 0) 0 F := fun m => by
  have e : pesoM (fun _ : Pto => (0:ℤ)) m = 0 := by simp [pesoM]
  rw [e,sub_zero]
  exact fijaAltura (h m)

theorem alturaCuadro : Grado altura (fun _ => 0) 1 (cuadro A) := by
  refine Grado.suma _ _ fun i _ => Grado.suma _ _ fun j _ => ?_
  have h : sube (sitio A.δ i j) ∈ altura 1 := serieOrden (by norm_num) _ _ _ _
  have h' : num (1/2) ∈ altura 0 := by rw [numC]; exact fijaAltura (c:=0) (mem_fijas _)
  exact ((Grado.cte (w:=fun _ => 0) (filtroAltura.por h' h)).por filtroAltura
    ((Grado.pto filtroAltura (Modo.sitio,i)).por filtroAltura
      (Grado.pto filtroAltura (Modo.sitio,j)))).menor filtroAltura (by norm_num)

theorem alturaSitio (F : Finset Fam) (p : Fin M.T.n × Fin M.T.n) :
    Grado altura (fun _ => 0) 0 (vertice M (.inl (F,p))).mono := by
  unfold Vertice.mono vertice
  dsimp only
  have h : sube (polSitio M F p) ∈ altura 1 := serieOrden (by norm_num) _ _ _ _
  exact ((Grado.cte (w:=fun _ => 0) h).por filtroAltura (Grado.lista filtroAltura _)).menor filtroAltura
    (by simp [Function.comp_def])

theorem alturaEntrada (p q : Pto) : Q0 A p q ∈ altura (0+0) := fijaAltura (entradaFija A p q)
theorem facFija (n : ℕ) : fac n ∈ fijas 0 := by rw [fac,numC]; exact mem_fijas _
end Motor

theorem facCoste (n : ℕ) : fac n ∈ coste 0 := numCoste _

end
end FilasR6.Fis
