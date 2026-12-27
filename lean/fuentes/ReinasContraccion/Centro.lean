import Mathlib.Data.Multiset.OrderedMonoid
import ReinasContraccion.Inversa
import ReinasContraccion.Pares
import Mathlib.Data.Finset.Sym

/-! Al derivar la suma de grado n sólo se marca una ocurrencia. Se usa
la recurrencia del factor exponencial para aislar una pareja completa. -/
namespace ReinasContraccion.Centro
open Finset
noncomputable section
set_option maxHeartbeats 1700000

def nivel (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : Finset (Multiset ι) :=
  (univ : Finset (Sym ι n)).image (fun s => s.val)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mem {n : ℕ} {u : Multiset ι} : u ∈ nivel ι n ↔ u.card = n := by
  constructor
  · intro hu
    obtain ⟨s,_,rfl⟩ := mem_image.mp hu
    exact s.property
  · exact fun h => mem_image.mpr ⟨⟨u,h⟩,mem_univ _,rfl⟩

theorem cero : nivel ι 0 = {0} := by
  ext u
  simp [mem]

/-- Desplazamiento con una ocurrencia, sin multiplicidad adicional. -/
theorem extrae (n : ℕ) (i : ι) (f : Multiset ι → ℂ) :
    (∑ u ∈ nivel ι (n+1), if i ∈ u then f u else 0) =
    ∑ u ∈ nivel ι n, f (i ::ₘ u) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => i ::ₘ u) ?_ ?_ ?_ fun _ _ => rfl
  · intro u hu
    exact mem_filter.mpr ⟨mem.mpr (by rw [Multiset.card_cons,mem.mp hu]),Multiset.mem_cons_self ..⟩
  · exact fun _ _ _ _ h => (Multiset.cons_inj_right i).mp h
  · intro u hu
    obtain ⟨hc,hi⟩ := mem_filter.mp hu
    have h := Multiset.card_erase_add_one hi
    rw [mem.mp hc] at h
    exact ⟨u.erase i,mem.mpr (by omega),Multiset.cons_erase hi⟩

theorem conCero (n : ℕ) (i : ι) (f : Multiset ι → ℂ)
    (hf : ∀ u : Multiset ι, i ∉ u → f u = 0) :
    ∑ u ∈ nivel ι (n+1), f u = ∑ u ∈ nivel ι n, f (i ::ₘ u) := by
  rw [← extrae]
  exact sum_congr rfl fun u _ => by by_cases hi : i ∈ u <;> simp [hi,hf]

def a : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | n+2 => (a n - a (n+1)) / ((n:ℂ)+2)

theorem recur (n : ℕ) :
    ((n:ℂ)+2) * a (n+2) + a (n+1) = a n := by
  have hn : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  rw [a,mul_div_cancel₀ _ hn,sub_add_cancel]

def peso (u : Multiset ι) : ℂ := ∏ i, a (u.count i)

theorem sube (i : ι) (u : Multiset ι) :
    ((i ::ₘ u).count i : ℂ) * peso (i ::ₘ u) + peso u =
    if i ∈ u then peso (u.erase i) else 0 := by
  have hprod (v : Multiset ι) : peso (i ::ₘ v) =
      a (v.count i+1) * ∏ t ∈ univ.erase i, a (v.count t) := by
    unfold peso
    rw [← mul_prod_erase _ _ (mem_univ i),Multiset.count_cons_self]
    refine congrArg (_ * ·) (prod_congr rfl fun t ht => ?_)
    rw [Multiset.count_cons_of_ne (mem_erase.mp ht).1]
  by_cases hi : i ∈ u
  · rw [if_pos hi]
    set v := u.erase i
    have hv : u = i ::ₘ v := (Multiset.cons_erase hi).symm
    rw [hv,hprod,hprod,Multiset.count_cons_self,Multiset.count_cons_self]
    have eq : (∏ t ∈ univ.erase i, a ((i ::ₘ v).count t)) =
        ∏ t ∈ univ.erase i, a (v.count t) :=
      prod_congr rfl fun t ht => by rw [Multiset.count_cons_of_ne (mem_erase.mp ht).1]
    rw [eq,show ((v.count i + 1 + 1:ℕ):ℂ) = (v.count i:ℂ)+2 by push_cast;ring]
    rw [← mul_assoc,← add_mul,recur]
    unfold peso
    exact mul_prod_erase _ (fun t => a (v.count t)) (mem_univ i)
  · rw [if_neg hi,hprod,Multiset.count_cons_self,Multiset.count_eq_zero.mpr hi]
    unfold peso
    rw [← mul_prod_erase _ (fun t => a (u.count t)) (mem_univ i), Multiset.count_eq_zero.mpr hi]
    simp [a]

def media (n : ℕ) (F : Multiset ι → ℂ) : ℂ :=
  ∑ u ∈ nivel ι n, peso u * F u

theorem grado (n : ℕ) (F : Multiset ι → ℂ) :
    ((n+1:ℕ):ℂ) * media (n+1) F =
      ∑ i, ∑ u ∈ nivel ι n, ((i ::ₘ u).count i : ℂ) * peso (i ::ₘ u) * F (i ::ₘ u) := by
  have h (i : ι) : (∑ u ∈ nivel ι (n+1), (u.count i:ℂ) * peso u * F u) =
      ∑ u ∈ nivel ι n, ((i ::ₘ u).count i : ℂ) * peso (i ::ₘ u) * F (i ::ₘ u) := by
    apply conCero n i (fun u => (u.count i:ℂ) * peso u * F u)
    intro u hu
    rw [Multiset.count_eq_zero.mpr hu]; simp
  simp_rw [← h]
  rw [sum_comm,media,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hs : ∑ i, u.count i = n+1 := by
    rw [← mem.mp hu, ← Multiset.toFinset_sum_count_eq]
    symm
    exact sum_subset (subset_univ _) fun i _ hi =>
      Multiset.count_eq_zero.mpr (by simpa using hi)
  rw [← sum_mul,← sum_mul,← Nat.cast_sum]
  -- La capa que se está sumando es n+1.
  rw [hs,mul_assoc]

theorem borraLineal (n : ℕ) (F : Multiset ι → ℂ)
    (hF : ∀ u, ∑ i, F (i ::ₘ u) = 0) :
    ((n+1:ℕ):ℂ) * media (n+1) F =
      ∑ i, ∑ u ∈ nivel ι n, if i ∈ u then peso (u.erase i) * F (i ::ₘ u) else 0 := by
  have hz : (∑ i, ∑ u ∈ nivel ι n, peso u * F (i ::ₘ u)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun u _ => by rw [← mul_sum,hF,mul_zero]
  rw [grado]
  refine Eq.trans (add_zero _).symm ?_
  conv_lhs => rw [← hz,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← add_mul,sube]
  split <;> simp

theorem dos (n : ℕ) (F : Multiset ι → ℂ)
    (hF : ∀ u, ∑ i, F (i ::ₘ u) = 0) :
    ((n+2:ℕ):ℂ) * media (n+2) F = media n (Pares.inserta F) := by
  rw [borraLineal _ _ hF]
  have hh (i : ι) := extrae n i (fun u => peso (u.erase i) * F (i ::ₘ u))
  simp_rw [hh]
  simp only [Multiset.erase_cons_head]
  rw [sum_comm]
  unfold media Pares.inserta
  simp only [mul_sum]

theorem inicial (F : Multiset ι → ℂ) : media 0 F = F 0 := by
  simp [media,cero,peso,a]

end
end ReinasContraccion.Centro

/-! La exponencial en una suma de etiquetas se integra por grados.
El término lineal se anula por el centrado, antes de tomar módulos. -/
namespace ReinasContraccion.Global
open Finset Centro Inversa
noncomputable section
set_option maxHeartbeats 1900000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem potenciaPar (F : Multiset ι → ℂ) (p : ℕ) :
    potencia (Pares.inserta F) p = potencia F (p+1) := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg Pares.inserta ih

theorem pasoB (p : ℕ) : ((2*(p+1):ℕ):ℂ) * b (p+1) = b p := by
  have h0 : (p.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have h1 : (p:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  unfold b
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring

theorem par (p : ℕ) (F : Multiset ι → ℂ) (hc : centrada F) :
    media (2*p) F = b p * potencia F p 0 := by
  induction p generalizing F with
  | zero => simp [inicial,b,potencia]
  | succ p ih =>
    apply mul_left_cancel₀ (by exact_mod_cast (show 2*(p+1) ≠ 0 by omega) : ((2*(p+1):ℕ):ℂ) ≠ 0)
    rw [← mul_assoc _ (b (p+1)),pasoB,show 2*(p+1) = 2*p+2 by omega,
      dos (2*p) F hc]
    rw [ih _ (parCentrado hc), potenciaPar]

theorem impar (p : ℕ) (F : Multiset ι → ℂ) (hc : centrada F) : media (2*p+1) F = 0 := by
  induction p generalizing F with
  | zero =>
    simpa [Centro.cero] using borraLineal 0 F hc
  | succ p ih =>
    apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (2*(p+1)) :
        ((2*(p+1)+1:ℕ):ℂ) ≠ 0)
    rw [mul_zero,show 2*(p+1)+1 = 2*p+1+2 by omega,dos (2*p+1) F hc,ih _ (parCentrado hc)]

def traslada (F : Multiset ι → ℂ) (u v : Multiset ι) := F (v+u)

omit [DecidableEq ι] in
theorem centra (F : Multiset ι → ℂ) (h : centrada F) (u : Multiset ι) :
    centrada (traslada F u) := by
  intro v
  simp only [traslada,Multiset.cons_add]
  exact h _

omit [DecidableEq ι] in
theorem mueve (F : Multiset ι → ℂ) (u : Multiset ι) (p : ℕ) (v : Multiset ι) :
    potencia (traslada F u) p v = potencia F p (v+u) := by
  induction p generalizing v with
  | zero => rfl
  | succ p ih => simp only [potencia,Pares.inserta,ih,Multiset.cons_add]

def bolsa (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :=
  (range (2*j+1)).biUnion (nivel ι)

theorem dentro {j : ℕ} {u : Multiset ι} : u ∈ bolsa ι j ↔ u.card ≤ 2*j := by
  simp [bolsa,Centro.mem,Nat.lt_succ_iff]

theorem separa (j : ℕ) (F : Multiset ι → ℂ) :
    ∑ u ∈ bolsa ι j, F u = ∑ n ∈ range (2*j+1), ∑ u ∈ nivel ι n, F u := by
  unfold bolsa
  apply sum_biUnion
  intro m _ n _ hne
  exact disjoint_left.mpr fun _ hm hn => hne ((Centro.mem.mp hm).symm.trans (Centro.mem.mp hn))

theorem pares (j : ℕ) (f : ℕ → ℂ) (h : ∀ l, f (2*l+1) = 0) :
    ∑ n ∈ range (2*j+1), f n = ∑ p ∈ range (j+1), f (2*p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hr := Finset.sum_range_succ (fun p => f (2*p)) (j+1)
    rw [sum_range_succ,show 2*(j+1) = 2*j+1+1 by omega,sum_range_succ,h,ih,add_zero]
    exact hr.symm

theorem evalua (j : ℕ) (F : Multiset ι → ℂ) (h : centrada F) (u : Multiset ι) :
    (∑ v ∈ bolsa ι j, peso v * F (v+u)) = expPar j F u := by
  rw [separa]
  change (∑ n ∈ range (2*j+1), media n (traslada F u)) = _
  rw [pares j _ (fun p => impar p _ (centra F h u)),expPar]
  refine sum_congr rfl fun p _ => ?_
  rw [par p _ (centra F h u),mueve,zero_add]

def previo (d : ℕ) : ℂ := if d=0 then 0 else a (d-1)
def g (d : ℕ) : ℂ := previo d + a d

def termino (S : Finset ι) (u : Multiset ι) : ℂ :=
  (∏ i ∈ S, previo (u.count i)) * ∏ i ∈ Sᶜ, a (u.count i)

theorem incluye (S : Finset ι) (v : Multiset ι) :
    termino S (v+S.val) = peso v := by
  unfold termino peso
  rw [← prod_mul_prod_compl S (fun i => a (v.count i))]
  congr 1
  · exact prod_congr rfl fun i hi => by
      rw [Multiset.count_add,Multiset.count_eq_one_of_mem S.nodup hi]
      simp [previo]
  · exact prod_congr rfl fun i hi => by
      have hx : i ∉ S.val := mem_compl.mp hi
      rw [Multiset.count_add,Multiset.count_eq_zero.mpr hx,add_zero]

theorem cubre (S : Finset ι) (u : Multiset ι) (hu : termino S u ≠ 0) :
    S.val ≤ u := by
  rw [Multiset.le_iff_subset S.nodup]
  intro i hi
  by_contra hn
  have hz : previo (u.count i) = 0 := by simp [previo,Multiset.count_eq_zero.mpr hn]
  exact hu (by rw [termino,prod_eq_zero (show i ∈ S from hi) hz,zero_mul])

theorem incorpora (j : ℕ) (F : Multiset ι → ℂ) (hs : ∀ u : Multiset ι, 2*j < u.card → F u = 0)
    (S : Finset ι) :
    ∑ u ∈ bolsa ι j, termino S u * F u = ∑ v ∈ bolsa ι j, peso v * F (v+S.val) := by
  symm
  refine sum_bij_ne_zero (fun v _ _ => v+S.val) ?_ ?_ ?_ ?_
  · intro v _ h
    rw [dentro]
    exact le_of_not_gt fun hv => h (by rw [hs _ hv,mul_zero])
  · exact fun _ _ _ _ _ _ he => add_right_cancel he
  · intro u hu hz
    have hc := cubre S u (left_ne_zero_of_mul hz)
    obtain ⟨v,hv⟩ := exists_add_of_le hc
    rw [add_comm] at hv
    subst u
    have ho := dentro.mp hu
    rw [Multiset.card_add] at ho
    rw [incluye] at hz
    exact ⟨v,dentro.mpr (by omega),hz,rfl⟩
  · intro v _ _
    rw [incluye]

theorem conjunto (j : ℕ) (F : Multiset ι → ℂ) (hc : centrada F)
    (hs : ∀ u : Multiset ι, 2*j < u.card → F u = 0)
    (ho : ∀ u : Multiset ι, u.card % 2 ≠ 0 → F u = 0) :
    (∑ p ∈ range (j+1), ∑ u ∈ nivel ι (2*p), (∏ i, g (u.count i)) * F u) =
    ∑ S : Finset ι, expPar j F S.val := by
  let D (u : Multiset ι) := (∏ i, g (u.count i)) * F u
  have hz (a : ℕ) : ∑ u ∈ nivel ι (2*a+1), D u = 0 := by
    refine sum_eq_zero fun u hu => ?_
    unfold D
    rw [ho u (by rw [Centro.mem.mp hu]; omega),mul_zero]
  calc
    _ = ∑ u ∈ bolsa ι j, D u := by rw [separa,pares j _ hz]
    _ = ∑ u ∈ bolsa ι j, ∑ S : Finset ι, termino S u * F u := by
      refine sum_congr rfl fun u _ => ?_
      unfold D g termino
      rw [Fintype.prod_add,Finset.sum_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun S _ => (incorpora j F hs S).trans (evalua j F hc S.val)

end
end ReinasContraccion.Global

