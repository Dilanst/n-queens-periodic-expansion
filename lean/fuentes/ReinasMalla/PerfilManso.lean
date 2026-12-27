import ReinasMalla.Potencias
import ReinasMalla.Diagrama

/-! # Los factores del perfil, muestreados en sus líneas, son mansos. Demostrado desde `LeyDebilFuerte`. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasTaylor ReinasGanancia
noncomputable section
open scoped Classical

theorem suaveEscala {a b B c : ℝ} {p : ℕ} {f : ℝ → ℝ} (h : Suave a b p B f) :
    Suave a b p (2^(p+1)*B*|c|) fun x => f x * c := by
  have hc : ∀ q : ℕ, Suave a b q |c| fun _ => c := fun q => by
    have cero (d : ℝ) (hd : |d| ≤ |c|) : Cero a b |c| fun _ => d :=
      ⟨abs_nonneg _,fun _ _ => hd,fun x _ y _ => by simpa using mul_nonneg (abs_nonneg c) (abs_nonneg (y-x))⟩
    have z : ∀ q : ℕ, Suave a b q |c| fun _ => (0:ℝ) := fun q => by
      induction q with
      | zero => exact cero 0 (by simp)
      | succ q ih => exact ⟨cero 0 (by simp),fun _ => 0,fun x _ ε hε => ⟨1,one_pos,fun y _ _ => by
          simpa using mul_nonneg hε.le (abs_nonneg (y-x))⟩,ih⟩
    cases q with
    | zero => exact cero c le_rfl
    | succ q => exact ⟨cero c le_rfl,fun _ => 0,fun x _ ε hε => ⟨1,one_pos,fun y _ _ => by
          simpa using mul_nonneg hε.le (abs_nonneg (y-x))⟩,z q⟩
  exact productoSuave h (hc p)

/-- Una función regular en un tramo cerrado es ahí una función global de la misma clase. -/
theorem prolonga (hD : LeyDebilFuerte) {a b : ℝ} {p : ℕ} {f : ℝ → ℝ} (hab : a < b) (h : Reg a b p f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (p:ℕ∞) g ∧ ∀ x ∈ Set.Icc a b, f x = g x := by
  obtain ⟨B,hB⟩ := h
  refine hD hab fun u => ⟨2^(p+1)*B*|u|,?_⟩
  have e : (fun x => innerₗ ℝ (f x) u) = fun x => f x * u := by
    funext x; rw [innerₗ_apply]; simp [mul_comm]
  rw [e]
  exact suaveEscala hB

/-- Condiciones de «el nodo (v + b/2)/n está en el tramo [k, k+1)/12^S». -/
def atomosTramo (S b : ℕ) (k : ℤ) : List (Atomo Unit) :=
  [.positivo (fun _ => 2*12^S) (-(2*k)) (12^S*b),.positivo (fun _ => -(2*12^S)) (2*(k+1)) (-(12^S*b)-1)]

theorem valeTramo (S b : ℕ) (k : ℤ) {n : ℕ} (hn : 0 < n) (x : Unit → ℤ) :
    (∀ a ∈ atomosTramo S b k, a.vale n x) ↔
      (k:ℝ) ≤ 12^S*(((x ():ℝ)+b/2)/n) ∧ 12^S*(((x ():ℝ)+b/2)/n) < k+1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have e : (12:ℝ)^S*(((x ():ℝ)+b/2)/n) = (12^S*((x ():ℝ)+b/2))/n := by ring
  simp only [atomosTramo,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Atomo.vale]
  refine and_congr ?_ ?_
  · have : (k:ℝ) ≤ 12^S*(((x ():ℝ)+b/2)/n) ↔ (0:ℝ) ≤ 2*12^S*x () + -(2*k)*n + 12^S*b := by
      rw [e,le_div_iff₀ hp]
      constructor <;> intro h <;> linarith
    rw [this]
    simp only [afin,univ_unique,sum_singleton]
    exact_mod_cast Iff.rfl
  · have : 12^S*(((x ():ℝ)+b/2)/n) < (k:ℝ)+1 ↔ (0:ℝ) < -(2*12^S)*x () + 2*(k+1)*n + -(12^S*b) := by
      rw [e,div_lt_iff₀ hp]
      constructor <;> intro h <;> linarith
    rw [this]
    simp only [afin,univ_unique,sum_singleton]
    have c : ∀ z : ℤ, 0 ≤ z - 1 ↔ 0 < z := fun z => by omega
    rw [← add_sub_assoc,c]
    exact_mod_cast Iff.rfl

/-- Cada nodo de [A, R) cae en un solo tramo, y ahí la función es la de ese tramo. -/
theorem sumaTramos {E : Type} [AddCommGroup E] {φ : ℝ → E} {g : ℤ → ℝ → E} {A R : ℤ} {S : ℕ}
    (he : ∀ k, A*12^S ≤ k → k+1 ≤ R*12^S → ∀ s : ℝ, (k:ℝ) ≤ 12^S*s → 12^S*s < k+1 → φ s = g k s) {s : ℝ}
    (h1 : (A:ℝ) ≤ s) (h2 : s < R) :
    φ s = ∑ k ∈ Ico (A*12^S) (R*12^S), if (k:ℝ) ≤ 12^S*s ∧ 12^S*s < k+1 then g k s else 0 := by
  let k : ℤ := ⌊12^S*s⌋
  have k1 : (k:ℝ) ≤ 12^S*s := Int.floor_le _
  have k2 : 12^S*s < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hM : (0:ℝ) < 12^S := by positivity
  have k3 : A*12^S ≤ k := Int.le_floor.mpr (by push_cast; nlinarith [h1])
  have k4 : k < R*12^S := Int.floor_lt.mpr (by push_cast; nlinarith [h2])
  rw [sum_eq_single_of_mem k (mem_Ico.mpr ⟨k3,k4⟩) fun j _ hj => if_neg fun h => hj ?_,if_pos ⟨k1,k2⟩]
  · exact he k k3 (by omega) s k1 k2
  · exact (Int.floor_eq_iff.mpr ⟨h.1,h.2⟩).symm

/-- Muestreo de una función por tramos en los nodos (x + b/2)/n de una familia de líneas. -/
theorem muestraMansa (hD : LeyDebilFuerte) {φ : ℝ → ℝ} {A R : ℤ} (hφ : ∀ S : ℕ, Campo (12^S) S A R φ)
    (F : Fam) (b : ℕ) (hn : ∀ n : ℕ, 0 < n → ∀ v ∈ lineasFis n F,
      (A:ℝ) ≤ ((v:ℝ)+b/2)/n ∧ ((v:ℝ)+b/2)/n < R) :
    MansaN fun n (x : Unit → ℤ) => if x () ∈ lineasFis n F then φ (((x () : ℝ)+b/2)/n) else 0 := by
  intro S
  have hm : (0:ℝ) < ((12^S:ℕ):ℝ) := by positivity
  have ex (k : ℤ) : ∃ g : ℝ → ℝ, ContDiff ℝ (S:ℕ∞) g ∧ (A*12^S ≤ k → k+1 ≤ R*12^S →
      ∀ s : ℝ, (k:ℝ) ≤ 12^S*s → 12^S*s < k+1 → φ s = g s) := by
    by_cases h : A*12^S ≤ k ∧ k+1 ≤ R*12^S
    · have h1 : (A:ℝ) ≤ (k:ℝ)/((12^S:ℕ):ℝ) := by rw [le_div_iff₀ hm]; exact_mod_cast h.1
      have h2 : ((k:ℝ)+1)/((12^S:ℕ):ℝ) ≤ R := by rw [div_le_iff₀ hm]; exact_mod_cast h.2
      have hab : (k:ℝ)/((12^S:ℕ):ℝ) < ((k:ℝ)+1)/((12^S:ℕ):ℝ) := div_lt_div_of_pos_right (by linarith) hm
      obtain ⟨g,hg,he⟩ := prolonga hD hab (hφ S _ _ h1 hab.le h2 (limpioTramo (12^S) (by positivity) k))
      refine ⟨g,hg,fun _ _ s h3 h4 => he s ⟨?_,?_⟩⟩
      · rw [div_le_iff₀ hm]; push_cast; linarith
      · rw [le_div_iff₀ hm]; push_cast; linarith
    · exact ⟨fun _ => 0,contDiff_const,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose g hg he using ex
  let u (k : ℤ) (n : ℕ) (x : Unit → ℤ) : ℝ := (if ∀ a ∈ atomosLinea F (), a.vale n x then 1 else 0) *
    ((if ∀ a ∈ atomosTramo S b k, a.vale n x then 1 else 0) * g k ((punto n x).2 () + (b:ℝ)/2*(punto n x).1))
  have hs : MansaS S fun n x => ∑ k ∈ Ico (A*12^S) (R*12^S), u k n x := by
    refine MansaS.suma _ fun k _ => (mansaRegion _).por ((mansaRegion _).por ?_)
    exact mansaPeso (G := fun z => g k (z.2 () + (b:ℝ)/2*z.1)) ((hg k).comp
      (((contDiff_apply ℝ ℝ ()).comp contDiff_snd).add (contDiff_const.mul contDiff_fst)))
  refine hs.igual fun n hp x => ?_
  have hnz : (n:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : (punto n x).2 () + (b:ℝ)/2*(punto n x).1 = ((x ():ℝ)+b/2)/n := by
    simp only [punto]; field_simp; ring
  simp only [u,e,if_congr (valeLinea F () n x) rfl rfl,if_congr (valeTramo S b _ hp x) rfl rfl,← mul_sum]
  split_ifs with hx
  · obtain ⟨h1,h2⟩ := hn n hp _ hx
    rw [one_mul,sumaTramos he h1 h2]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  · rw [zero_mul]

theorem perfilManso : ReduccionPerfil := by
  intro hD P hP F
  have hN := regularidad hP
  cases F
  · refine (muestraMansa hD (A := 0) (R := 1) (φ := P.fila) (fun S => (hN S).fila) .R 1
      fun n hn v hv => ?_).igual fun n _ x => by simp [factorZ]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ)+1 ≤ n := by exact_mod_cast h.2
    push_cast
    rw [le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith
  · refine (muestraMansa hD (A := 0) (R := 1) (φ := P.columna) (fun S => (hN S).columna) .C 1
      fun n hn v hv => ?_).igual fun n _ x => by simp [factorZ]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ)+1 ≤ n := by exact_mod_cast h.2
    push_cast
    rw [le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith
  · refine (muestraMansa hD (A := -1) (R := 1) (φ := P.resta) (fun S => (hN S).resta) .D 0
      fun n hn v hv => ?_).igual fun n _ x => by simp [factorZ]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := mem_Ioo.mp hv
    have h1 : -(n:ℝ) < v := by exact_mod_cast h.1
    have h2 : (v:ℝ) < n := by exact_mod_cast h.2
    push_cast
    rw [le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith
  · refine (muestraMansa hD (A := 0) (R := 2) (φ := P.suma) (fun S => (hN S).suma) .A 2
      fun n hn v hv => ?_).igual fun n _ x => by simp [factorZ]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ) < 2*n-1 := by exact_mod_cast h.2
    push_cast
    rw [le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith

end
end ReinasMalla
#print axioms ReinasMalla.perfilManso
