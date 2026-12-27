import ReinasMalla.Corte
import Mathlib.Data.Fintype.Option

/-! # El álgebra de las funciones mansas, con la ley de la suma como única hipótesis. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {S : ℕ} {f g : ℕ → (V → ℤ) → ℝ}

/-! ## Reglas de `MansaN` y de `Mansa` -/

theorem MansaN.mas (hf : MansaN f) (hg : MansaN g) : MansaN fun n x => f n x + g n x :=
  fun S => (hf S).mas (hg S)
theorem MansaN.por (hf : MansaN f) (hg : MansaN g) : MansaN fun n x => f n x * g n x :=
  fun S => (hf S).por (hg S)
theorem MansaN.igual (h : MansaN f) (e : ∀ n, 0 < n → ∀ x, g n x = f n x) : MansaN g := fun S => (h S).igual e
theorem MansaN.mansa (h : MansaN f) : Mansa f := ⟨0,h.igual fun n _ x => by simp⟩

theorem mansaH (k : ℕ) : MansaN fun n (_ : V → ℤ) => (1/(n:ℝ))^k := fun _ => mansaPot k

theorem Mansa.sube (h : ∃ E, MansaN fun n x => f n x / (n:ℝ)^E) (F : ℕ) :
    ∃ E ≥ F, MansaN fun n x => f n x / (n:ℝ)^E := by
  obtain ⟨E,h⟩ := h
  refine ⟨E+F,Nat.le_add_left _ _,(h.por (mansaH F)).igual fun n hn x => ?_⟩
  rw [pow_add,one_div,inv_pow,div_mul_eq_div_div,div_eq_mul_inv]

theorem Mansa.igual (h : Mansa f) (e : ∀ n, 0 < n → ∀ x, g n x = f n x) : Mansa g :=
  h.imp fun _ h => h.igual fun n hn x => by rw [e n hn x]

theorem Mansa.cambia (h : Mansa f)
    (e : ∀ K, ∃ N, ∀ n ≥ N, 0 < n → ∀ x, EnCaja K n x → g n x = f n x) : Mansa g :=
  h.imp fun _ h S => (h S).cambia fun K => (e K).imp fun _ hN n hn hp x hx => by rw [hN n hn hp x hx]

theorem Mansa.por (hf : Mansa f) (hg : Mansa g) : Mansa fun n x => f n x * g n x := by
  obtain ⟨E,hf⟩ := hf
  obtain ⟨F,hg⟩ := hg
  exact ⟨E+F,(hf.por hg).igual fun n _ x => by rw [pow_add,div_mul_div_comm]⟩

theorem Mansa.mas (hf : Mansa f) (hg : Mansa g) : Mansa fun n x => f n x + g n x := by
  obtain ⟨E,hf⟩ := hf
  obtain ⟨F,hg⟩ := hg
  refine ⟨E+F,((hf.por (mansaH F)).mas (hg.por (mansaH E))).igual fun n hn x => ?_⟩
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [pow_add,one_div,inv_pow,inv_pow]
  field_simp
  ring

theorem mansa_cte (c : ℝ) : Mansa fun _ (_ : V → ℤ) => c := MansaN.mansa fun _ => mansaCte c

theorem mansa_region (R : List (Atomo V)) : Mansa fun n x => if ∀ a ∈ R, a.vale n x then 1 else 0 :=
  MansaN.mansa fun _ => mansaRegion R

/-- El tamaño n es una función mansa. -/
theorem mansa_n (k : ℕ) : Mansa fun n (_ : V → ℤ) => (n:ℝ)^k :=
  ⟨k,fun _ => (mansaCte 1).igual fun n hn _ => div_self (by positivity)⟩

theorem mansa_h (k : ℕ) : Mansa fun n (_ : V → ℤ) => (1/(n:ℝ))^k := (mansaH k).mansa

theorem Mansa.escala (h : Mansa f) (c : ℝ) : Mansa fun n x => c * f n x := (mansa_cte c).por h

theorem Mansa.menos (hf : Mansa f) (hg : Mansa g) : Mansa fun n x => f n x - g n x :=
  (hf.mas (hg.escala (-1))).igual fun n _ x => by ring

theorem Mansa.suma {ι : Type} (s : Finset ι) {u : ι → ℕ → (V → ℤ) → ℝ} (h : ∀ i ∈ s, Mansa (u i)) :
    Mansa fun n x => ∑ i ∈ s, u i n x := by
  induction s using Finset.induction_on with
  | empty => simpa using mansa_cte (V := V) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Mansa.producto {ι : Type} (s : Finset ι) {u : ι → ℕ → (V → ℤ) → ℝ} (h : ∀ i ∈ s, Mansa (u i)) :
    Mansa fun n x => ∏ i ∈ s, u i n x := by
  induction s using Finset.induction_on with
  | empty => simpa using mansa_cte (V := V) 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).por (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Mansa.afina {f : ℕ → (W → ℤ) → ℝ} (h : Mansa f) (s : Cambio W V) :
    Mansa fun n (y : V → ℤ) => f n (s.forma n y) := h.imp fun _ h S => (h S).afina s

theorem Mansa.renombra {f : ℕ → (W → ℤ) → ℝ} (h : Mansa f) (r : W → V) :
    Mansa fun n (y : V → ℤ) => f n fun w => y (r w) := h.imp fun _ h S => (h S).renombra r

/-! ## Sumas en una etiqueta -/

variable {f : ℕ → (Option V → ℤ) → ℝ}

theorem Mansa.caja (hS : LeySuma) (h : Mansa f) (K : ℕ) :
    Mansa fun n x => ∑ v ∈ Icc (-((K:ℤ)*n)) ((K:ℤ)*n), f n (pon v x) := by
  obtain ⟨E,h⟩ := h
  refine ⟨E+1,MansaN.igual (fun S => hS (h S) K) fun n hn x => ?_⟩
  unfold sumaCaja
  rw [← sum_div,pow_succ,one_div,div_mul_eq_div_div,div_eq_inv_mul (_/_)]

/-- La caja de todas las etiquetas. -/
def cajaT (V : Type) [Fintype V] (K n : ℕ) : Finset (V → ℤ) :=
  Fintype.piFinset fun _ : V => Icc (-((K:ℤ)*n)) ((K:ℤ)*n)

theorem enCajaT {V : Type} [Fintype V] {K n : ℕ} {x : V → ℤ} :
    x ∈ cajaT V K n ↔ ∀ v, x v ∈ Icc (-((K:ℤ)*n)) ((K:ℤ)*n) := Fintype.mem_piFinset

/-- Suma total sobre una caja de todas las etiquetas. -/
def total (K : ℕ) (f : ℕ → (V → ℤ) → ℝ) (n : ℕ) : ℝ := ∑ x ∈ cajaT V K n, f n x

theorem totalOption (K : ℕ) (f : ℕ → (Option V → ℤ) → ℝ) (n : ℕ) :
    total K f n = total K (fun n x => ∑ v ∈ Icc (-((K:ℤ)*n)) ((K:ℤ)*n), f n (pon v x)) n := by
  unfold total
  rw [sum_comm,← sum_product']
  symm
  refine sum_nbij' (fun p => pon p.1 p.2) (fun y => (y none,fun v => y (some v))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨v,x⟩ h
    rw [mem_product,enCajaT] at h
    exact enCajaT.mpr fun o => by cases o with
      | none => exact h.1
      | some w => exact h.2 w
  · intro y h
    rw [enCajaT] at h
    exact mem_product.mpr ⟨h none,enCajaT.mpr fun v => h (some v)⟩
  · rintro ⟨v,x⟩ _; rfl
  · intro y _; funext o; cases o <;> rfl
  · intro _ _; rfl

theorem totalEquiv (e : V ≃ W) (K : ℕ) (f : ℕ → (W → ℤ) → ℝ) (n : ℕ) :
    total K f n = total K (fun n (x : V → ℤ) => f n fun w => x (e.symm w)) n := by
  unfold total
  refine sum_nbij' (fun y v => y (e v)) (fun x w => x (e.symm w)) ?_ ?_ ?_ ?_ ?_
  · intro y h; rw [enCajaT] at h ⊢; exact fun v => h _
  · intro y h; rw [enCajaT] at h ⊢; exact fun v => h _
  · intro y _; funext w; simp
  · intro y _; funext w; simp
  · intro y _; simp

/-- Sumadas todas las etiquetas de una red mansa queda una sucesión mansa. -/
theorem Mansa.total (hS : LeySuma) : ∀ {V : Type} [Fintype V] {f : ℕ → (V → ℤ) → ℝ}, Mansa f → ∀ K : ℕ,
    Mansa fun n (_ : Empty → ℤ) => ReinasMalla.total K f n := by
  intro V _
  refine Fintype.induction_empty_option (P := fun V _ => ∀ {f : ℕ → (V → ℤ) → ℝ}, Mansa f → ∀ K : ℕ,
    Mansa fun n (_ : Empty → ℤ) => ReinasMalla.total K f n) ?_ ?_ ?_ V
  · intro V W _ e ih f hf K
    letI := Fintype.ofEquiv W e.symm
    have h := ih (hf.renombra e.symm) K
    refine h.igual fun n _ _ => ?_
    exact totalEquiv e K f n
  · intro f hf K
    refine (hf.renombra (V := Empty) PEmpty.elim).igual fun n _ x => ?_
    have : cajaT PEmpty K n = {fun w => x w.elim} := by
      ext y
      rw [enCajaT,mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _,fun _ v => v.elim⟩
    unfold ReinasMalla.total
    rw [this,sum_singleton]
  · intro V _ ih f hf K
    exact (ih (hf.caja hS K) K).igual fun n _ _ => totalOption K f n

end
end ReinasMalla
