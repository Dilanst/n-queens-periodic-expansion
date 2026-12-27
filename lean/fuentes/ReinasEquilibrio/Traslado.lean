import ReinasEquilibrio.SaltosMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

abbrev Sitios (n : ℕ) := Fin (n-1) × Fin n
abbrev Ob (n : ℕ) := Fin (2*n-1)
abbrev Eti (n : ℕ) := Fin n → Fin n → Fin (2*n)

def bajaD (t : Sitios n) : Ob n := ⟨n + t.1.val - t.2.val, by omega⟩
def bajaA (t : Sitios n) : Ob n := ⟨t.1.val + t.2.val + 1, by omega⟩

structure Desplaza (F : Eti n) (f : Sitios n → Ob n) : Prop where
  iz : ∀ t, F (antes t.1) t.2 = antes (f t)
  de : ∀ t, F (despues t.1) t.2 = despues (f t)
  inj : ∀ i, Function.Injective (F i)

theorem mueveD : Desplaza (n:=n) idD bajaD := by
  constructor
  · intro t; rfl
  · intro t; apply Fin.ext; simp only [idD,despues,bajaD]; omega
  · intro i x y h
    have := congrArg Fin.val h
    simp only [idD] at this
    exact Fin.ext (by omega)

theorem mueveA : Desplaza (n:=n) idA bajaA := by
  constructor
  · intro t; rfl
  · intro t; apply Fin.ext; simp only [idA,despues,bajaA]; omega
  · intro i x y h
    have := congrArg Fin.val h
    simp only [idA] at this
    exact Fin.ext (by omega)

def punta (hn : 0 < n) : Fin n := ⟨n-1,by omega⟩
def inicio (hn : 0 < n) : Fin n := ⟨0,hn⟩

theorem sinPunta (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i, v i = (∑ i, v (antes i)) + v (punta hn) := by
  cases n with
  | zero => omega
  | succ m => exact Fin.sum_univ_castSucc v

theorem sinInicio (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i, v i = (∑ i, v (despues i)) + v (inicio hn) := by
  cases n with
  | zero => omega
  | succ m => exact (Fin.sum_univ_succ v).trans (add_comm _ _)

theorem antInj {m : ℕ} : Function.Injective (@antes m) := by
  intro i j h
  have ht := congrArg Fin.val h
  exact Fin.ext ht

theorem desInj {m : ℕ} : Function.Injective (@despues m) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

def troca (x : Tabla n) (t : Sitios n) := p x (despues t.1) t.2 - p x (antes t.1) t.2
def parte (f : Sitios n → Ob n) (k : Ob n) := univ.filter fun t => f t = k
def toca (x : Tabla n) (F : Eti n) (i : Fin n) (k : Fin (2*n)) :=
  ∑ j, if F i j = k then p x i j else 0

theorem perfilPaso {F : Eti n} {f : Sitios n → Ob n} (hf : Desplaza F f)
    (hn : 0 < n) (x : Tabla n) (k : Ob n) :
    ∑ t ∈ parte f k, troca x t = fibra x F (despues k) - fibra x F (antes k)
      + toca x F (punta hn) (antes k) - toca x F (inicio hn) (despues k) := by
  have hi : fibra x F (antes k) =
      (∑ t ∈ parte f k, p x (antes t.1) t.2) + toca x F (punta hn) (antes k) := by
    rw [fibra,sinPunta hn,parte,sum_filter,Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hf.iz (i,j)]
    simp only [antInj.eq_iff]
  have hj : fibra x F (despues k) =
      (∑ t ∈ parte f k, p x (despues t.1) t.2) + toca x F (inicio hn) (despues k) := by
    rw [fibra,sinInicio hn,parte,sum_filter,Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hf.de (i,j)]
    simp only [desInj.eq_iff]
  simp only [troca,sum_sub_distrib,hi,hj]
  ring

theorem tocaCota {F : Eti n} {f : Sitios n → Ob n} (hf : Desplaza F f)
    {x : Tabla n} (hx : Exacta x) (i : Fin n) (k : Fin (2*n)) :
    0 ≤ toca x F i k ∧ toca x F i k ≤ alto := by
  unfold toca
  by_cases h : ∃ j, F i j = k
  · obtain ⟨j,rfl⟩ := h
    simp only [(hf.inj i).eq_iff, sum_ite_eq', mem_univ,if_true]
    refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
    unfold z
    linarith only [(hx.caja.1 i).2,(hx.caja.2.1 j).2,(hx.caja.2.2.1 (idD i j)).2,
      (hx.caja.2.2.2 (idA i j)).2]
  · push_neg at h
    simp [h,alto,(Real.exp_pos _).le]

theorem saltoFibra {F : Eti n} {f : Sitios n → Ob n} (hf : Desplaza F f)
    {x : Tabla n} (hx : Exacta x) (hn : 0 < n) (v : Fin (2*n) → ℝ)
    (hv : ∀ k, fibra x F k + (n:ℝ)*Real.exp (v k) = n) (k : Ob n) :
    |(∑ t ∈ parte f k, troca x t) +
      (n:ℝ)*(Real.exp (v (despues k)) - Real.exp (v (antes k)))| ≤ 2*alto := by
  rw [perfilPaso hf hn]
  have a := tocaCota hf hx (punta hn) (antes k)
  have b := tocaCota hf hx (inicio hn) (despues k)
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,hv (antes k),hv (despues k)]

end
end ReinasEquilibrio
