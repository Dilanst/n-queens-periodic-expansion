import ReinasTramo.Historia
import ReinasTramo.Choque
import ReinasTramo.Frecuencia
namespace ReinasTramo
open Finset ReinasTrayecto ReinasMascara ReinasExistencia ReinasFila.Fisico
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {n M s : ℕ} {L : Finset ℕ}
namespace Cub
variable (c : Cub n L M s)

theorem distintas (x : c.Hist) : c.numero x 0 = 1 := by
  have h : (univ.filter fun y => c.suf 0 y = c.suf 0 x) = {x} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hy => c.distingue hy,fun hy => hy ▸ rfl⟩
  simp [numero,h]

theorem vacantes (i : ℕ) :
    (∑ x : c.Hist, if (inc n L (c.lee i x)).card = 1 then (1:ℝ) else 0) =
    (Fintype.card c.Hist:ℝ) * (((M:ℝ)-s)/M) := by
  rw [Fintype.sum_prod_type]
  have hx (X : ↥c.F) :
      (univ.filter (fun j => ¬ (inc n L (c.elem X j)).card = 1)).card = s := by
    rw [c.cuentaIndices X (fun e => ¬ (inc n L e).card = 1)]
    refine Eq.trans (congrArg card ?_) (c.celdas X X.property)
    ext e
    have he := (soporte n L e).2.1
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  have h (X : ↥c.F) := frecuenta (M:=M) (s:=s) (fun j => (inc n L (c.elem X j)).card = 1)
    (c.ind i) (hx X)
  simp only [lee,orden,h,sum_const,nsmul_eq_mul,card_univ,Hist,Fintype.card_prod,
    Fintype.card_perm,Fintype.card_fin,Nat.cast_mul,mul_assoc]

theorem cuenta (i : ℕ) (hi : i < M) (e : Ind n L) :
    (∑ x : c.Hist, if c.queda i x e then (1:ℝ) else 0) =
      ∑ x : c.Hist, if (inc n L e).card = 1 ∨ (e ∈ x.1.val ∧ (inc n L e).card = 4)
      then ((i+1:ℕ):ℝ)/M else ((i+1:ℕ).descFactorial 4:ℝ) / M.descFactorial 4 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro X _
  have H : (c.toca X e).card = if (inc n L e).card = 1 ∨ e ∈ X.val then 1 else 4 :=
    (c.cuentaIndices X (fun b => ¬ Disjoint (inc n L b) (inc n L e))).trans
      (choqueReal X.val (c.uno X X.property) e)
  have hr := cuentaRango (c.toca X e) (i+1) hi
  have ha := (soporte n L e).2.1
  have hh : (inc n L e).card = 1 ∨ (e ∈ X.val ∧ (inc n L e).card = 4) ↔
      (inc n L e).card = 1 ∨ e ∈ X.val := by rcases ha with ha|ha <;> simp [ha]
  have hx : (∑ σ : Equiv.Perm (Fin M), if c.queda i (X,σ) e then (1:ℝ) else 0) =
      (M.factorial:ℝ) * (((i+1:ℕ).descFactorial (c.toca X e).card:ℝ) / M.descFactorial (c.toca X e).card) := by
    refine Eq.trans (sum_congr rfl ?_) hr
    intro σ _
    by_cases ht : c.queda i (X,σ) e
    · rw [if_pos ht]; exact (if_pos ht).symm
    · rw [if_neg ht]; exact (if_neg ht).symm
  simp only [hx,hh,H,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
  split <;> simp

theorem inventario (ht : L.card = M + 3*s) (hne : 0 < c.F.card) :
    Nonempty (Inventario n L M s c.F.card) := by
  obtain ⟨X,hX⟩ := card_pos.mp hne
  refine ⟨{
    α := c.Hist
    γ := Fin M → Option (Ind n L)
    T := univ
    R := fun x e => e ∈ x.1.val ∧ (inc n L e).card = 4
    a := c.lee
    g := fun i => c.suf (i+1)
    d := c.numero
    libre := c.queda
    nonempty := ⟨(⟨X,hX⟩,1),mem_univ _⟩
    tam := ht
    tarifa := tarifaFisica n L
    cubre := fun x _ => c.cubre x
    celdas := ?_
    tipo := fun _ _ _ h => h.2
    frecuencia := fun i _ => by rw [card_univ];exact c.vacantes i
    final := fun x _ => c.distintas x
    inicio := ?_
    antes := fun i _ x _ => by
      unfold numero
      apply congrArg (fun r : ℕ => (r:ℝ))
      apply congrArg Finset.card
      ext y
      simp only [mem_filter]
    tras := ?_
    sigue := fun i hi x _ y _ => c.siguiente i hi x y
    cuenta := fun i hi e => by
      refine (c.cuenta i hi e).trans (sum_congr rfl ?_)
      intro x _
      by_cases b : (inc n L e).card = 1 ∨ (e ∈ x.1.val ∧ (inc n L e).card = 4) <;> simp [b]
    }⟩
  · intro x _
    refine le_of_eq (Eq.trans ?_ (c.celdas x.1 x.1.property))
    apply congrArg Finset.card
    ext b
    simp only [mem_filter,mem_univ,true_and]
  · intro x _
    have hx (y : c.Hist) : c.suf M y = c.suf M x := by
      funext j
      simp [suf,not_le.mpr j.isLt]
    simp [numero,hx,Hist,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]
  · intro i hi x _
    unfold numero
    apply congrArg (fun r : ℕ => (r:ℝ))
    apply congrArg Finset.card
    ext y
    simp only [mem_filter,c.divide hi]

end Cub
end
end ReinasTramo
