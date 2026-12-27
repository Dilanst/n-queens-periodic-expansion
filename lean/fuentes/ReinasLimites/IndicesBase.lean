import ReinasLimites.IndicesMeta
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ReinasLimites
open ReinasRedes ReinasExistencia ReinasOperador Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n l : ℕ}

abbrev TripleI (n : ℕ) := Fin n × Fin n × Fin n

def sentidoI (h : ℕ) := if h = 0 then 1 else 2

abbrev CapaI (l n : ℕ) (h : Fin n) :=
  Fin (n-l*h.val) × Fin (n-l*h.val) × Fin (sentidoI h.val)

abbrev PrismaI (l n : ℕ) := Σ h : Fin n, CapaI l n h

/-- d h especifica la columna del inicio respecto al extremo de columna menor.
Invertir el orden de las filas sustituye d h por l*h - d h. -/
def enlazaI (l : ℕ) (d : ℕ → ℕ) (y : TripleI n) (h a x : ℕ) : Prop :=
  ((y.1:ℕ) = a ∧ (y.2.1:ℕ) = x + d h ∧ (y.2.2:ℕ) = a + l*h) ∨
  (0 < h ∧ (y.1:ℕ) = a + l*h ∧ (y.2.1:ℕ) = x + (l*h - d h) ∧ (y.2.2:ℕ) = a)

def delPrisma (d : ℕ → ℕ) (hd : ∀ h, d h ≤ l*h) (z : PrismaI l n) : TripleI n :=
  let h := z.1.val
  let a := z.2.1.val
  let x := z.2.2.1.val
  have ha : a < n-l*h := z.2.1.isLt
  have hx : x < n-l*h := z.2.2.1.isLt
  have hk := hd h
  if z.2.2.2.val = 0 then
    (⟨a,by omega⟩,⟨x+d h,by omega⟩,⟨a+l*h,by omega⟩)
  else
    (⟨a+l*h,by omega⟩,⟨x+(l*h-d h),by omega⟩,⟨a,by omega⟩)

theorem delPrismaEnlaza {d : ℕ → ℕ} (hd : ∀ h, d h ≤ l*h) (z : PrismaI l n) :
    enlazaI l d (delPrisma d hd z) z.1 z.2.1 z.2.2.1 := by
  have ht := z.2.2.2.isLt
  unfold sentidoI at ht
  unfold enlazaI delPrisma
  dsimp only
  split_ifs with hs
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · exact Or.inr ⟨by split_ifs at ht <;> omega,rfl,rfl,rfl⟩

theorem delPrismaIny {d : ℕ → ℕ} (hl : 0 < l) (hd : ∀ h, d h ≤ l*h) :
    Function.Injective (delPrisma (n:=n) d hd) := by
  rintro ⟨h,a,x,t⟩ ⟨k,b,y,u⟩ he
  have h₁ : l*h.val = l*k.val := by
    have he' := congrArg (fun v : TripleI n => max v.1.val v.2.2.val - min v.1.val v.2.2.val) he
    simp only [delPrisma] at he'
    split_ifs at he' <;> simp only at he' <;> omega
  have hk : h = k := Fin.ext (Nat.eq_of_mul_eq_mul_left hl h₁)
  subst k
  have ht := t.isLt
  have hu := u.isLt
  unfold sentidoI at ht hu
  have hm := Nat.le_mul_of_pos_left h.val hl
  simp only [delPrisma] at he
  have hh : a.val = b.val ∧ x.val = y.val ∧ t.val = u.val := by
    split_ifs at he ht hu <;>
      simp only [Prod.mk.injEq,Fin.mk.injEq] at he <;> omega
  obtain ⟨rfl,rfl,rfl⟩ : a=b ∧ x=y ∧ t=u :=
    ⟨Fin.ext hh.1, Fin.ext hh.2.1, Fin.ext hh.2.2⟩
  rfl

theorem delPrismaSobre {d : ℕ → ℕ} (hl : 0 < l) (hd : ∀ h, d h ≤ l*h)
    {h a x : ℕ} {y : TripleI n} (ha : a+l*h < n) (hx : x+l*h < n)
    (he : enlazaI l d y h a x) :
    ∃ z : PrismaI l n, delPrisma d hd z = y := by
  have hm := Nat.le_mul_of_pos_left h hl
  let j : Fin n := ⟨h, by omega⟩
  let b : Fin (n-l*j.val) := ⟨a, by change a < n-l*h; omega⟩
  let w : Fin (n-l*j.val) := ⟨x, by change x < n-l*h; omega⟩
  rcases he with ⟨h₁,h₂,h₃⟩ | ⟨hp,h₁,h₂,h₃⟩
  · refine ⟨⟨j,b,w,⟨0,by unfold sentidoI; split <;> decide⟩⟩,?_⟩
    simp only [delPrisma,if_pos rfl]
    exact Prod.ext (Fin.ext h₁.symm) (Prod.ext (Fin.ext h₂.symm) (Fin.ext h₃.symm))
  · refine ⟨⟨j,b,w,⟨1,by simp [sentidoI,j,hp.ne']⟩⟩,?_⟩
    simp only [delPrisma,if_neg (by decide : ¬ (1:ℕ) = 0)]
    exact Prod.ext (Fin.ext h₁.symm) (Prod.ext (Fin.ext h₂.symm) (Fin.ext h₃.symm))


theorem prismaIndices {d : ℕ → ℕ} (hl : 0 < l) (hd : ∀ h, d h ≤ l*h)
    (S : Finset (TripleI n)) (f : ℕ → ℕ → ℕ → ℝ) (g : TripleI n → ℝ) (c : ℝ)
    (hs : ∀ y ∈ S, ∃ h a x, a+l*h < n ∧ x+l*h < n ∧ enlazaI l d y h a x)
    (ht : ∀ y h a x, a+l*h < n → x+l*h < n → enlazaI l d y h a x →
      y ∈ S ∧ g y = f h a x) :
    (∑ y ∈ S, c * g y)/(n:ℝ)^3 = c * bloque l f n := by
  let G := fun z : PrismaI l n => f z.1.val z.2.1.val z.2.2.1.val
  let P := (univ : Finset (Fin n)).sigma (fun h => (univ : Finset (CapaI l n h)))
  have hi (z : PrismaI l n) : delPrisma d hd z ∈ S ∧ g (delPrisma d hd z) = G z := by
    have ha := z.2.1.isLt
    have hx := z.2.2.1.isLt
    exact ht _ z.1 z.2.1 z.2.2.1 (by omega) (by omega) (delPrismaEnlaza hd z)
  have e : ∑ z ∈ P, G z = ∑ y ∈ S, g y := by
    refine sum_bij (fun z _ => delPrisma d hd z) (fun z _ => (hi z).1)
      (fun _ _ _ _ h => delPrismaIny hl hd h) ?_ (fun z _ => (hi z).2.symm)
    intro y hy
    obtain ⟨h,a,x,ha,hx,he⟩ := hs y hy
    obtain ⟨z,hz⟩ := delPrismaSobre hl hd ha hx he
    exact ⟨z,by simp [P],hz⟩
  rw [← mul_sum, ← e, mul_div_assoc]
  unfold bloque
  congr 2
  unfold P
  rw [sum_sigma]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [G,sum_const,nsmul_eq_mul,sentidoI]

theorem muestraIndice (V : ∀ n, Fin n → Fin n → ℝ) (i j : Fin n) :
    V n i j = muestra V n i.val j.val := by
  simp [muestra]

end
end ReinasLimites
