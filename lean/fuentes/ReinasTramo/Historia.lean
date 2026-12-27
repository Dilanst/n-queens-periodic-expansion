import ReinasTramo.Inventario
namespace ReinasTramo
open Finset ReinasTrayecto ReinasMascara ReinasExistencia ReinasFila.Fisico
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {n M s : ℕ} {L : Finset ℕ}

structure Cub (n : ℕ) (L : Finset ℕ) (M s : ℕ) where
  F : Finset (Finset (Ind n L))
  pos : 0 < M
  largo : ∀ X ∈ F, X.card = M
  celdas : ∀ X ∈ F, (X.filter fun e => (inc n L e).card = 4).card = s
  uno : ∀ X ∈ F, ∀ j, (X.filter fun e => j ∈ inc n L e).card = 1

namespace Cub
variable (c : Cub n L M s)
abbrev Hist := ↥c.F × Equiv.Perm (Fin M)
def u (X : ↥c.F) : Fin M ≃ ↥X.val :=
  Fintype.equivOfCardEq (by simpa using (c.largo X.val X.property).symm)
def elem (X : ↥c.F) (j : Fin M) : Ind n L := (c.u X j).val
def orden (x : c.Hist) (j : Fin M) := c.elem x.1 (x.2 j)
def ind (i : ℕ) : Fin M := if h : i < M then ⟨i,h⟩ else ⟨0,c.pos⟩
def lee (i : ℕ) (x : c.Hist) := c.orden x (c.ind i)
def suf (i : ℕ) (x : c.Hist) (j : Fin M) := if i ≤ j.val then some (c.orden x j) else none
def numero (x : c.Hist) (i : ℕ) : ℝ := (univ.filter fun y => c.suf i y = c.suf i x).card
def toca (X : ↥c.F) (e : Ind n L) := univ.filter fun j => ¬ Disjoint (inc n L (c.elem X j)) (inc n L e)
def queda (i : ℕ) (x : c.Hist) (e : Ind n L) :=
  c.toca x.1 e ⊆ (univ.filter (fun j : Fin M => j.val < i+1)).image x.2

theorem cuentaIndices (X : ↥c.F) (P : Ind n L → Prop) [DecidablePred P] :
    (univ.filter fun j => P (c.elem X j)).card = (X.val.filter P).card := by
  apply card_bij (fun i _ => c.elem X i)
  · intro i hi
    exact mem_filter.mpr ⟨(c.u X i).property,(mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact (c.u X).injective (Subtype.ext he)
  · intro e he
    obtain ⟨hx,hp⟩ := mem_filter.mp he
    obtain ⟨j,hj⟩ := (c.u X).surjective ⟨e,hx⟩
    have hg : c.elem X j = e := congrArg Subtype.val hj
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hg.symm ▸ hp⟩,hg⟩

theorem imagen (x : c.Hist) :
    univ.image (c.orden x) = x.1.val := by
  ext e
  constructor
  · intro he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact (c.u x.1 (x.2 j)).property
  · intro he
    obtain ⟨j,hj⟩ := (c.u x.1).surjective ⟨e,he⟩
    exact mem_image.mpr ⟨x.2.symm j,mem_univ _,by
      rw [orden,Equiv.apply_symm_apply]
      exact congrArg Subtype.val hj⟩

theorem ordenIny (x : c.Hist) : Function.Injective (c.orden x) := by
  intro i j h
  exact x.2.injective ((c.u x.1).injective (Subtype.ext h))

theorem distingue {x y : c.Hist} (h : c.suf 0 y = c.suf 0 x) : y = x := by
  have he : ∀ j, c.orden y j = c.orden x j := fun j => by
    simpa only [suf,Nat.zero_le,if_true,Option.some.injEq] using congrFun h j
  have hf : y.1 = x.1 := Subtype.ext (by rw [← c.imagen y,← c.imagen x,funext he])
  obtain ⟨X,σ⟩ := x
  obtain ⟨Y,τ⟩ := y
  change Y = X at hf
  subst Y
  have ha : τ = σ := Equiv.ext (fun j => (c.u X).injective (Subtype.ext (he j)))
  rw [ha]

theorem divide {i : ℕ} (hi : i < M) (x y : c.Hist) :
    c.suf i y = c.suf i x ↔ c.suf (i+1) y = c.suf (i+1) x ∧ c.lee i y = c.lee i x := by
  have hh : (c.ind i).val = i := by simp [ind,hi]
  constructor
  · intro h
    constructor
    · funext j
      by_cases hj : i+1 ≤ j.val
      · simpa [suf,hj,show i ≤ j.val by omega] using congrFun h j
      · simp [suf,hj]
    · simpa [lee,suf,hh] using congrFun h (c.ind i)
  · rintro ⟨h,h'⟩
    funext j
    by_cases hj : i = j.val
    · have e : j = c.ind i := Fin.ext (hj.symm.trans hh.symm)
      rw [e]
      simp [suf,hh,show c.orden y (c.ind i) = c.orden x (c.ind i) from h']
    · have ht : (i ≤ j.val) = (i+1 ≤ j.val) := propext (by omega)
      simpa only [suf,ht] using congrFun h j

theorem siguiente (i : ℕ) (hi : i < M) (x y : c.Hist)
    (h : c.suf (i+1) y = c.suf (i+1) x) : c.queda i x (c.lee i y) := by
  intro b hb
  obtain ⟨j,rfl⟩ := x.2.surjective b
  refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  by_contra! hj
  have he : c.orden y j = c.orden x j := by simpa [suf,hj] using congrFun h j
  have ha : ¬ Disjoint (inc n L (c.orden x j)) (inc n L (c.lee i y)) := (mem_filter.mp hb).2
  rw [← he] at ha
  obtain ⟨l,hj',hi'⟩ := not_disjoint_iff.mp ha
  obtain ⟨e,he'⟩ := card_eq_one.mp (c.uno y.1 y.1.property l)
  have H (k) (hk : l ∈ inc n L (c.orden y k)) : c.orden y k = e := by
    exact mem_singleton.mp (he' ▸ mem_filter.mpr ⟨(c.u y.1 (y.2 k)).property,hk⟩)
  have hji := c.ordenIny y ((H j hj').trans (H (c.ind i) hi').symm)
  have : j.val = i := by rw [hji];simp [ind,hi]
  omega

theorem cubre (x : c.Hist) (j : Fin L.card) :
    ((range M).filter (fun i => j ∈ inc n L (c.lee i x))).card = 1 := by
  rw [← c.uno x.1 x.1.property j]
  apply card_bij (fun i _ => c.lee i x)
  · intro i hi
    exact mem_filter.mpr ⟨(c.u x.1 (x.2 (c.ind i))).property,(mem_filter.mp hi).2⟩
  · intro i hi l hl he
    have hx := congrArg Fin.val (c.ordenIny x he)
    simpa only [ind,dif_pos (mem_range.mp (mem_filter.mp hi).1),dif_pos (mem_range.mp (mem_filter.mp hl).1)] using hx
  · intro e he
    obtain ⟨hx,hj⟩ := mem_filter.mp he
    rw [← c.imagen x] at hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    have h : c.lee l.val x = c.orden x l := by simp [lee,ind,l.isLt]
    exact ⟨l.val,mem_filter.mpr ⟨mem_range.mpr l.isLt,h.symm ▸ hj⟩,h⟩

end Cub
end
end ReinasTramo
