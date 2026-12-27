import ReinasTransferencias.Wick
import Mathlib.Data.Multiset.Fintype

/-! Contracción sin numeración de las patas. Cada ocurrencia de una
etiqueta repetida aporta un sumando distinto en la apertura. -/
namespace ReinasContraccion.Cruda
open Finset ReinasCatalogo ReinasCatalogo.Masa ReinasTransferencias
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2100

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

def primera (u : Multiset (Lado k)) (h : 0 < u.card) : Lado k :=
  Classical.choose (Multiset.card_pos_iff_exists_mem.mp h)

theorem pertenece (u : Multiset (Lado k)) (h : 0 < u.card) : primera u h ∈ u :=
  Classical.choose_spec (Multiset.card_pos_iff_exists_mem.mp h)

def paso (P : Multiset (Lado k) → ℂ) (i : Lado k) (u : Multiset (Lado k)) : ℂ :=
  ((u.erase i).map fun t => Canonico.axial Y i t * P ((u.erase i).erase t)).sum

def W : ℕ → Multiset (Lado k) → ℂ
  | 0, u => if u = 0 then 1 else 0
  | j+1, u => if h : u.card = 2*(j+1) then
      paso Y (fun v => W j v) (primera u (by omega)) u
    else 0

theorem cero (j : ℕ) (u : Multiset (Lado k)) (h : u.card ≠ 2*j) : W Y j u = 0 := by
  cases j with
  | zero =>
    have hu : u ≠ 0 := by intro e; simp [e] at h
    rw [W,if_neg hu]
  | succ j => rw [W,dif_neg h]

theorem base (u : Multiset (Lado k)) : W Y 0 u = if u = 0 then 1 else 0 := by
  rw [W]

theorem borra {d : ℕ} (f : Fin d → Lado k) (s : Finset (Fin d)) {i : Fin d} (hi : i ∈ s) :
    (s.val.map f).erase (f i) = (s.erase i).val.map f := by
  rw [erase_val,Multiset.map_erase_of_mem f s.val hi]

theorem simetria (i j : Lado k) : Canonico.axial Y i j = Canonico.axial Y j i := by
  cases i <;> cases j <;> rfl

theorem pasoEn (j : ℕ) {d : ℕ} (f : Fin d → Lado k)
    (ih : ∀ s : Finset (Fin d), s.card = 2*j →
      W Y j (s.val.map f) = Piernas.wick (fun a b => Canonico.axial Y (f a) (f b)) j s)
    (s : Finset (Fin d)) (hs : s.card = 2*(j+1)) (i : Fin d) (hi : i ∈ s) :
    paso Y (W Y j) (f i) (s.val.map f) =
      Piernas.wick (fun a b => Canonico.axial Y (f a) (f b)) (j+1) s := by
  have hk : ∀ a b, Canonico.axial Y (f a) (f b) = Canonico.axial Y (f b) (f a) :=
    fun a b => simetria Y _ _
  rw [Wick.apertura (K := fun a b => Canonico.axial Y (f a) (f b)) hk j s hs i hi,
    Wick.abre,paso,borra f s hi,Multiset.map_map,← Finset.sum_eq_multiset_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [Function.comp_apply,borra f (s.erase i) ht]
  rw [ih]
  rw [card_erase_of_mem ht,card_erase_of_mem hi,hs]
  omega

theorem lee (j : ℕ) {d : ℕ} (f : Fin d → Lado k) (s : Finset (Fin d)) (hs : s.card = 2*j) :
    W Y j (s.val.map f) = Piernas.wick (fun a b => Canonico.axial Y (f a) (f b)) j s := by
  induction j generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he,W,Piernas.wick]
  | succ j ih =>
    have hm : (s.val.map f).card = 2*(j+1) := (Multiset.card_map _ _).trans hs
    have hp : 0 < (s.val.map f).card := by omega
    obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp (pertenece (s.val.map f) hp)
    rw [W,dif_pos hm,← he]
    exact pasoEn Y j f ih s hs i hi

/-- El tipo de ocurrencias permite numerar patas con repeticiones.
La proyección olvida los índices auxiliares y conserva la multiplicidad. -/
theorem representa (u : Multiset (Lado k)) :
    ∃ (d : ℕ) (f : Fin d → Lado k), univ.val.map f = u := by
  let e := (Fintype.equivFin ↥u).symm
  refine ⟨Fintype.card ↥u,(fun t : ↥u => (t : Lado k)) ∘ e.toEmbedding,?_⟩
  rw [← Multiset.map_map,← Finset.map_val,Finset.map_univ_equiv,Multiset.map_univ_coe]

theorem apertura (j : ℕ) (u : Multiset (Lado k)) (hu : u.card = 2*(j+1))
    (i : Lado k) (hi : i ∈ u) :
    W Y (j+1) u = paso Y (W Y j) i u := by
  obtain ⟨d,f,hf⟩ := representa u
  rw [← hf] at hu hi ⊢
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hi
  rw [Multiset.card_map] at hu
  have hs : (univ : Finset (Fin d)).card = 2*(j+1) := hu
  rw [lee Y (j+1) f _ hs, pasoEn Y j f (lee Y j f) _ hs a ha]

theorem abre (j : ℕ) (i : Lado k) (u : Multiset (Lado k)) :
    W Y (j+1) (i ::ₘ u) =
      (u.map fun t => Canonico.axial Y i t * W Y j (u.erase t)).sum := by
  by_cases h : (i ::ₘ u).card = 2*(j+1)
  · rw [apertura Y j _ h i (Multiset.mem_cons_self _ _),paso,Multiset.erase_cons_head]
  rw [cero Y _ _ h]
  symm
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hx
  have hn : (u.erase t).card ≠ 2*j := by
    rw [Multiset.card_cons] at h
    have he := Multiset.card_erase_add_one ht
    omega
  rw [cero Y _ _ hn,mul_zero]

end
end ReinasContraccion.Cruda
