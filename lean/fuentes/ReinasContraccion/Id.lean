import ReinasContraccion.Cruda
import ReinasContraccion.Pares
import ReinasContraccion.Vacio

/-! Integración algebraica de la forma cuadrática. La igualdad de los dos
vacíos procede de sus trazas en el mismo grado, una vez construida la
igualdad para toda configuración no vacía de ese grado. -/
namespace ReinasContraccion.Id
open Finset ReinasTransferencias ReinasCatalogo ReinasCatalogo.Masa ReinasNudos
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
variable {k d : ℕ} (Y : Fin k → Fin k → ℝ)

def H (j p : ℕ) (u : Multiset (Lado k)) := Pares.V (Cruda.W Y) j p u

def Coinciden (j : ℕ) : Prop :=
  ∀ {d : ℕ} (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)), s.card = 2*p →
    Wick.cuenta Y (Wick.escalar Y) j f p s = H Y j p (s.val.map f)

theorem actualiza (f : Fin d → Lado k) (s : Finset (Fin d)) (i : Fin d)
    (hi : i ∈ s) (t : Lado k) :
    s.val.map (Function.update f i t) = t ::ₘ (s.erase i).val.map f := by
  have e : ∀ a ∈ (s.erase i).val, Function.update f i t a = f a := by
    intro a ha
    exact Function.update_of_ne (mem_erase.mp ha).1 _ _
  have eq : s.val = i ::ₘ (s.erase i).val := by
    rw [erase_val,Multiset.cons_erase hi]
  rw [eq,Multiset.map_cons,Function.update_self,Multiset.map_congr rfl e]

theorem apertura (j p : ℕ) (f : Fin d → Lado k) (s : Finset (Fin d))
    (hs : s.card = 2*(p+1)) (i : Fin d) (hi : i ∈ s) :
    H Y (j+1) (p+1) (s.val.map f) =
    (∑ t ∈ s.erase i, Canonico.axial Y (f i) (f t) *
        H Y j p (((s.erase i).erase t).val.map f)) -
    ∑ t, Canonico.axial Y (f i) t *
        H Y j (p+1) (s.val.map (Function.update f i t)) := by
  have eq : s.val.map f = f i ::ₘ (s.erase i).val.map f := by
    rw [← Cruda.borra f s hi]
    exact (Multiset.cons_erase (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)).symm
  have hcard : ((s.erase i).val.map f).card = 2*p+1 := by
    rw [Multiset.card_map, ← Finset.card_def, card_erase_of_mem hi,hs]
    omega
  rw [eq,H,Pares.paso (Cruda.W Y) (Canonico.axial Y) (Cruda.abre Y)
       (Cruda.cero Y) j p (f i) _ hcard]
  unfold Pares.deriva Pares.sustituye
  rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    simp only [Function.comp_apply,Cruda.borra f (s.erase i) ht,H]
  · refine sum_congr rfl fun t _ => ?_
    simp only [actualiza f s i hi t,H]

theorem positivo (j : ℕ) (ih : Coinciden Y j)
    (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d)) (hs : s.card = 2*(p+1)) :
    Wick.cuenta Y (Wick.escalar Y) (j+1) f (p+1) s =
      H Y (j+1) (p+1) (s.val.map f) := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' hn
  have hi : i ∈ s := min'_mem _ _
  rw [apertura Y j p f s hs i hi, Wick.cuenta, dif_pos hn]
  refine congrArg₂ (· - ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun t _ => ?_)
  · have ht : ((s.erase i).erase a).card = 2*p := by
      rw [card_erase_of_mem ha,card_erase_of_mem hi,hs]
      omega
    rw [ih f p _ ht]
  · rw [ih _ _ _ hs]

theorem gradoCero : Coinciden Y 0 := by
  intro d f p s hs
  cases p with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he,Wick.cuenta,Wick.escalar,Wick.tabla,H,Pares.V,Pares.c,Pares.suma,Cruda.base]
  | succ p =>
    have hz : (s.val.map f).card ≠ 2*0 := by
      rw [Multiset.card_map,← Finset.card_def]; omega
    simp [Wick.cuenta,H,Pares.V,Pares.suma,Cruda.cero Y _ _ hz]

theorem vacio (j : ℕ) (ih : Coinciden Y j) :
    Wick.escalar Y (j+1) = H Y (j+1) 0 0 := by
  apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j : ((j+1:ℕ):ℂ) ≠ 0)
  rw [Vacio.traza,H,Pares.vacio]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [positivo Y j ih _ 0 _ (by simp)]
  have he : (univ : Finset (Fin 2)) = {0,1} := by decide
  rw [he,Finset.insert_val_of_not_mem (by decide : (0:Fin 2) ∉ ({1}:Finset (Fin 2)))]
  simp [H]

theorem completa (j : ℕ) : Coinciden Y j := by
  induction j with
  | zero => exact gradoCero Y
  | succ j ih =>
    intro d f p s hs
    cases p with
    | zero =>
      have h : s = ∅ := card_eq_zero.mp (by omega)
      rw [Wick.cuenta,h]
      simpa using vacio Y j ih
    | succ p => exact positivo Y j ih f p s hs

theorem integral (j : ℕ) (f : Fin d → Lado k) (p : ℕ) (s : Finset (Fin d))
    (hs : s.card = 2*p) :
    Lectura.lee j (Wick.momento Y f p s) = H Y j p (s.val.map f) := by
  rw [Wick.algoritmo Y j f p s hs, Wick.identidad, completa Y j f p s hs]

theorem vacioTodos (j : ℕ) : Wick.escalar Y j = H Y j 0 0 := by
  cases j with
  | zero => simp [Wick.escalar,Wick.tabla,H,Pares.V,Pares.c,Pares.suma,Cruda.base]
  | succ j => exact vacio Y j (completa Y j)

end
end ReinasContraccion.Id

