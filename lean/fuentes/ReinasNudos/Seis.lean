import ReinasCatalogo

/-! La contribución cúbica de dos etiquetas vivas. -/
namespace ReinasNudos.Seis
open Finset ReinasCatalogo.Masa ReinasCatalogo.Piernas ReinasCatalogo.Canonico
open ReinasComponentes.Llegada
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 3600

def dos : Composition 6 := ⟨[3,3],by simp,rfl⟩

theorem unica : grados 3 2 = {dos} := by
  ext c
  rw [grados,mem_filter,mem_singleton]
  constructor
  · rintro ⟨_,hl,h⟩
    obtain ⟨L,hp,hs⟩ := c
    change L.length = 2 at hl
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    have ha : 3 ≤ a := h ⟨0,show 0 < 2 by decide⟩
    have hb : 3 ≤ b := h ⟨1,show 1 < 2 by decide⟩
    simp only [List.sum_cons,List.sum_nil] at hs
    obtain ⟨rfl,rfl⟩ : a = 3 ∧ b = 3 := by omega
    rfl
  · rintro rfl
    refine ⟨mem_univ _,rfl,?_⟩
    change ∀ i : Fin 2, 3 ≤ dos.blocksFun i
    intro i
    fin_cases i <;> exact le_rfl

def primera (i : Fin 6) : Fin 2 := if i.val < 3 then 0 else 1

theorem indice (i : Fin 6) : dos.index i = primera i := by
  have h₁ := dos.sizeUpTo_index_le i
  have h₂ := dos.lt_sizeUpTo_index_succ i
  generalize dos.index i = j at h₁ h₂ ⊢
  have h : j = (0:Fin 2) ∨ j = (1:Fin 2) := (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) j
  rcases h with rfl|rfl
  · change i.val < 3 at h₂
    exact (if_pos h₂).symm
  · change 3 ≤ i.val at h₁
    exact (if_neg (not_lt.mpr h₁)).symm

def cruces : ℕ → Finset (Fin 6) → ℕ
  | 0,_ => 1
  | n+1,u =>
    if h : u.Nonempty then
      let i := u.min' h
      ∑ j ∈ u.erase i, if primera i = primera j then 0 else cruces n ((u.erase i).erase j)
    else 0

theorem cuenta : cruces 3 univ = 6 := by decide

theorem coloracion (a : ℂ) (p : ℕ) (u : Finset (Fin 6)) :
    wick (fun i j => if primera i = primera j then 0 else a) p u = (cruces p u:ℂ) * a^p := by
  induction p generalizing u with
  | zero => simp [wick,cruces]
  | succ p ih =>
    by_cases hu : u.Nonempty
    · simp only [wick,cruces,dif_pos hu,Nat.cast_sum,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      split <;> simp [ih,pow_succ]
      ring
    · simp [wick,cruces,hu]

variable {ι : Type} [Fintype ι] (A : ι → ι → ℂ)
omit [Fintype ι] in
theorem producto (h₀ : ∀ i, A i i = 0) (hs : ∀ i j, A i j = A j i) (f : Fin 2 → ι) :
    wick (fun i j => A (f (dos.index i)) (f (dos.index j))) 3 univ =
      6 * A (f 0) (f 1)^3 := by
  have he : (fun i j => A (f (dos.index i)) (f (dos.index j))) =
      fun i j => if primera i = primera j then 0 else A (f 0) (f 1) := by
    funext i j
    rw [indice,indice]
    generalize primera i = u
    generalize primera j = v
    fin_cases u <;> fin_cases v <;> simp [h₀,hs (f 1) (f 0)]
  rw [he,coloracion,cuenta]
  norm_num

omit [Fintype ι] in
theorem vert (f : Fin 2 → ι) : vertice (fun _ => (1:ℂ)) dos f = 1/9 := by
  change (∏ i : Fin 2, (1:ℂ) * algebraMap ℂ ℂ (coef (dos.blocksFun i))) = 1/9
  rw [Fin.prod_univ_two]
  change (1:ℂ) * algebraMap ℂ ℂ (coef 3) * (1 * algebraMap ℂ ℂ (coef 3)) = 1/9
  norm_num [coef]

theorem quitar (h₀ : ∀ i, A i i = 0) :
    (∑ f ∈ etiquetas ι 2, A (f 0) (f 1)^3) = ∑ i, ∑ j, A i j ^ 3 := by
  let pares : Finset (ι × ι) := univ.filter (fun x => x.1 ≠ x.2)
  have h : (∑ x ∈ pares, A x.1 x.2 ^ 3) = ∑ i, ∑ j, A i j ^ 3 := by
    unfold pares
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases he : i = j
    · subst j; simp [h₀]
    · simp [he]
  rw [←h]
  refine sum_bij (fun f _ => (f 0,f 1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.ne (by decide : (0:Fin 2) ≠ 1)⟩
  · intro f _ g _ eq
    have hz := Prod.mk.inj eq
    funext i
    fin_cases i
    · exact hz.1
    · exact hz.2
  · rintro ⟨i,j⟩ h
    have hn : i ≠ j := (mem_filter.mp h).2
    refine ⟨![i,j],mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro u v
    fin_cases u <;> fin_cases v <;> simp [hn,hn.symm]

theorem pareja (h₀ : ∀ i, A i i = 0) (hs : ∀ i j, A i j = A j i) :
    V (fun _ => (1:ℂ)) A 1 2 = (1/3:ℂ) * ∑ i, ∑ j, A i j ^ 3 := by
  unfold V
  rw [unica,sum_singleton]
  unfold junta
  change _ * (∑ f ∈ etiquetas ι 2, vertice (fun _ => (1:ℂ)) dos f *
    wick (fun i j => A (f (dos.index i)) (f (dos.index j))) 3 univ) = _
  simp_rw [vert,producto A h₀ hs]
  rw [←mul_sum,←mul_sum,quitar A h₀]
  norm_num [Nat.factorial]
  ring

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

theorem principal :
    V (fun _ => (1:ℂ)) (axial Y) 1 2 =
      (2/3:ℂ) * ∑ x : Fin k × Fin k, (centrada Y x:ℂ)^3 := by
  have hs : ∀ i j, axial Y i j = axial Y j i := by
    rintro (i|i) (j|j) <;> rfl
  rw [pareja _ (nula Y) hs,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,axial,Matrix.of_apply,zero_pow (by decide : 3 ≠ 0),
    sum_const_zero,add_zero,zero_add]
  rw [sum_comm (f:=fun i j => (centrada Y (j,i) : ℂ)^3)]
  ring

end
end ReinasNudos.Seis
