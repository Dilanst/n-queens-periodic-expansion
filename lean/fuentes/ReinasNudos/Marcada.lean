import ReinasCatalogo

/-! Eliminación exacta de un sitio marcado en la matriz centrada. -/
namespace ReinasNudos.Marcada
open ReinasCatalogo.Segundo ReinasExtraccion ReinasComponentes.Llegada Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2800

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

def nivel (k j : ℕ) := (parciales k).filter (fun U => U.card = j)

def caja (U : Finset (Sit k)) := (U.image Prod.fst) ×ˢ (U.image Prod.snd)

def libre (U : Finset (Sit k)) := (U.image Prod.fst)ᶜ ×ˢ (U.image Prod.snd)ᶜ

theorem miembro {U : Finset (Sit k)} {j : ℕ} :
    U ∈ nivel k j ↔ ejesLibres U ∧ U.card = j := by
  simp [nivel,parciales]

theorem pone {x : Sit k} {U : Finset (Sit k)} {j : ℕ} (hx : x ∉ U) :
    insert x U ∈ nivel k (j+1) ↔ U ∈ nivel k j ∧ x ∈ libre U := by
  have hh : x ∉ (↑U : Set (Sit k)) := hx
  rw [miembro,miembro,card_insert_of_not_mem hx]
  simp only [ejesLibres,coe_insert,Set.injOn_insert hh,libre,mem_product,mem_compl,
    ← Finset.coe_image,Finset.mem_coe,Nat.add_right_cancel_iff]
  tauto

theorem agregar (x : Sit k) (j : ℕ) (f : Finset (Sit k) → ℝ) :
    (∑ U ∈ nivel k (j+1) with x ∈ U, f U) =
    ∑ U ∈ nivel k j with x ∈ libre U, f (insert x U) := by
  have hn (U) (h : U ∈ (nivel k j).filter (fun U => x ∈ libre U)) : x ∉ U := by
    intro hx
    exact (mem_compl.mp (mem_product.mp (mem_filter.mp h).2).1) (mem_image_of_mem _ hx)
  symm
  refine sum_bij (fun U _ => insert x U) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro U hU
    exact mem_filter.mpr ⟨(pone (hn U hU)).mpr (mem_filter.mp hU),mem_insert_self _ _⟩
  · intro U hU V hV he
    change insert x U = insert x V at he
    simpa [hn U hU,hn V hV] using congrArg (fun W : Finset (Sit k) => W.erase x) he
  · intro U hU
    obtain ⟨hu,hx⟩ := mem_filter.mp hU
    refine ⟨U.erase x,mem_filter.mpr ((pone (not_mem_erase x U)).mp ?_),insert_erase hx⟩
    rwa [insert_erase hx]

theorem sumaMarcada (j : ℕ) (f : Finset (Sit k) → ℝ) :
    ((j:ℝ)+1) * ∑ U ∈ nivel k (j+1), f U =
    ∑ U ∈ nivel k j, ∑ x ∈ libre U, f (insert x U) := by
  have eq := sum_congr (s₁ := (univ : Finset (Sit k))) rfl (fun x _ => agregar x j f)
  simp only [sum_filter] at eq
  rw [sum_comm] at eq
  have h₁ (U : Finset (Sit k)) (hu : U ∈ nivel k (j+1)) :
      (∑ x : Sit k, if x ∈ U then f U else 0) = ((j:ℝ)+1) * f U := by
    rw [← sum_filter,show (univ.filter (fun x => x ∈ U)) = U by ext; simp,
      sum_const,nsmul_eq_mul,(miembro.mp hu).2]
    norm_num
  rw [sum_congr rfl h₁,← mul_sum] at eq
  rw [eq,sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← sum_filter,show (univ.filter (fun x => x ∈ libre U)) = libre U by ext;simp]

theorem centrado (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) (U : Finset (Sit k)) :
    ∑ x ∈ libre U, centrada Y x = ∑ x ∈ caja U, centrada Y x := by
  let R := U.image Prod.fst
  let C := U.image Prod.snd
  have fila (i : Fin k) : ∑ j ∈ Cᶜ, centrada Y (i,j) = -∑ j ∈ C, centrada Y (i,j) := by
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm,Finset.sum_add_sum_compl]
    simp [centrada,sum_sub_distrib,hf,hk]
  have columna (j : Fin k) : ∑ i ∈ Rᶜ, centrada Y (i,j) = -∑ i ∈ R, centrada Y (i,j) := by
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm,Finset.sum_add_sum_compl]
    simp [centrada,sum_sub_distrib,hc,hk]
  change (∑ x ∈ Rᶜ ×ˢ Cᶜ, centrada Y x) = ∑ x ∈ R ×ˢ C, centrada Y x
  rw [sum_product,sum_product]
  simp_rw [fila]
  rw [sum_neg_distrib,sum_comm (s:=Rᶜ)]
  simp_rw [columna]
  rw [sum_neg_distrib,neg_neg,sum_comm]

theorem recurrencia (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) (j : ℕ) :
    ((j:ℝ)+1) * ∑ U ∈ nivel k (j+1), ∏ x ∈ U, centrada Y x =
    ∑ U ∈ nivel k j, (∏ x ∈ U, centrada Y x) * ∑ x ∈ caja U, centrada Y x := by
  rw [sumaMarcada]
  refine sum_congr rfl fun U _ => ?_
  rw [← centrado Y hf hc,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : x ∉ U := fun hm => (mem_compl.mp (mem_product.mp hx).1) (mem_image_of_mem _ hm)
  rw [prod_insert he,mul_comm]

def triples (k : ℕ) := nivel k 3

theorem dosMarcadas (f : Finset (Sit k) → ℝ) :
    2 * ∑ U ∈ nivel k 2, f U = ∑ x : Sit k, ∑ y ∈ fuera x, f {x,y} := by
  have h := sumaMarcada (k:=k) 1 f
  have he : nivel k 1 = (univ : Finset (Sit k)).image (fun x => ({x}:Finset _)) := by
    ext U
    rw [miembro]
    constructor
    · rintro ⟨_,hc⟩
      obtain ⟨x,rfl⟩ := card_eq_one.mp hc
      exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
    · rintro hm
      obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      simp [ejesLibres]
  have hi : Function.Injective (fun z : Sit k => ({z}:Finset _)) :=
    fun _ _ hh => Finset.singleton_injective hh
  norm_num at h
  rw [h,he,sum_image hi.injOn]
  refine sum_congr rfl fun x _ => ?_
  have hl : libre {x} = fuera x := by ext y; simp [libre,fuera]
  rw [hl]
  exact sum_congr rfl fun y _ => congrArg f (pair_comm y x)

def doble (F : Sit k → Sit k → ℝ) :=
  ∑ x : Sit k, ∑ y ∈ fuera x, F x y

theorem vuelta (F : Sit k → Sit k → ℝ) :
    doble F = doble (fun x y => F y x) := by
  unfold doble fuera
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [ne_comm]

theorem rectangulo (x y : Sit k) (hy : y ∈ fuera x) :
    ∑ z ∈ caja {x,y}, centrada Y z =
    centrada Y x + centrada Y (x.1,y.2) + (centrada Y (y.1,x.2) + centrada Y y) := by
  obtain ⟨hr,hc⟩ := (mem_filter.mp hy).2
  simp only [caja,image_insert,image_singleton,sum_product,sum_pair hr.symm,sum_pair hc.symm,
    Prod.mk.eta]

theorem cruza (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) :
    doble (fun x y => centrada Y x * centrada Y y * centrada Y (x.1,y.2)) =
      ∑ x : Sit k, centrada Y x ^ 3 := by
  unfold doble
  have col (i j : Fin k) : ∑ t ∈ univ.erase i, centrada Y (t,j) = -centrada Y (i,j) := by
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    rw [sum_erase_eq_sub (mem_univ i)]
    simp [centrada,sum_sub_distrib,hc,hk]
  have fila (i j : Fin k) : ∑ t ∈ univ.erase j, centrada Y (i,t) = -centrada Y (i,j) := by
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    rw [sum_erase_eq_sub (mem_univ j)]
    simp [centrada,sum_sub_distrib,hf,hk]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hh (t : Fin k) :
      (∑ y ∈ fuera (i,t), centrada Y (i,t) * centrada Y y * centrada Y (i,y.2)) =
      ∑ j, if t ≠ j then -(centrada Y (i,t) * centrada Y (i,j)^2) else 0 := by
    have he : fuera (i,t) = (univ.erase i) ×ˢ (univ.erase t) := by ext y; simp [fuera]
    rw [he,sum_product,sum_comm,←sum_filter,show univ.filter (fun j => t ≠ j) = univ.erase t by
      ext z; simp [ne_comm]]
    refine sum_congr rfl fun j _ => ?_
    change (∑ x ∈ univ.erase i, centrada Y (i,t) * centrada Y (x,j) * centrada Y (i,j)) = _
    rw [←sum_mul,←mul_sum,col]
    ring
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_filter,show univ.filter (fun t => t ≠ j) = univ.erase j by ext;simp,
    sum_neg_distrib,←sum_mul,fila]
  ring

theorem tres (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) :
    (∑ U ∈ nivel k 3, ∏ x ∈ U, centrada Y x) =
      2/3 * ∑ x : Sit k, centrada Y x ^ 3 := by
  let A (x y : Sit k) := centrada Y x * centrada Y y * centrada Y x
  let D (x y : Sit k) := centrada Y x * centrada Y y * centrada Y (x.1,y.2)
  have ha : doble A = ∑ x : Sit k, centrada Y x ^ 3 := by
    unfold doble A
    refine sum_congr rfl fun x _ => ?_
    rw [←sum_mul,←mul_sum,exterior Y hf hc x]
    ring
  have hd : doble D = ∑ x : Sit k, centrada Y x ^ 3 := cruza Y hf hc
  let g (U : Finset (Sit k)) := (∏ z ∈ U, centrada Y z) * ∑ z ∈ caja U, centrada Y z
  have h : (∑ x : Sit k, ∑ y ∈ fuera x, g {x,y}) =
      doble A + doble D + (doble (fun x y => D y x) + doble (fun x y => A y x)) := by
    unfold doble
    simp only [←sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
    have hne : x ≠ y := fun h => (mem_filter.mp hy).2.1 (congrArg Prod.fst h.symm)
    unfold g A D
    rw [prod_pair hne,rectangulo Y x y hy]
    ring
  rw [←vuelta D,←vuelta A,ha,hd] at h
  have h' := (dosMarcadas g).trans h
  have h'' := recurrencia Y hf hc 2
  unfold g at h'
  norm_num at h''
  linarith

end
end ReinasNudos.Marcada
