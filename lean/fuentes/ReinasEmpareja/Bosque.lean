import ReinasEmpareja.Oblicuas

/-! Mayorante de las componentes conexas por exploración de la frontera.
No se necesita enumerar árboles generadores. -/
namespace ReinasEmpareja.Bosque
open Finset ReinasInserta
open Oblicuas (legal toca)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {κ : Type} {D : κ → κ → Prop} {A I S : Finset κ} {i j : κ} {q d : ℝ}

/-- Toda parte no vacía de S recibe una arista desde las raíces o el resto de S. -/
def llega (D : κ → κ → Prop) (I S : Finset κ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ a ∈ I ∪ (S \ T), ∃ b ∈ T, D a b

def borde (D : κ → κ → Prop) (I A : Finset κ) :=
  A.filter fun j => ∃ i ∈ I, D i j

def rama (D : κ → κ → Prop) (q : ℝ) (I S : Finset κ) :=
  if llega D I S then q^S.card else 0

def suma (D : κ → κ → Prop) (q : ℝ) (I A : Finset κ) :=
  ∑ S ∈ A.powerset, rama D q I S

theorem paso (h : llega D I (insert i S)) : llega D (insert i I) S := by
  intro T ht hT
  obtain ⟨a,ha,b,hb,hd⟩ := h T (ht.trans (subset_insert _ _)) hT
  refine ⟨a,?_,b,hb,hd⟩
  rcases mem_union.mp ha with ha|ha
  · exact mem_union_left _ (mem_insert_of_mem ha)
  obtain ⟨ha,hx⟩ := mem_sdiff.mp ha
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_union_left _ (mem_insert_self _ _)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hx⟩)

theorem corta (hq : 0 ≤ q) (hi : i ∉ A) :
    suma D q I (insert i A) ≤ suma D q I A + q * suma D q (insert i I) A := by
  rw [suma,sum_powerset_insert hi,suma,suma,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun S ht => ?_)
  have hn : i ∉ S := fun h => hi (mem_powerset.mp ht h)
  by_cases h : llega D I (insert i S)
  · simp only [rama,if_pos h,if_pos (paso h),card_insert_of_not_mem hn,pow_succ',le_refl]
  · rw [rama,if_neg h]
    exact mul_nonneg hq (by unfold rama; split <;> positivity)

theorem sinBorde (he : borde D I A = ∅) (q : ℝ) : suma D q I A = 1 := by
  rw [suma,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [rama,llega]
  intro S hS hs
  have hn : ¬llega D I S := by
    intro h
    obtain ⟨a,ha,b,hb,hd⟩ := h S (Subset.refl _) (nonempty_iff_ne_empty.mpr hs)
    have ha' : a ∈ I := by simpa using ha
    have h' : b ∈ borde D I A := mem_filter.mpr ⟨mem_powerset.mp hS hb,a,ha',hd⟩
    exact not_mem_empty b (he ▸ h')
  exact if_neg hn

theorem fronteras (D : κ → κ → Prop) (B I : Finset κ) (i : κ) :
    borde D (insert i I) B ⊆ borde D I B ∪ toca D i B := by
  intro a ha
  obtain ⟨haB,j,hj,hd⟩ := mem_filter.mp ha
  rcases mem_insert.mp hj with rfl|hj
  · exact mem_union_right _ (mem_filter.mpr ⟨haB,hd⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨haB,j,hj,hd⟩)

/-- Se elige un candidato de la frontera. Si se ocupa, el coste de
explorar los nuevos candidatos es a lo sumo dos. -/
theorem domina (hq : 0 ≤ q)
    (hc : ∀ i ∈ A, (1+2*q)^(toca D i A).card ≤ 2) (I : Finset κ) :
    suma D q I A ≤ (1+2*q)^(borde D I A).card := by
  induction' A using Finset.strongInductionOn with A ih generalizing I
  rcases (borde D I A).eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [sinBorde he,he,card_empty,pow_zero]
  let B := A.erase i
  let x := 1+2*q
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' : 0 ≤ x := zero_le_one.trans hx
  obtain ⟨hiA,hv⟩ := mem_filter.mp hi
  have hb : B ⊆ A := erase_subset i A
  have hiB : i ∉ B := not_mem_erase _ _
  have hcap (j) (hj : j ∈ A) : x^(toca D j B).card ≤ 2 := by
    have h : toca D j B ⊆ toca D j A := fun _ ht =>
      mem_filter.mpr ⟨hb (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    exact (pow_le_pow_right₀ hx (card_le_card h)).trans (hc j hj)
  have h0 (W : Finset κ) : suma D q W B ≤ x^(borde D W B).card := by
    apply ih B (erase_ssubset hiA)
    exact fun j hj => hcap j (hb hj)
  have hs : insert i B = A := insert_erase hiA
  have hs' : borde D I (insert i B) = insert i (borde D I B) := by
    simp [borde,filter_insert,hv]
  have eh : (borde D I A).card = (borde D I B).card + 1 := by
    have hin : i ∉ borde D I B := fun h => hiB (mem_filter.mp h).1
    rw [← hs,hs',card_insert_of_not_mem hin]
  have hu : (borde D (insert i I) B).card ≤ (borde D I B).card + (toca D i B).card :=
    (card_le_card (fronteras D B I i)).trans (card_union_le _ _)
  have he : suma D q (insert i I) B ≤ x^(borde D I B).card * 2 := by
    refine ((h0 (insert i I)).trans (pow_le_pow_right₀ hx hu)).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hcap i hiA) (pow_nonneg hx' _)
  rw [eh,pow_succ]
  conv_lhs => rw [← hs]
  exact ((corta hq hiB).trans (add_le_add (h0 I) (mul_le_mul_of_nonneg_left he hq))).trans
    (by unfold x; exact le_of_eq (by ring))

def conexa (D : κ → κ → Prop) (U : Finset κ) : Prop :=
  ∀ T ⊆ U, T.Nonempty → T ≠ U → ∃ a ∈ U \ T, ∃ b ∈ T, D a b

theorem desdeRaiz (hi : i ∉ S) (hc : conexa D (insert i S)) : llega D {i} S := by
  intro T ht hn
  have hx : T ≠ insert i S := fun h => hi (ht (h.symm ▸ mem_insert_self i S))
  obtain ⟨a,ha,b,hb,hd⟩ := hc T (ht.trans (subset_insert _ _)) hn hx
  refine ⟨a,?_,b,hb,hd⟩
  obtain ⟨ha,hj⟩ := mem_sdiff.mp ha
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_union_left _ (mem_singleton_self _)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hj⟩)

def piezas (D : κ → κ → Prop) (A : Finset κ) :=
  A.powerset.filter fun U => 2 ≤ U.card ∧ conexa D U

theorem crece (hq : 0 ≤ q) {l : ℕ} (he : Real.exp ((l:ℝ)*(2*q)) ≤ 2) :
    (1+2*q)^l - 1 ≤ (l:ℝ)*(4*q) := by
  let x := (l:ℝ)*(2*q)
  have et : (1+2*q)^l ≤ Real.exp x := by
    unfold x
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  have h0 : 0 ≤ x := by unfold x; positivity
  have eh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at eh
  have hf := mul_le_mul_of_nonneg_left he h0
  change x * Real.exp x ≤ _ at hf
  rw [show (l:ℝ)*(4*q) = 2*x by unfold x;ring]
  linarith

theorem raiz (hq : 0 ≤ q)
    (hc : ∀ i ∈ A, Real.exp (((toca D i A).card:ℝ)*(2*q)) ≤ 2)
    (hi : i ∈ A) :
    ∑ U ∈ (piezas D A).filter (fun U => i ∈ U), q^U.card ≤
      4*((toca D i A).card:ℝ)*q^2 := by
  let B := A.erase i
  have hiB : i ∉ B := not_mem_erase _ _
  have hb : B ⊆ A := erase_subset _ _
  have c (j) (hj : j ∈ B) : (1+2*q)^(toca D j B).card ≤ 2 := by
    have he : toca D j B ⊆ toca D j A := fun _ ht =>
      mem_filter.mpr ⟨hb (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    refine le_trans (pow_le_pow_right₀ (show 1 ≤ 1+2*q by linarith) (card_le_card he)) ?_
    apply le_trans _ (hc j (hb hj))
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact Real.add_one_le_exp _) _
  have he : borde D {i} B ⊆ toca D i A := by
    intro j hj
    obtain ⟨ht,a,ha,hd⟩ := mem_filter.mp hj
    rw [mem_singleton] at ha
    exact mem_filter.mpr ⟨hb ht,ha ▸ hd⟩
  have hh := (domina hq c {i}).trans
    (pow_le_pow_right₀ (show 1 ≤ 1+2*q by linarith) (card_le_card he))
  let F := (piezas D A).filter (fun U => i ∈ U)
  have hm : F.image (fun U => U.erase i) ⊆ B.powerset.erase ∅ := by
    intro T ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hiU⟩ := mem_filter.mp hu
    obtain ⟨ha,hb',_⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_,mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp ha))⟩
    intro hv
    have eh := card_erase_of_mem hiU
    rw [hv,card_empty] at eh
    omega
  have hi' : Set.InjOn (fun U => U.erase i) (↑F : Set (Finset κ)) := by
    intro U hu V hv h
    have h' := congrArg (insert i) h
    dsimp only at h'
    rwa [insert_erase (mem_filter.mp (show U ∈ F from hu)).2,
      insert_erase (mem_filter.mp (show V ∈ F from hv)).2] at h'
  calc
    _ = q * ∑ T ∈ F.image (fun U => U.erase i), rama D q {i} T := by
      rw [sum_image hi',mul_sum]
      refine sum_congr rfl fun U hu => ?_
      obtain ⟨hx,hiU⟩ := mem_filter.mp hu
      have hy : conexa D (insert i (U.erase i)) := by
        rw [insert_erase hiU];exact (mem_filter.mp hx).2.2
      rw [rama,if_pos (desdeRaiz (not_mem_erase _ _) hy),← pow_succ']
      rw [card_erase_of_mem hiU,Nat.sub_add_cancel (card_pos.mpr ⟨i,hiU⟩)]
    _ ≤ q * ∑ T ∈ B.powerset.erase ∅, rama D q {i} T :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hm (by
        intro a _ _
        unfold rama
        split <;> positivity)) hq
    _ = q * (suma D q {i} B - 1) := by
      rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset B)),suma]
      simp [rama,llega]
    _ ≤ q * (((toca D i A).card:ℝ)*(4*q)) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub hh le_rfl).trans (crece hq (hc i hi))) hq
    _ = _ := by ring

end
end ReinasEmpareja.Bosque
