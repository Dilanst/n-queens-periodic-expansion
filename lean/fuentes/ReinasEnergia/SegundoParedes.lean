import ReinasEnergia.SegundoMeta
import ReinasEnergia.Margenes

namespace ReinasEnergia
open ReinasGanancia ReinasTaylor ReinasOperador Set Finset
noncomputable section
set_option maxHeartbeats 650000
open scoped Classical

private theorem add_le_add_leftR {x y : ℝ} (h : x ≤ y) (z : ℝ) : x + z ≤ y + z :=
  add_le_add h le_rfl

def cortesM (s t : ℝ) : Finset ℝ :=
  (Finset.Icc (-24:ℤ) 24).image fun z : ℤ => ((z:ℝ)/12-t)/s

def paredesM (L : Seccion) : Finset ℝ :=
  (cortesM L.sx L.tx ∪ cortesM L.sy L.ty) ∪
  (cortesM (L.sx-L.sy) (L.tx-L.ty) ∪ cortesM (L.sx+L.sy) (L.tx+L.ty))

theorem numParedesM (L : Seccion) : (paredesM L).card ≤ 196 := by
  have h (s t : ℝ) : (cortesM s t).card ≤ 49 := by
    apply Finset.card_image_le.trans
    decide
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (h _ _) (h _ _)))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (h _ _) (h _ _)))

theorem argLimpioM {u v s t : ℝ} {i j : ℤ} (huv : u ≤ v)
    (hi : -2 ≤ (i:ℝ)) (hj : (j:ℝ) ≤ 2)
    (hg : ∀ x ∈ Icc u v, s*x+t ∈ Icc (i:ℝ) j)
    (hk : ∀ x ∈ cortesM s t, ¬ (u < x ∧ x < v)) :
    ArgumentoLimpio (12^1) u v s t i j := by
  obtain ⟨a,b⟩ := hg u ⟨le_rfl,huv⟩
  obtain ⟨c,d⟩ := hg v ⟨huv,le_rfl⟩
  have cut (z : ℤ) (hz : -24 ≤ (z:ℝ)) (hz' : (z:ℝ) ≤ 24) :
      ¬(u < ((z:ℝ)/12-t)/s ∧ ((z:ℝ)/12-t)/s < v) := by
    apply hk
    exact Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨by exact_mod_cast hz,by exact_mod_cast hz'⟩,rfl⟩
  rcases le_or_gt 0 s with hs|hs
  · refine ⟨s*u+t,s*v+t,a,add_le_add_leftR (mul_le_mul_of_nonneg_left huv hs) _,d,?_,?_⟩
    · intro z
      norm_num
      by_contra! h
      have hpos : 0 < s := hs.lt_of_ne (by intro he; subst s; norm_num at h; linarith [h.1,h.2])
      apply cut z (by linarith [h.1]) (by linarith [h.2])
      exact ⟨(lt_div_iff₀ hpos).mpr (by linarith [h.1]),(div_lt_iff₀ hpos).mpr (by linarith [h.2])⟩
    · intro x hx
      exact ⟨add_le_add_leftR (mul_le_mul_of_nonneg_left hx.1 hs) _,
        add_le_add_leftR (mul_le_mul_of_nonneg_left hx.2 hs) _⟩
  · refine ⟨s*v+t,s*u+t,c,add_le_add_leftR (mul_le_mul_of_nonpos_left huv hs.le) _,b,?_,?_⟩
    · intro z
      norm_num
      by_contra! h
      apply cut z (by linarith [h.1]) (by linarith [h.2])
      exact ⟨(lt_div_iff_of_neg hs).mpr (by linarith [h.2]),(div_lt_iff_of_neg hs).mpr (by linarith [h.1])⟩
    · intro x hx
      exact ⟨add_le_add_leftR (mul_le_mul_of_nonpos_left hx.2 hs.le) _,
        add_le_add_leftR (mul_le_mul_of_nonpos_left hx.1 hs.le) _⟩

theorem limpiaM {u v : ℝ} {L : Seccion} (huv : u ≤ v)
    (hx : ∀ x ∈ Icc u v, L.sx*x + L.tx ∈ Icc (0:ℝ) 1)
    (hy : ∀ x ∈ Icc u v, L.sy*x + L.ty ∈ Icc (0:ℝ) 1)
    (hk : ∀ x ∈ paredesM L, ¬ (u < x ∧ x < v)) :
    SeccionLimpia 1 u v L := by
  simp only [paredesM,Finset.mem_union] at hk
  refine ⟨argLimpioM huv (by norm_num) (by norm_num) (by simpa using hx)
            (fun x h => hk x (.inl (.inl h))),
          argLimpioM huv (by norm_num) (by norm_num) (by simpa using hy)
            (fun x h => hk x (.inl (.inr h))),
          argLimpioM huv (by norm_num) (by norm_num) ?_
            (fun x h => hk x (.inr (.inl h))),
          argLimpioM huv (by norm_num) (by norm_num) ?_
            (fun x h => hk x (.inr (.inr h)))⟩
  · intro x h
    norm_num
    constructor <;> linarith only [(hx x h).1,(hx x h).2,(hy x h).1,(hy x h).2]
  · intro x h
    norm_num
    constructor <;> linarith only [(hx x h).1,(hx x h).2,(hy x h).1,(hy x h).2]

/-- Los dos términos con la primera derivada se cancelan antes de
estimar los restos. Basta la derivada Lipschitz de la rama cerrada. -/
theorem medioSuaveM {u v m C : ℝ} {F f : ℝ → ℝ}
    (hu : u ≤ m) (hv : m ≤ v) (hm : m = (u+v)/2)
    (hf : Deriva u v F f) (hs : Suave u v 1 C f) :
    |(v-u)*f m - (F v-F u)| ≤ C*(v-u)^3 := by
  obtain ⟨hc,g,dg,hl⟩ := hs
  let G : Campos := fun k => if k = 0 then F else if k = 1 then f else g
  have reg : Regular 1 u v C G := by
    refine ⟨hc.1,?_,hl.2.2⟩
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact hf
    · exact dg
  have ht := taylor reg 0 2 rfl u v le_rfl (hu.trans hv) le_rfl
  have hm' := taylor reg 1 1 rfl u m le_rfl hu hv
  norm_num [poli,mon,Finset.sum_range_succ,Nat.factorial,G] at ht hm'
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hm').2 (sub_nonneg.mpr (hu.trans hv))
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hm').1 (sub_nonneg.mpr (hu.trans hv))
  have h₃ := abs_le.mp ht
  have h₄ : 0 ≤ C*(v-u)^3 := mul_nonneg hc.1 (pow_nonneg (sub_nonneg.mpr (hu.trans hv)) _)
  subst m
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃.1,h₃.2,h₄]

def dentroCeldaM (n : ℕ) (x : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => (j.val:ℝ)/n < x ∧ x < ((j.val:ℝ)+1)/n

def tocadasM (n : ℕ) (L : Seccion) : Finset (Fin n) :=
  (paredesM L).biUnion (dentroCeldaM n)

theorem numTocadasM {n : ℕ} (hn : 0 < n) (L : Seccion) : (tocadasM n L).card ≤ 196 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have unitario (x : ℝ) : (dentroCeldaM n x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨c,d⟩ := (Finset.mem_filter.mp hj).2
    have e : i.val < j.val + 1 := by
      exact_mod_cast ((div_lt_div_iff_of_pos_right h).mp (a.trans d))
    have f : j.val < i.val + 1 := by
      exact_mod_cast ((div_lt_div_iff_of_pos_right h).mp (c.trans b))
    exact Fin.ext (by omega)
  exact (Finset.card_biUnion_le_card_mul _ _ 1 (fun x _ => unitario x)).trans
    (by simpa using numParedesM L)

theorem sumaMedioM {n : ℕ} (hn : 0 < n) (T : Finset (Fin n))
    (hc : T.card ≤ 196) (B C : ℝ) (hb : 0 ≤ B)
    (w : Fin n → ℝ)
    (hw : ∀ j, |w j| ≤ C*(1/(n:ℝ))^3 + if j ∈ T then B*(1/(n:ℝ))^2 else 0) :
    |∑ j, w j| ≤ (C+196*B)/(n:ℝ)^2 := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have hT : (T.card:ℝ) ≤ 196 := by exact_mod_cast hc
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun j _ => hw j)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  have h : Finset.univ.filter (fun j => j ∈ T) = T := by ext; simp
  rw [h,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hT (show 0 ≤ B*(1/(n:ℝ))^2 by positivity))).trans ?_
  exact le_of_eq (by field_simp;ring)

end
end ReinasEnergia
