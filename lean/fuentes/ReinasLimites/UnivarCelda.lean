import ReinasLimites.UnivarMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem costeU_nn (B : ℝ) : 0 ≤ costeU B := by
  unfold costeU
  positivity

/-- La misma geometría de celdas se emplea con los centros y con los extremos. -/
def tomaU (extremos : Bool) (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (v-u) * (if extremos then (f u + f v)/2 else f ((u+v)/2))

theorem regularU {u v B : ℝ} {G f : ℝ → ℝ} (e : Bool) (huv : u ≤ v)
    (hg : Deriva u v G f) (hs : Suave u v 1 B f) :
    |tomaU e f u v - (G v - G u)| ≤ B * (v-u)^3 := by
  cases e
  · exact medioSuaveM (m:=(u+v)/2) (by linarith) (by linarith) rfl hg hs
  obtain ⟨hf,g,dg,hl⟩ := hs
  let H : Campos := fun k => if k = 0 then G else if k = 1 then f else g
  have hreg : Regular 1 u v B H := by
    refine ⟨hf.1,?_,hl.2.2⟩
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact hg
    exact dg
  have h0 := taylor hreg 0 2 rfl u v le_rfl huv le_rfl
  have h1 := taylor hreg 1 1 rfl u v le_rfl huv le_rfl
  norm_num [poli,mon,Finset.sum_range_succ,Nat.factorial,H] at h0 h1
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp h1).1 (sub_nonneg.mpr huv)
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 (sub_nonneg.mpr huv)
  have ht : 0 ≤ B*(v-u)^3 := mul_nonneg hf.1 (pow_nonneg (sub_nonneg.mpr huv) _)
  have hc := abs_le.mp h0
  simp only [tomaU,if_true]
  exact abs_le.mpr ⟨by linarith only [ha,hb,hc.1,hc.2,ht],by linarith only [ha,hb,hc.1,hc.2,ht]⟩

theorem singularU {u v B : ℝ} {G f : ℝ → ℝ} (e : Bool)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hg : Deriva 0 1 G f) (hf : Cero 0 1 B f) :
    |tomaU e f u v - (G v - G u)| ≤ B * (v-u)^2 := by
  have ha (x : ℝ) (hx : x ∈ Set.Icc u v) :
      |(v-u)*f x - (G v - G u)| ≤ B*(v-u)^2 := by
    simpa only [show (v-u)*(B*(v-u)) = B*(v-u)^2 by ring] using
      margenTrozo hg hf.1 hf.2.2 hu hv hx
  cases e
  · exact ha ((u+v)/2) ⟨by linarith,by linarith⟩
  have h0 := abs_le.mp (ha u ⟨le_rfl,huv⟩)
  have h1 := abs_le.mp (ha v ⟨huv,le_rfl⟩)
  simp only [tomaU,if_true]
  exact abs_le.mpr ⟨by linarith only [h0.1,h1.1],by linarith only [h0.2,h1.2]⟩

def cuadU (e : Bool) (d : ℝ) (q : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ range q, tomaU e f ((j:ℝ)*d) (((j:ℝ)+1)*d)

theorem precioU {B : ℝ} {f G : ℝ → ℝ} (hf : tramo B f) (hg : Deriva 0 1 G f)
    (e : Bool) {d : ℝ} {q : ℕ} (hd : 0 < d) (hq : (q:ℝ)*d ≤ 1) :
    |cuadU e d q f - (G ((q:ℝ)*d) - G 0)| ≤ (B+B^2)*d^2 := by
  obtain ⟨hc,U,hB,hs⟩ := hf
  have hpos := hc.1
  let T (x : ℝ) := (range q).filter (fun j : ℕ => (j:ℝ)*d < x ∧ x < ((j:ℝ)+1)*d)
  let V := U.biUnion T
  have hV : V.card ≤ U.card := by
    have hsol (x : ℝ) (_ : x ∈ U) : (T x).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨a,b⟩ := (mem_filter.mp hi).2
      obtain ⟨c,g⟩ := (mem_filter.mp hj).2
      have e1 : i < j + 1 := by
        by_contra! he
        exact not_le.mpr (a.trans g) (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hd.le)
      have e2 : j < i + 1 := by
        by_contra! he
        exact not_le.mpr (c.trans b) (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hd.le)
      omega
    simpa only [V,mul_one] using card_biUnion_le_card_mul U T 1 hsol
  have hsV : V ⊆ range q := by
    intro j hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hx).1
  have hb (j : ℕ) (hj : j ∈ range q) :
      |tomaU e f ((j:ℝ)*d) (((j:ℝ)+1)*d) - (G (((j:ℝ)+1)*d) - G ((j:ℝ)*d))| ≤
      B*d^3 + if j ∈ V then B*d^2 else 0 := by
    have hu : 0 ≤ (j:ℝ)*d := by positivity
    have huv : (j:ℝ)*d ≤ ((j:ℝ)+1)*d := by linarith only [hd]
    have hv := (mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ q by exact_mod_cast mem_range.mp hj) hd.le).trans hq
    have he : ((j:ℝ)+1)*d - (j:ℝ)*d = d := by ring
    by_cases hm : j ∈ V
    · rw [if_pos hm]
      have h := singularU e hu huv hv hg hc
      rw [he] at h
      exact h.trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg hm,add_zero]
    have sm := hs _ _ hu huv hv (fun x hx hw => hm
      (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hj,hw⟩⟩))
    simpa only [he] using regularU e huv (hg.recorte hu hv) sm
  have tel : (∑ j ∈ range q, (G (((j:ℝ)+1)*d) - G ((j:ℝ)*d))) = G ((q:ℝ)*d)-G 0 := by
    simpa using sum_range_sub (fun j => G ((j:ℝ)*d)) q
  unfold cuadU
  rw [← tel,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,← sum_filter,show (range q).filter (fun i => i ∈ V) = V by
    ext i; rw [mem_filter]; exact ⟨fun h => h.2,fun h => ⟨hsV h,h⟩⟩]
  rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  have hc' : (V.card:ℝ) ≤ B := (show (V.card:ℝ) ≤ U.card by exact_mod_cast hV).trans hB
  linarith only [mul_le_mul_of_nonneg_right hc' (show 0 ≤ B*d^2 by positivity),
    mul_le_mul_of_nonneg_right hq (show 0 ≤ B*d^2 by positivity)]

end
end ReinasLimites
