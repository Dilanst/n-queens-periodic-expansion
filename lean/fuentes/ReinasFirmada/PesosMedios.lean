import ReinasFirmada.Medios

namespace ReinasFirmada
open Finset Filter Topology MeasureTheory ReinasTaylor
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000

variable {a b B C l r : ℝ} {f g : ℝ → ℝ} {n : ℕ}
variable {M : ℕ → Finset (ℝ × ℝ)} {F G : ℕ → ℝ → ℝ}

/-- Una familia de pesos admite una cota común sobre cada intervalo de
la malla y una suma de módulos de los errores que es o(1/n). -/
def PesoMedio (M : ℕ → Finset (ℝ × ℝ)) (F : ℕ → ℝ → ℝ) :=
  (∃ B, 0 ≤ B ∧ ∀ n, ∀ i ∈ M n, Cero i.1 i.2 B (F n)) ∧
  Tendsto (fun n : ℕ => (n:ℝ)*∑ i ∈ M n, |defectoMedio (F n) i.1 i.2|) atTop (𝓝 0)

theorem pesoFijoMedio (h : ∀ n, FamiliaMedia a b n (M n)) (hf : Cero a b B f) :
    PesoMedio M (fun _ => f) := by
  refine ⟨⟨B,hf.1,?_⟩,limiteMedios hf M h⟩
  intro n i hi
  obtain ⟨hl,_,hr,_⟩ := (h n).1 _ hi
  have s : Set.Icc i.1 i.2 ⊆ Set.Icc a b := fun _ ht => ⟨hl.trans ht.1,ht.2.trans hr⟩
  exact ⟨hf.1,fun _ ht => hf.2.1 _ (s ht),fun _ hs _ ht => hf.2.2 _ (s hs) _ (s ht)⟩

theorem cotaProductoMedio (hlr : l < r) (hf : Cero l r B f) (hg : Cero l r C g) :
    |defectoMedio (fun t => f t * g t) l r| ≤
      B*|defectoMedio g l r| + C*|defectoMedio f l r| + B*C*(r-l)^3 := by
  let m := (l+r)/2
  have hm : m ∈ Set.Icc l r := by unfold m; constructor <;> linarith
  have hd := sub_pos.mpr hlr
  have hi : IntervalIntegrable f volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hlr.le (lipEnIntervalo hf).continuousOn
  have hj : IntervalIntegrable g volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hlr.le (lipEnIntervalo hg).continuousOn
  have hk : IntervalIntegrable (fun t => f t*g t) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hlr.le
      ((lipEnIntervalo hf).continuousOn.mul (lipEnIntervalo hg).continuousOn)
  let R := fun t => (f t-f m)*(g t-g m)
  have eq : defectoMedio (fun t => f t*g t) l r =
      f m * defectoMedio g l r + g m * defectoMedio f l r - ∫ t in l..r, R t := by
    have e : R = fun t => f t*g t - f m*g t - g m*f t + f m*g m := by
      funext t
      unfold R
      ring
    rw [e,intervalIntegral.integral_add ((hk.sub (hj.const_mul (f m))).sub (hi.const_mul (g m)))
        intervalIntegrable_const,intervalIntegral.integral_sub (hk.sub (hj.const_mul (f m)))
        (hi.const_mul (g m)),intervalIntegral.integral_sub hk (hj.const_mul (f m)),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,smul_eq_mul]
    unfold defectoMedio m
    ring
  have hR : |∫ t in l..r, R t| ≤ B*C*(r-l)^3 := by
    have hb : ∀ t ∈ Set.uIoc l r, ‖R t‖ ≤ (B*(r-l))*(C*(r-l)) := by
      rw [Set.uIoc_of_le hlr.le]
      intro t ht
      have ht₁ : t ∈ Set.Icc l r := ⟨ht.1.le,ht.2⟩
      have ht₂ : |t-m| ≤ r-l := by
        rw [abs_le]
        constructor <;> linarith only [ht.1,ht.2,hm.1,hm.2]
      unfold R
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((hf.2.2 _ hm _ ht₁).trans (mul_le_mul_of_nonneg_left ht₂ hf.1))
        ((hg.2.2 _ hm _ ht₁).trans (mul_le_mul_of_nonneg_left ht₂ hg.1))
        (abs_nonneg _) (mul_nonneg hf.1 hd.le)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs,abs_of_pos hd] at h
    exact h.trans_eq (by ring)
  rw [eq]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hR)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hf.2.1 _ hm) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hg.2.1 _ hm) (abs_nonneg _))

theorem PesoMedio.producto (hf : PesoMedio M F) (hg : PesoMedio M G)
    (h : ∀ n, FamiliaMedia a b n (M n)) {K : ℝ}
    (hnum : ∀ n, ((M n).card:ℝ) ≤ K*n) :
    PesoMedio M (fun n t => F n t * G n t) := by
  obtain ⟨⟨B,hb,hB⟩,tf⟩ := hf
  obtain ⟨⟨C,hc,hC⟩,tg⟩ := hg
  refine ⟨⟨2*B*C,by positivity,?_⟩,?_⟩
  · intro n i hi
    simpa only [zero_add,pow_one] using
      (show Cero i.1 i.2 (2^(0+1)*B*C) (fun t => F n t * G n t) from
        productoSuave (p:=0) (hB n i hi) (hC n i hi))
  have tr : Tendsto (fun n : ℕ => 8*K*B*C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tg.const_mul B).add (tf.const_mul C)).add tr
  rw [mul_zero,mul_zero,zero_add,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _))) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have aux (i : ℝ × ℝ) (hi : i ∈ M n) :
      |defectoMedio (fun t => F n t * G n t) i.1 i.2| ≤
        B*|defectoMedio (G n) i.1 i.2| + C*|defectoMedio (F n) i.1 i.2| + B*C*(2/(n:ℝ))^3 := by
    obtain ⟨_,hlr,_,hle⟩ := (h n).1 i hi
    have ble : i.2-i.1 ≤ 2/(n:ℝ) := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le hle)
    exact (cotaProductoMedio hlr (hB n i hi) (hC n i hi)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hlr.le) ble _) (mul_nonneg hb hc)))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum aux) hp.le).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,
    mul_add,mul_add,mul_left_comm (n:ℝ) B,mul_left_comm (n:ℝ) C]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hnum n) (show 0 ≤ B*C*(2/(n:ℝ))^3 by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

/-- Imagen ordenada de la celda. Si la pendiente es negativa, los dos
extremos se intercambian antes de tomar el valor absoluto del defecto. -/
def intervaloAfin (c d : ℝ) (i : ℝ × ℝ) : ℝ × ℝ :=
  if c < 0 then (c*i.2+d,c*i.1+d) else (c*i.1+d,c*i.2+d)

theorem intervaloAfinIny {c d : ℝ} (hc : c ≠ 0) : Function.Injective (intervaloAfin c d) := by
  intro i j he
  unfold intervaloAfin at he
  split_ifs at he
  · obtain ⟨h₂,h₁⟩ := Prod.mk.inj he
    exact Prod.ext (mul_left_cancel₀ hc (add_right_cancel h₁))
      (mul_left_cancel₀ hc (add_right_cancel h₂))
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext (mul_left_cancel₀ hc (add_right_cancel h₁))
      (mul_left_cancel₀ hc (add_right_cancel h₂))

theorem defectoInvertido (f : ℝ → ℝ) (l r : ℝ) :
    defectoMedio f r l = -defectoMedio f l r := by
  rw [defectoMedio,defectoMedio,intervalIntegral.integral_symm,add_comm r l]
  ring

theorem defectoAfin (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (d : ℝ) (i : ℝ × ℝ) :
    |defectoMedio (fun t => f (c*t+d)) i.1 i.2| =
      |c|⁻¹ * |defectoMedio f (intervaloAfin c d i).1 (intervaloAfin c d i).2| := by
  have eq : c * defectoMedio (fun t => f (c*t+d)) i.1 i.2 =
      defectoMedio f (c*i.1+d) (c*i.2+d) := by
    simp only [defectoMedio,mul_sub]
    have hi := intervalIntegral.smul_integral_comp_mul_add (a:=i.1) (b:=i.2) f c d
    rw [smul_eq_mul] at hi
    rw [hi]
    rw [show (c*i.1+d+(c*i.2+d))/2 = c*((i.1+i.2)/2)+d by ring]
    ring
  have he := congrArg abs eq
  rw [abs_mul] at he
  have hi : |defectoMedio f (intervaloAfin c d i).1 (intervaloAfin c d i).2| =
      |defectoMedio f (c*i.1+d) (c*i.2+d)| := by
    unfold intervaloAfin
    split
    · dsimp only
      rw [defectoInvertido,abs_neg]
    · rfl
  rw [hi,← he,inv_mul_cancel_left₀ (abs_ne_zero.mpr hc)]

theorem separaFamilia {m : Finset (ℝ × ℝ)} (h : FamiliaMedia a b n m)
    {i j : ℝ × ℝ} (hi : i ∈ m) (hj : j ∈ m) (hne : i ≠ j) :
    i.2 ≤ j.1 ∨ j.2 ≤ i.1 := by
  by_contra! he
  have hi₁ := (h.1 _ hi).2.1
  have hj₁ := (h.1 _ hj).2.1
  exact hne (h.2 _ hi _ hj (min i.2 j.2)
    ⟨lt_min hi₁ he.2,min_le_left _ _⟩ ⟨lt_min he.1 hj₁,min_le_right _ _⟩)

theorem familiaAfin {A D c d : ℝ} {m : Finset (ℝ × ℝ)} (h : FamiliaMedia a b n m)
    (hc : c ≠ 0) (hr : ∀ i ∈ m, ∀ t ∈ Set.Icc i.1 i.2, c*t+d ∈ Set.Icc A D)
    (hw : ∀ i ∈ m, (n:ℝ)*(|c| * (i.2-i.1)) ≤ 2) :
    FamiliaMedia A D n (m.image (intervaloAfin c d)) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hlr := (h.1 _ hi).2.1
    have lo := hr i hi i.1 ⟨le_rfl,hlr.le⟩
    have u := hr i hi i.2 ⟨hlr.le,le_rfl⟩
    have w := hw i hi
    rcases lt_or_gt_of_ne hc with e|e
    · simp only [intervaloAfin,if_pos e]
      refine ⟨u.1,by linarith only [mul_lt_mul_of_neg_left hlr e],lo.2,?_⟩
      rw [abs_of_neg e] at w
      exact le_trans (le_of_eq (by ring)) w
    · simp only [intervaloAfin,if_neg (not_lt_of_ge e.le)]
      refine ⟨lo.1,by linarith only [mul_lt_mul_of_pos_left hlr e],u.2,?_⟩
      rw [abs_of_pos e] at w
      exact le_trans (le_of_eq (by ring)) w
  · intro i hi j hj t ht hu
    obtain ⟨u,hu₁,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv₁,rfl⟩ := mem_image.mp hj
    by_cases he : u = v
    · rw [he]
    exfalso
    rcases lt_or_gt_of_ne hc with e|e
    · simp only [intervaloAfin,if_pos e,Set.mem_Ioc] at ht hu
      rcases separaFamilia h hu₁ hv₁ he with h₁|h₁ <;>
        linarith only [ht.1,ht.2,hu.1,hu.2,mul_le_mul_of_nonpos_left h₁ e.le]
    · simp only [intervaloAfin,if_neg (not_lt_of_ge e.le),Set.mem_Ioc] at ht hu
      rcases separaFamilia h hu₁ hv₁ he with h₁|h₁ <;>
        linarith only [ht.1,ht.2,hu.1,hu.2,mul_le_mul_of_nonneg_left h₁ e.le]

/-- Traslación que puede depender de n, con pendiente fija de cualquier
signo. Sólo se pide que las celdas transportadas quepan en el intervalo
del perfil y conserven la cota de longitud. -/
theorem pesoAfinMedio {A D c : ℝ} (h : ∀ n, FamiliaMedia a b n (M n))
    (hf : Cero A D B f) (d : ℕ → ℝ)
    (hr : ∀ n, ∀ i ∈ M n, ∀ t ∈ Set.Icc i.1 i.2, c*t+d n ∈ Set.Icc A D)
    (hw : ∀ n, ∀ i ∈ M n, (n:ℝ)*(|c| * (i.2-i.1)) ≤ 2) :
    PesoMedio M (fun n t => f (c*t+d n)) := by
  have hb := hf.1
  refine ⟨⟨B+B*|c|,by positivity,?_⟩,?_⟩
  · intro n i hi
    refine ⟨by positivity,fun t ht => (hf.2.1 _ (hr n i hi t ht)).trans
      (le_add_of_nonneg_right (by positivity)),?_⟩
    intro s hs t ht
    have e := hf.2.2 _ (hr n i hi s hs) _ (hr n i hi t ht)
    rw [show c*t+d n - (c*s+d n) = c*(t-s) by ring,abs_mul,← mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) (abs_nonneg _))
  by_cases hc : c = 0
  · subst c
    have eq (n : ℕ) (i : ℝ × ℝ) :
        defectoMedio (fun t => f (0*t+d n)) i.1 i.2 = 0 := by
      simp only [defectoMedio,zero_mul,zero_add,intervalIntegral.integral_const,smul_eq_mul,sub_self]
    simp only [eq,abs_zero,sum_const_zero,mul_zero]
    exact tendsto_const_nhds
  let m := fun n => (M n).image (intervaloAfin c (d n))
  have hg (n : ℕ) : FamiliaMedia A D n (m n) := familiaAfin (h n) hc (hr n) (hw n)
  have ht := (limiteMedios hf m hg).const_mul |c|⁻¹
  rw [mul_zero] at ht
  refine Tendsto.congr ?_ ht
  intro n
  change |c|⁻¹*((n:ℝ)*∑ i ∈ m n, |defectoMedio f i.1 i.2|) = _
  unfold m
  rw [sum_image (intervaloAfinIny (d:=d n) hc).injOn,mul_left_comm]
  apply congrArg ((n:ℝ) * ·)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => (defectoAfin f hc (d n) i).symm

end
end ReinasFirmada
