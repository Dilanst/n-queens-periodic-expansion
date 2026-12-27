import ReinasLimites.UnivarBorde
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem centroConU {B : ℝ} {f G : ℝ → ℝ} (hf : tramo B f) (hg : Deriva 0 1 G f)
    (n : ℕ) (hn : 0 < n) :
    |centroS f n - (G 1 - G 0)| ≤ costeU B / (n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : (n:ℝ)*(1/n) = 1 := by field_simp
  have hh := precioU (q:=n) (d:=1/(n:ℝ)) hf hg false (by positivity) h.le
  rw [h] at hh
  rw [formaCentroU]
  apply hh.trans
  rw [div_pow,one_pow,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold costeU
  rw [abs_of_nonneg hf.1.1]
  linarith only [hf.1.1,sq_nonneg B]

theorem centroUniforme {B : ℝ} {f : ℝ → ℝ} (hf : tramo B f) :
    ∃ t, Area 0 1 f t ∧ ∀ n : ℕ, 0 < n → |centroS f n - t| ≤ costeU B / (n:ℝ)^2 := by
  obtain ⟨G,_,hg⟩ := primitiva zero_le_one hf.1.1 hf.1.2.2
  exact ⟨_,primitivaArea hg ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩,centroConU hf hg⟩

theorem bordeConU {n : ℕ} {B u : ℝ} {G f : ℝ → ℝ}
    (hf : Cero 0 1 B f) (hg : Deriva 0 1 G f) (h1 : f 1 = 0)
    (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ 1) (hl : 1-u ≤ 1/(n:ℝ)) :
    |f u/n| ≤ B/(n:ℝ)^2 ∧ |G 1 - G u| ≤ B/(n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht := margenTrozo hg hf.1 hf.2.2 hu le_rfl (show (1:ℝ) ∈ Set.Icc u 1 from ⟨hu',le_rfl⟩)
  have hh := hf.2.2 u ⟨hu,hu'⟩ 1 ⟨zero_le_one,le_rfl⟩
  rw [h1,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hu')] at hh
  rw [h1,mul_zero,zero_sub,abs_neg] at ht
  constructor
  · rw [abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hl hf.1)) hp.le).trans ?_
    exact le_of_eq (by ring)
  · have h := mul_le_mul hl (mul_le_mul_of_nonneg_left hl hf.1)
      (mul_nonneg hf.1 (sub_nonneg.mpr hu')) (by positivity)
    exact ht.trans (h.trans (le_of_eq (by ring)))

theorem partidaConU {l : ℕ} {B : ℝ} {f G : ℝ → ℝ} (hl : l = 1 ∨ l = 2)
    (hf : tramo B f) (h1 : f 1 = 0) (hg : Deriva 0 1 G f) (n : ℕ) (hn : 0 < n) :
    |partida l f n - 2/(l:ℝ)*(G 1-G 0)| ≤ costeU B / (n:ℝ)^2 := by
  let d := (l:ℝ)/n
  let q := n/l
  let u := (q:ℝ)*d
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hlp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hd : 0 < d := div_pos hlp hp
  have hb := hf.1.1
  have hu : 0 ≤ u := mul_nonneg (by positivity) hd.le
  have hv : u ≤ 1 := by
    dsimp only [u,d,q]
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul,mul_comm]
    exact_mod_cast Nat.mul_div_le n l
  have hδ : 1-u ≤ 1/(n:ℝ) := by
    have h : (n:ℝ) ≤ (q:ℝ)*l + 1 := by
      exact_mod_cast (show n ≤ q*l + 1 by dsimp [q];rcases hl with rfl|rfl <;> omega)
    rw [sub_le_iff_le_add]
    dsimp only [u,d]
    rw [← mul_div_assoc,← add_div,le_div_iff₀ hp]
    linarith only [h]
  have hw := precioU hf hg true hd hv
  obtain ⟨hF,hG⟩ := bordeConU hf.1 hg h1 hn hu hv hδ
  let E := (B+B^2)*(2/(n:ℝ))^2
  have hd' : d ≤ 2/(n:ℝ) := div_le_div_of_nonneg_right
    (by exact_mod_cast (show l ≤ 2 by omega)) hp.le
  have hv' : |cuadU true d q f - (G u - G 0)| ≤ E :=
    hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 2) (by positivity))
  have he : 2/(l:ℝ) ≤ 2 := by
    rw [div_le_iff₀ hlp]
    linarith only [show (1:ℝ) ≤ l by exact_mod_cast (show 1 ≤ l by omega)]
  have scale (x C : ℝ) (h : |x| ≤ C) : |2/(l:ℝ)*x| ≤ 2*C := by
    rw [abs_mul,abs_of_pos (show 0 < 2/(l:ℝ) by positivity)]
    exact mul_le_mul he h (abs_nonneg _) (by norm_num)
  have hq := abs_le.mp (scale _ _ hv')
  have hi := abs_le.mp (scale _ _ hG)
  rw [formaPartidaU hl hn h1]
  change |2/(l:ℝ)*cuadU true d q f + f u/n - _| ≤ _
  have limit : 2*E + 3*(B/(n:ℝ)^2) ≤ costeU B/(n:ℝ)^2 := by
    unfold E costeU
    rw [abs_of_nonneg hb]
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hb]) (sq_nonneg _)
  apply le_trans _ limit
  rw [abs_le] at hF ⊢
  exact ⟨by linarith only [hq.1,hF.1,hi.2],by linarith only [hq.2,hF.2,hi.1]⟩

theorem ambasUniformes : LeyAmbasU := by
  intro l B f hl hf h1
  obtain ⟨G,_,hg⟩ := primitiva zero_le_one hf.1.1 hf.1.2.2
  refine ⟨_,primitivaArea hg ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩,?_⟩
  intro n hn
  exact ⟨centroConU hf hg n hn,partidaConU hl hf h1 hg n hn⟩

theorem partidaUniforme {l : ℕ} {B : ℝ} {f : ℝ → ℝ} (hl : l = 1 ∨ l = 2)
    (hf : tramo B f) (h1 : f 1 = 0) :
    ∃ t : ℝ, ∀ n : ℕ, 0 < n → |partida l f n - t| ≤ costeU B / (n:ℝ)^2 := by
  obtain ⟨t,_,h⟩ := ambasUniformes hl hf h1
  exact ⟨2/(l:ℝ)*t,fun n hn => (h n hn).2⟩

end
end ReinasLimites
