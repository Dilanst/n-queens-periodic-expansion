import ReinasMascara.TransitoMeta
import ReinasMascara.Caja
import ReinasMascara.Bethe
import ReinasMascara.Hija
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem umbral : LeyUmbral := by
  intro C γ hC hγ
  have hR : 0 < constante (3*C) (γ/2) := by unfold constante; positivity
  have hP : 0 < precio C γ := by unfold precio; positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (6*C)
  obtain ⟨b,hb⟩ := exists_nat_gt (128*C/γ)
  obtain ⟨c,hc⟩ := exists_nat_gt (6144*(3*C)^2/(γ/2)^2)
  obtain ⟨d,hd⟩ := exists_nat_gt (6144*(8*C)^2/(γ/4)^2)
  obtain ⟨e,he⟩ := exists_nat_gt (4 * constante (3*C) (γ/2))
  obtain ⟨f,hf⟩ := exists_nat_gt (2 * precio C γ)
  refine ⟨a+b+c+d+e+f+1,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have h : (0:ℝ) < n := by exact_mod_cast hp
  have lift : ∀ i : ℕ, i ≤ n → (i:ℝ) ≤ n := by intro i hi; exact_mod_cast hi
  refine ⟨hp,?_,?_,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ h]; linarith only [ha,lift a (by omega)]
  · rw [←mul_div_assoc,div_le_iff₀ h]
    linarith only [(div_lt_iff₀ hγ).mp (hb.trans_le (lift b (by omega)))]
  · exact (div_lt_iff₀ (by positivity)).mp (hc.trans_le (lift c (by omega)))
  · exact (div_lt_iff₀ (by positivity)).mp (hd.trans_le (lift d (by omega)))
  · rw [←mul_div_assoc,div_le_iff₀ h]
    linarith only [he,lift e (by omega)]
  · rw [div_le_iff₀ h]
    linarith only [hf,lift f (by omega)]

theorem compara {p q z t δ : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (h : (1-3*δ)*q ≤ p ∧ p ≤ q) (hz : |z| ≤ t) (ht : t ≤ 1) :
    |p * Real.exp z - q| ≤ (3*δ + Real.exp 1 * t)*q := by
  have he := expDif ((le_abs_self _).trans (hz.trans ht)) (by norm_num : (0:ℝ) ≤ 1)
  rw [Real.exp_zero,sub_zero] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)
  have h0 := mul_le_mul hu h.2 hp (mul_nonneg (Real.exp_pos _).le ((abs_nonneg z).trans hz))
  have hl : |p-q| ≤ 3*δ*q := by
    rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
    linarith only [h.1]
  rw [show p * Real.exp z - q = (p-q)+(Real.exp z-1)*p by ring,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hp]
  exact add_le_add hl h0

theorem pesosDesdeBalanza (bal : LeyBalanza) : LeyPesos := by
  intro r s n a x q g C γ hr hC hγ hN h hq hx
  obtain ⟨hn,h6,_,hc,_,hv,hp⟩ := hN
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hδ : 0 ≤ C/(n:ℝ) := by positivity
  have hb := perturba hδ h6 h hq hx
  rw [←mul_div_assoc] at hb
  obtain ⟨u,hg,he,hu⟩ := bal hn hr (by positivity) (by positivity) hc hb
  have hR : 0 < constante (3*C) (γ/2) := by unfold constante; positivity
  have hw (i : Fin s) :
      |cambia a x u i - q i| ≤ precio C γ / n * q i := by
    have hl := lecturaCuatro (by positivity : 0 ≤ constante (3*C) (γ/2) / n)
      (h.corta i (mem_univ _)) (fun j _ => hu j)
    have hh := compara (h.pos i (mem_univ _)) (hb.pos i (mem_univ _)) (hx i) hl hv
    unfold cambia precio
    convert hh using 1
    ring
  have hcq (i : Fin s) : q i/2 ≤ cambia a x u i ∧ cambia a x u i ≤ 2*q i := by
    have hh := abs_le.mp ((hw i).trans (mul_le_mul_of_nonneg_right hp (h.pos i (mem_univ _))))
    constructor <;> linarith only [hh.1,hh.2,h.pos i (mem_univ _)]
  refine ⟨u,hg,hu,he,repone hδ h he hcq,hcq,?_⟩
  intro i hi
  rw [div_sub_one hi.ne',abs_div,abs_of_pos hi,div_le_iff₀ hi]
  exact hw i

theorem holguraDesdeBalanza (bal : LeyBalanza) : LeyHolgura := by
  intro r s n a p g C γ e hr hC hγ hN h hp he
  obtain ⟨hn,_,hl,_,hd,_⟩ := hN
  have hb := hija (e:=e) (by positivity) h hp he
  have hg : γ/4 ≤ γ/2 - 16*(2*(C/(n:ℝ))) := by linarith only [hl]
  rw [show 4*(2*(C/(n:ℝ))) = 8*C/(n:ℝ) by ring] at hb
  have hb' : Banda a (retirados a e)ᶜ (a e)ᶜ p g (8*C/(n:ℝ)) (γ/4) :=
    { hb with gap := fun v hv =>
      (mul_le_mul_of_nonneg_right hg (by positivity)).trans (hb.gap v hv) }
  obtain ⟨v,hg',heq,hv⟩ := bal hn hr (by positivity) (by positivity) hd hb'
  exact ⟨v,hg',hv,heq⟩

end
end ReinasMascara
