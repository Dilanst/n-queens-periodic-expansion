import ReinasFormulas.MuestrasI
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Muestras, parte J: de los centros de un tablero a los tramos

Los valores de un vector en los centros de un tablero se prolongan a los tramos con la misma constante de
Lipschitz (`mu_extiende`), y los centros forman una red de paso 1/n (`mu_densa`). -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

variable {n : ℕ}

/-! ## 1. Prolongar un vector y la red de los centros -/

/-- Los centros de dos líneas de una familia distan lo que sus etiquetas. -/
theorem mu_centroResta (F : Fam) (v v' : ℤ) : centroL (F,v) - centroL (F,v') = (v:ℝ)-v' := by
  cases F <;> simp only [centroL] <;> ring

/-- Los valores de un vector en los centros de un tablero, prolongados a los tramos. -/
theorem mu_extiende (hn : 0 < n) {w : LinFis n → ℝ} {K A : ℝ} (hK : 0 ≤ K) (hA : ∀ l, |w l| ≤ A)
    (h : ∀ (F : Fam) (v v' : ℤ), v ∈ lineasFis n F → v' ∈ lineasFis n F →
      |mu_ext w (F,v) - mu_ext w (F,v')| ≤ K * (|(v:ℝ)-v'|/n)) :
    ∃ ω, mu_Buena K (A+2*K) ω ∧ ∀ l : LinFis n, ω l.val.1 (centroL l.val/n) = w l := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have uno (F : Fam) : ∃ g : ℝ → ℝ, (∀ s t, |g s - g t| ≤ K*|s-t|) ∧
      ∀ v ∈ lineasFis n F, g (centroL (F,v)/n) = mu_ext w (F,v) := by
    let S : Set ℝ := {t | ∃ v ∈ lineasFis n F, t = centroL (F,v)/n}
    let f (t : ℝ) : ℝ := if a : ∃ v ∈ lineasFis n F, t = centroL (F,v)/n then mu_ext w (F,a.choose) else 0
    have d (v v' : ℤ) : |centroL (F,v)/n - centroL (F,v')/n| = |(v:ℝ)-v'|/n := by
      rw [← sub_div,mu_centroResta,abs_div,abs_of_pos hx]
    have hf (v : ℤ) (hv : v ∈ lineasFis n F) : f (centroL (F,v)/n) = mu_ext w (F,v) := by
      have a : ∃ v' ∈ lineasFis n F, centroL (F,v)/(n:ℝ) = centroL (F,v')/n := ⟨v,hv,rfl⟩
      have e : f (centroL (F,v)/n) = mu_ext w (F,a.choose) := dif_pos a
      have b := a.choose_spec.2
      have c := d v a.choose
      rw [← b,sub_self,abs_zero] at c
      have c' : |(v:ℝ)-(a.choose:ℤ)| = 0 := by
        rcases div_eq_zero_iff.mp c.symm with k | k
        · exact k
        · exact absurd k hx.ne'
      have : v = a.choose := by exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp c')
      rw [e,← this]
    have lip : LipschitzOnWith ⟨K,hK⟩ f S := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      obtain ⟨v,hv,rfl⟩ := hs
      obtain ⟨v',hv',rfl⟩ := ht
      rw [hf v hv,hf v' hv',Real.dist_eq,Real.dist_eq,d]
      exact h F v v' hv hv'
    obtain ⟨g,g1,g2⟩ := lip.extend_real
    refine ⟨g,fun s t => ?_,fun v hv => ?_⟩
    · have := g1.dist_le_mul s t
      rwa [Real.dist_eq,Real.dist_eq] at this
    · rw [← g2 ⟨v,hv,rfl⟩]; exact hf v hv
  choose ω ω1 ω2 using uno
  have hw (l : LinFis n) : ω l.val.1 (centroL l.val/n) = w l :=
    (ω2 l.val.1 l.val.2 (enTodas.mp l.2)).trans (mu_extVale w l)
  refine ⟨ω,⟨fun F s _ t _ => ω1 F s t,fun F t ht => ?_⟩,hw⟩
  have h0 : (0:ℤ) ∈ lineasFis n F := by cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] <;> omega
  let l : LinFis n := ⟨(F,0),enTodas.mpr h0⟩
  have a := hA l
  rw [← hw l] at a
  have b := ω1 F t (centroL l.val/n)
  have c : |t - centroL l.val/n| ≤ 2 := by
    have c1 := cm_centroEn hn l
    change centroL l.val/(n:ℝ) ∈ tramoL F at c1
    generalize centroL l.val/(n:ℝ) = z at c1
    cases F <;> simp only [tramoL,Set.mem_Icc] at ht c1 <;> rw [abs_le] <;> constructor <;>
      linarith [ht.1,ht.2,c1.1,c1.2]
  have e := abs_sub_abs_le_abs_sub (ω F t) (ω F (centroL l.val/n))
  have k := mul_le_mul_of_nonneg_left c hK
  change |ω F (centroL l.val/n)| ≤ A at a
  linarith

/-- Los centros de un tablero están a menos de 1/n de cualquier punto de su tramo. -/
theorem mu_densa (hn : 0 < n) (F : Fam) {t : ℝ} (ht : t ∈ tramoL F) :
    ∃ l : LinFis n, l.val.1 = F ∧ |t - centroL l.val/n| ≤ 1/n := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨v,hv,h⟩ : ∃ v ∈ lineasFis n F, |t*n - centroL (F,v)| ≤ 1 := by
    have k1 := Int.floor_le (t*n)
    have k2 := Int.lt_floor_add_one (t*n)
    have k3 (z : ℤ) (h : (z:ℝ) ≤ t*n) : z ≤ ⌊t*n⌋ := Int.le_floor.mpr h
    generalize ⌊t*n⌋ = k at k1 k2 k3
    have eje (h : t ∈ Set.Icc (0:ℝ) 1) : ∃ v ∈ Ico (0:ℤ) n, |t*n - ((v:ℝ)+1/2)| ≤ 1 := by
      have b : t*n ≤ n := mul_le_of_le_one_left hx.le h.2
      have c := k3 0 (by rw [Int.cast_zero]; exact mul_nonneg h.1 hx.le)
      have d : k ≤ n := by exact_mod_cast k1.trans b
      rcases d.lt_or_eq with d | d
      · exact ⟨k,mem_Ico.mpr ⟨c,d⟩,by rw [abs_le]; constructor <;> linarith⟩
      · refine ⟨n-1,mem_Ico.mpr (by omega),?_⟩
        have : (k:ℝ) = n := by exact_mod_cast d
        push_cast; rw [abs_le]; constructor <;> linarith
    cases F
    · exact eje ht
    · exact eje ht
    · simp only [tramoL,Set.mem_Icc] at ht
      simp only [lineasFis,mem_Ioo,centroL]
      have b : t*n ≤ n := mul_le_of_le_one_left hx.le ht.2
      have c := k3 (-n) (by push_cast; nlinarith [ht.1])
      have d : k ≤ n := by exact_mod_cast k1.trans b
      rcases d.lt_or_eq with d | d
      · rcases c.lt_or_eq with c | c
        · exact ⟨k,by omega,by rw [abs_le]; constructor <;> linarith⟩
        · refine ⟨1-n,by omega,?_⟩
          have : (k:ℝ) = -n := by exact_mod_cast c.symm
          push_cast; rw [abs_le]; constructor <;> linarith
      · refine ⟨n-1,by omega,?_⟩
        have : (k:ℝ) = n := by exact_mod_cast d
        push_cast; rw [abs_le]; constructor <;> linarith
    · simp only [tramoL,Set.mem_Icc] at ht
      simp only [lineasFis,mem_Ico,centroL]
      have b : t*n ≤ 2*n := mul_le_mul_of_nonneg_right ht.2 hx.le
      have c := k3 0 (by rw [Int.cast_zero]; exact mul_nonneg ht.1 hx.le)
      have d : k ≤ 2*n := by exact_mod_cast k1.trans b
      rcases d.lt_or_eq with d | d
      · rcases c.lt_or_eq with c | c
        · refine ⟨k-1,by omega,?_⟩
          push_cast; rw [abs_le]; constructor <;> linarith
        · refine ⟨0,by omega,?_⟩
          have : (k:ℝ) = 0 := by exact_mod_cast c.symm
          push_cast; rw [abs_le]; constructor <;> linarith
      · refine ⟨2*n-2,by omega,?_⟩
        have : (k:ℝ) = 2*n := by exact_mod_cast d
        push_cast; rw [abs_le]; constructor <;> linarith
  refine ⟨⟨(F,v),enTodas.mpr hv⟩,rfl,?_⟩
  have e : t - centroL (F,v)/n = (t*n - centroL (F,v))/n := by field_simp
  change |t - centroL (F,v)/n| ≤ _
  rw [e,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right h hx.le

end
end ReinasTercero
