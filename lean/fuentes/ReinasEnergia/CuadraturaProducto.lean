import ReinasEnergia.CuadraturaOscila
import ReinasEnergia.Base

namespace ReinasEnergia
open ReinasOperador ReinasGanancia ReinasTaylor ReinasL2 MeasureTheory Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

open Filter Topology

def modHoja (B h : ℝ) : ℝ := Real.sqrt (B * (2*h)) + B*(2*h)

def errHoja (B h : ℝ) : ℝ :=
  6 * (2*B*modHoja B h) + 100*(B*B)*h

theorem modHojaPos {B h : ℝ} (hb : 0 ≤ B) (hh : 0 < h) : 0 ≤ modHoja B h := by
  unfold modHoja; positivity

theorem errHojaPos {B h : ℝ} (hb : 0 ≤ B) (hh : 0 < h) : 0 ≤ errHoja B h := by
  have := modHojaPos hb hh
  unfold errHoja; positivity

/-- El error depende sólo del mayorante y del paso. -/
theorem errorPequeno (B ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (2 + 6*B) * errHoja B (1/(n:ℝ)) ≤ ε := by
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hh' : Tendsto (fun n : ℕ => B*(2*(1/(n:ℝ)))) atTop (𝓝 0) := by
    simpa using (hh.const_mul 2).const_mul B
  have hm : Tendsto (fun n : ℕ => modHoja B (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa [modHoja] using hh'.sqrt.add hh'
  have hr : Tendsto (fun n : ℕ => (2 + 6*B)*errHoja B (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa [errHoja] using (((hm.const_mul (2*B)).const_mul 6).add
      (hh.const_mul (100*(B*B)))).const_mul (2 + 6*B)
  exact eventually_atTop.1 (hr.eventually (ge_mem_nhds he))

theorem oscilacionProducto {F G : Linea → ℝ} {B : ℝ} {c : Fin 6 → Finset ℝ}
    (hF : OscilaHoja F B c (modHoja B))
    (hG : OscilaHoja G B (fun _ => ∅) (modHoja B))
    (hi : Integrable (fun y => F y * G y) tab)
    (n : ℕ) (hn : 0 < n) :
    |1 / (n:ℝ) * (∑ i : Etiqueta n hn, F (lineaFis i) * G (lineaFis i)) -
      (∫ x, F x * G x ∂tab)| ≤ errHoja B (1/(n:ℝ)) := by
  have hb := (abs_nonneg _).trans (hF.2.1 (0,0))
  have ho : OscilaHoja (fun x => F x * G x) (B*B) c (fun h => 2*B*modHoja B h) := by
    refine ⟨hi, ?_, hF.2.2.1, ?_⟩
    · intro x
      rw [abs_mul]
      exact mul_le_mul (hF.2.1 x) (hG.2.1 x) (abs_nonneg _) hb
    intro j a b s t h hab hd hh hc hs ht ds dt
    have hf := hF.2.2.2 j a b s t h hab hd hh hc hs ht ds dt
    have hg := hG.2.2.2 j a b s t h hab hd hh (by simp) hs ht ds dt
    calc
      _ = |(F (j,t) - F (j,s)) * G (j,t) + F (j,s) * (G (j,t) - G (j,s))| :=
        congrArg abs (by ring)
      _ ≤ _ := abs_add_le _ _
      _ ≤ modHoja B h * B + B * modHoja B h := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hf (hG.2.1 _) (abs_nonneg _) (modHojaPos hb hh))
          (mul_le_mul (hF.2.1 _) hg (abs_nonneg _) hb)
      _ = _ := by ring
  exact oscilaHoja ho (fun _ hh => mul_nonneg (by positivity) (modHojaPos hb hh)) n hn

theorem oscilacionRaiz {F : Linea → ℝ} {B : ℝ} (hb : 1 ≤ B)
    (hi : MemLp F 2 tab) (hF : ∀ x, (F x)^2 ≤ B)
    (ho : ∀ (j : Fin 6) s t, Dom j s → Dom j t →
       |F (j,t) - F (j,s)|^2 ≤ B * |t-s|) :
    OscilaHoja F B (fun _ => ∅) (modHoja B) := by
  letI : IsFiniteMeasure tab := finita
  have hb' : 0 ≤ B := zero_le_one.trans hb
  refine ⟨hi.integrable (by norm_num),?_,by simp,?_⟩
  · intro x
    have ht : |F x| ^ 2 ≤ B := by rw [sq_abs]; exact hF x
    nlinarith only [ht, hb]
  intro j a b s t h hab hd hh hc hs ht ds dt
  have hs' : |t-s| ≤ 2*h := by
    rw [abs_le]
    constructor <;> linarith only [hd, hs.1, hs.2, ht.1, ht.2]
  have lt := (ho j s t ds dt).trans (mul_le_mul_of_nonneg_left hs' hb')
  exact (Real.le_sqrt_of_sq_le lt).trans (le_add_of_nonneg_right (by positivity))

theorem oscilacionNucleo {P : Perfil} (hp : Fisico P) {M B : ℝ} (hm : ControlH P M)
    (hb : M ≤ B) (x : Linea) :
    OscilaHoja (fun y => Hfis P y x) B (bordesH x) (modHoja B) := by
  have hB := hm.1.trans hb
  refine ⟨integrableL2 hp x,fun y => (hm.2.1 y x).trans hb,
    fun j => (bordes x j).1.trans (by decide),?_⟩
  intro j a b s t h hab hd hh hc hs ht _ _
  have hs' : |t-s| ≤ 2*h := by
    rw [abs_le]
    constructor <;> linarith only [hd, hs.1, hs.2, ht.1, ht.2]
  have hct := (hm.2.2 x j a b hab ((bordes x j).2 a b hab hc)).2.2
  change |Hfis P (j,t) x - Hfis P (j,s) x| ≤ _
  rw [ReinasOperador.simetria P (j,t), ReinasOperador.simetria P (j,s)]
  exact (hct s hs t ht).trans ((mul_le_mul hb hs' (abs_nonneg _) hB).trans
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

end
end ReinasEnergia
