import ReinasLimites.TramosMeta
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem combinaNoNeg {B D : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) : 0 ≤ combina B D := by
  unfold combina
  positivity

theorem tramoMul {B D : ℝ} {f g : ℝ → ℝ} (hf : tramo B f) (hg : tramo D g) :
    tramo (combina B D) (fun x => f x * g x) := by
  obtain ⟨hf,U,hU,hf'⟩ := hf
  obtain ⟨hg,V,hV,hg'⟩ := hg
  have hb := hf.1
  have hd := hg.1
  have hbd := mul_nonneg hb hd
  refine ⟨creceCota (productoSuave (p:=0) hf hg) ?_,U ∪ V,?_,?_⟩
  · unfold combina
    norm_num
    linarith only [hb,hd,hbd]
  · have hc : ((U ∪ V).card:ℝ) ≤ (U.card:ℝ) + V.card := by
      exact_mod_cast Finset.card_union_le U V
    unfold combina
    linarith only [hc,hU,hV,hbd]
  · intro u v hu huv hv hx
    refine aumenta (productoSuave
      (hf' u v hu huv hv (fun x h => hx x (Finset.mem_union_left V h)))
      (hg' u v hu huv hv (fun x h => hx x (Finset.mem_union_right U h)))) ?_
    unfold combina
    norm_num
    linarith only [hb,hd]

theorem tramoLado : tramo 2 (fun x => 1-x) := by
  have h (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) :
      Cero u v 2 (fun x => 1-x) := by
    refine ⟨by norm_num,?_,?_⟩
    · intro x hx
      change |1-x| ≤ 2
      exact abs_le.mpr ⟨by linarith only [hx.2,hv], by linarith only [hu,hx.1]⟩
    · intro x _ y _
      rw [show 1-y-(1-x) = -(y-x) by ring,abs_neg]
      linarith only [abs_nonneg (y-x)]
  refine ⟨h 0 1 le_rfl le_rfl,∅,by simp,?_⟩
  intro u v hu _ hv _
  refine ⟨h u v hu hv,fun _ => -1,?_,aumenta (ReinasTaylor.constante u v (-1) 0) (by norm_num)⟩
  intro x _ ε he
  refine ⟨1,zero_lt_one,?_⟩
  intro y _ _
  rw [show 1-y-(1-x) - (-1)*(y-x) = 0 by ring,abs_zero]
  exact mul_nonneg he.le (abs_nonneg _)

theorem tramoUno : tramo 2 (fun _ => 1) := by
  have h (u v : ℝ) (p : ℕ) : Suave u v p 2 (fun _ => 1) :=
    aumenta (ReinasTaylor.constante u v 1 p) (by norm_num)
  exact ⟨h 0 1 0, ∅, by simp, fun u v _ _ _ _ => h u v 1⟩

theorem pendienteLado {s t : ℝ} (h : lado s t) : |s| ≤ 1 := by
  obtain ⟨a,b⟩ := h 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨c,d⟩ := h 1 ⟨zero_le_one,le_rfl⟩
  exact abs_le.mpr ⟨by linarith only [b,c],by linarith only [a,d]⟩

theorem lipLado {s t : ℝ} (h : lado s t) : Lip 0 1 1 (fun x => s*x+t) := by
  intro x _ y _
  rw [show s*y+t-(s*x+t) = s*(y-x) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (pendienteLado h) (abs_nonneg _)

/-- El mismo B sirve aunque las paredes dependan de todos los parámetros
libres. Las posiciones de corte son las del perfil, incluidas las oblicuas. -/
theorem fisicoTramo {P : Perfil} (hf : Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s t r q : ℝ}, lado s t → lado r q →
      tramo B (fun x => pesoR P (s*x+t) (r*x+q)) := by
  obtain ⟨B,hB⟩ := cotaM hf
  obtain ⟨D,_,adm⟩ := seccionesAdmisibles hf 1
  let C := ReinasTaylor.precio 1 D (max 1 (2*1))
  let M := max 196 (max B C)
  have h196 : 196 ≤ M := le_max_left _ _
  have hb : B ≤ M := (le_max_left _ C).trans (le_max_right _ _)
  have hc : C ≤ M := (le_max_right B _).trans (le_max_right _ _)
  refine ⟨M,le_trans (by norm_num) h196,?_⟩
  intro s t r q hx hy
  let L : Seccion := ⟨s,t,r,q⟩
  have hk : ((paredesM L).card:ℝ) ≤ 196 := by exact_mod_cast numParedesM L
  refine ⟨creceCota (hB 0 1 _ _ hx hy (lipLado hx) (lipLado hy)) hb,
    paredesM L,hk.trans h196,?_⟩
  intro u v hu huv hv h
  have hs := Set.Icc_subset_Icc hu hv
  have he := limpiaM (L:=L) huv (fun z hz => hx z (hs hz)) (fun z hz => hy z (hs hz)) h
  exact aumenta (pesoFisico (adm (L:=L) huv (pendienteLado hx) (pendienteLado hy) he)) hc

end
end ReinasLimites
