import ReinasEmpareja.Local
import ReinasEmpareja.Log
import ReinasEmpareja.CargaLocal
import ReinasEmpareja.Larga
import ReinasEmpareja.Saldo

namespace ReinasEmpareja.Mascara
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {C K α H η : ℝ} {A B : Finset (Sitio s)}
    {D : Sitio s → Sitio s → Prop} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ}

def tasa (α u : ℝ) := 2*α*u^2*(2*Real.exp (2*α*u)+1)

/-- El coste se paga sólo al introducir el primer par. -/
theorem escala (hs : 0 < s) (α u : ℝ) :
    (s:ℝ) * CargaLocal.coste (2*α*s) (u/s) = tasa α u := by
  have hp : (s:ℝ) ≠ 0 := by positivity
  unfold CargaLocal.coste CargaLocal.factor tasa
  rw [show 2*α*s*(u/s) = 2*α*u by field_simp; ring]
  field_simp <;> ring

theorem acota (h : Cotas A D M P C K α) (hd : Symmetric D)
    (hα : 0 ≤ α) (hs : 0 < s) {u : ℝ} (hu : 0 ≤ u)
    (hB : B ⊆ A) (hb : (B.card:ℝ) ≤ H*s) :
    Recorte.masa D (u/s) B ≤ Real.exp (H*tasa α u) := by
  have hg : CargaLocal.grado D A (2*α*s) := h.grado
  refine (CargaLocal.uniforme hd (by positivity) (by positivity)
    (CargaLocal.menor hg hB)).trans (Real.exp_le_exp.mpr ?_)
  rw [← escala hs α u, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by unfold CargaLocal.coste CargaLocal.factor; positivity)

theorem localLog (h : Cotas A D M P C K α) (hd : Symmetric D)
    (hα : 0 ≤ α) (hs : 0 < s) (hk : 0 ≤ K)
    (hB : B ⊆ A) (hb : (B.card:ℝ) ≤ H*s) (hsmall : Real.exp (H*tasa α (2*K)) ≤ 1+1/2) :
    (∀ S ⊆ B, 0 < activaMenor M (Oblicuas.legal D) S) ∧
    normaSitios B (fun S => Real.log (activaMenor M (Oblicuas.legal D) S)) ≤
      2*(Real.exp (H*tasa α (2*K))-1) := by
  refine Log.positivo D h.positiva.ne' (show 0 ≤ K/s by positivity)
    (fun T _ => by rw [← h.ley]; exact h.todas T) ?_ (by linarith)
  rw [← mul_div_assoc, show ∀ x : ℝ, 1 + (x-1) = x by intro x; ring]
  exact acota h hd hα hs (by positivity) hB hb

/-- La cola ya se estima sobre A entera. El corte se toma en el número
de prescripciones, no en el número de filas de la trayectoria. -/
theorem colaTotal (h : Cotas A D M P C K α) (hd : Symmetric D)
    (hα : 0 ≤ α) (hs : 0 < s) (hk : 0 ≤ K) (η : ℝ) :
    let Z := activaMenor M (Oblicuas.legal D)
    normaSitios A (fun S => Z S - Larga.prefijo η s Z S) ≤
      Real.exp (-η*s) * Real.exp ((s:ℝ)*tasa α (2*Real.exp 1*K)) := by
  have hp : ∀ T ⊆ A, |pIncluye M T| ≤ (K/s)^T.card := fun T _ => by
    rw [← h.ley]
    exact h.todas T
  have he := Log.coeficiente D hp
  refine (Larga.cola D (by positivity) η s he).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← mul_div_assoc]
  apply acota h hd hα hs (by positivity) (Subset.refl _)
  exact_mod_cast (show A.card ≤ s*s from (by simpa only [sq] using h.tam))

/-- Para todo radio de corte fijo basta elegir la carga antes que la máscara. -/
theorem umbral (K H : ℝ) (hη : 0 < η) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 ≤ α → α ≤ α₀ →
      Real.exp (H*tasa α (2*K)) ≤ 1+1/2 ∧ tasa α (2*Real.exp 1*K) ≤ η/4 := by
  have hc : Continuous (fun α => Real.exp (H*tasa α (2*K))) := by unfold tasa; fun_prop
  have hd : Continuous (fun α => tasa α (2*Real.exp 1*K)) := by unfold tasa; fun_prop
  have he := (hc.continuousAt (x:=0)).tendsto.eventually (gt_mem_nhds
    (show Real.exp (H*tasa 0 (2*K)) < 1+1/2 by norm_num [tasa]))
  have hf := (hd.continuousAt (x:=0)).tendsto.eventually (gt_mem_nhds
    (show tasa 0 (2*Real.exp 1*K) < η/4 by simp [tasa]; positivity))
  obtain ⟨d,hd',hg⟩ := Metric.eventually_nhds_iff.mp (he.and hf)
  refine ⟨d/2,by positivity,?_⟩
  intro α hp hn
  have hx : dist α 0 < d := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]; linarith
  exact ⟨(hg hx).1.le,(hg hx).2.le⟩

theorem decae (h : Cotas A D M P C K α) (hd : Symmetric D)
    (hα : 0 ≤ α) (hs : 0 < s) (hk : 0 ≤ K)
    (he : tasa α (2*Real.exp 1*K) ≤ η/4) :
    let Z := activaMenor M (Oblicuas.legal D)
    normaSitios A (fun S => Z S - Larga.prefijo η s Z S) ≤ Real.exp (-(3*η/4)*s) := by
  refine (colaTotal h hd hα hs hk η).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s : (0:ℝ) ≤ s)])

/-- Una vez que el logaritmo del prefijo corto cumple su reserva,
la cola de las prescripciones ya está pagada en la misma máscara. -/
theorem completa (h : Cotas A D M P C K α) (hd : Symmetric D)
    (hα : 0 ≤ α) (hs : 0 < s) (hk : 0 ≤ K)
    (he : tasa α (2*Real.exp 1*K) ≤ η/4) (hη : 0 < η) (hn : 2 ≤ η*s)
    (hz : ∀ T ⊆ A, 0 < Larga.prefijo η s (activaMenor M (Oblicuas.legal D)) T)
    (hl : normaSitios A (fun T => Real.log (Larga.prefijo η s
      (activaMenor M (Oblicuas.legal D)) T)) ≤ η*s/4) :
    Carga A (activaMenor M (Oblicuas.legal D)) s (η*s/4+1) := by
  have hδ : Real.exp (-η*s/2) ≤ 1/2 := by
    rw [neg_mul,neg_div,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((show (2:ℝ) ≤ η*s/2 + 1 by linarith).trans
      (Real.add_one_le_exp _))
  refine Larga.carga (R:=fun _ => 0) (r:=0) hη hl ?_ ?_ (colaTotal h hd hα hs hk η) ?_ ?_ ?_
  · simp [normaSitios,diferenciaActiva]
  · intro T ht
    simp [Real.exp_log (hz T ht)]
  · linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  · linarith
  · linarith

theorem primero (h : Cotas A D M P C K α) (hd : Symmetric D)
    {i : Sitio s} {T : Finset (Sitio s)} (hi : i ∉ T) (ht : T.card ≤ 1) :
    Saldo.defecto D P (activaMenor M (Oblicuas.legal D)) i T = 0 :=
  Saldo.ordenUno hd hi ht (h.activacion _ (Oblicuas.vacio D)).2 h.origen

end
end ReinasEmpareja.Mascara
