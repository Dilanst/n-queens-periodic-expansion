import ReinasC2Fisica.Ancla
import ReinasCatalogo.Fuente
import ReinasCatalogo.Canonico

namespace ReinasC2Fisica.Ancla
open Finset Metric Filter ReinasDiscos.Ancla ReinasEtiquetas ReinasCatalogo
open ReinasCatalogo.Masa ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasComponentes.Llegada ReinasFibras.Hoja ReinasRamas.Capas
open ReinasOperador (Recorte costeIns insercionLocal)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 2600

variable {lam : ℝ} {d : ℕ} {A : ℝ}

def CotaNucleo : Prop :=
  ∀ (K ρ X : ℝ), 1 ≤ K → 1 ≤ X → X*ρ < 1 →
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {s : ℕ} (D : Fin s → Fin s → ℝ), Clase D K ρ →
      ∀ z : ℂ, ‖z‖ ≤ X → ∀ i j : Lado s,
      AnalyticAt ℂ (fun y => Canonico.libre (Canonico.axial D) y i j) z ∧
      ‖Canonico.libre (Canonico.axial D) z i j‖ ≤ B/s

def IdentidadWick : Prop :=
  ∀ {s : ℕ} (D : Fin s → Fin s → ℝ), (∀ i, ∑ j, D i j = 1) →
    (∀ j, ∑ i, D i j = 1) → ∀ q : ℕ,
    (∀ i j, AnalyticAt ℂ (fun z => Canonico.libre (Canonico.axial D) z i j) 0) →
    Comun.Germen q D (fun z => Piernas.S (fun _ : Lado s => (1:ℂ))
      (Canonico.libre (Canonico.axial D) z) (raiz D z) q)

theorem control (hn : CotaNucleo) (hi : IdentidadWick) (e : Escala lam) (hd : 2 ≤ e.R^d) :
    ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ᶠ s : ℕ in atTop, ∀ D : Fin s → Fin s → ℝ,
      Clase D e.C e.ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      GammaDisco D e.E E₀ := by
  by_cases hK : 1 ≤ e.C
  · have hr : 0 < e.R := by linarith only [e.hr,e.hR]
    have hR : 1 < e.R := by
      by_contra! h
      have hle := pow_le_one₀ hr.le h (n:=d)
      linarith
    have hE : 0 < e.E := hr.trans e.he
    have hX := hR.trans (e.he.trans e.hx)
    have hxρ := (mul_le_mul_of_nonneg_right e.hy.le e.hρ).trans_lt e.hg
    obtain ⟨B,hB,H⟩ := hn e.C e.ρ e.X hK hX.le hxρ
    let A : ℝ := 8*2*B
    have ha : 1 ≤ A := by dsimp [A]; linarith
    have hc : 0 < 4 * Exceso.coste A := mul_pos (by norm_num) (Exceso.positivo ha)
    let β := (4 * Exceso.coste A)⁻¹
    have hb : 0 < β := inv_pos.mpr hc
    have hg := (one_lt_div hE).mpr e.hx
    have heq := div_mul_cancel₀ e.X hE.ne'
    have hp : (e.X/e.E)*(e.E*e.ρ) < 1 := by rw [← mul_assoc,heq]; exact hxρ
    obtain ⟨δ,hδ,hδ'⟩ := exists_between
      (lt_min (show (0:ℝ) < 1 by norm_num) (sub_pos.mpr hg))
    have hw := lt_min_iff.mp hδ'
    obtain ⟨E₀,he₀,h⟩ := gammaDisco e.C e.ρ (show 1 < 1+δ by linarith)
      (show 0 < 1-δ from sub_pos.mpr hw.1) (by linarith)
      (show 1+δ < e.X/e.E by linarith only [hw.2]) (by linarith only [hw.2])
      hE hp hb ha (le_of_eq (mul_inv_cancel₀ hc.ne'))
    refine ⟨E₀,he₀,?_⟩
    filter_upwards [h] with s hs
    intro D hD hf hcol
    let L := Canonico.libre (Canonico.axial D)
    let F := fun z => Piernas.S (fun _ : Lado s => (1:ℂ)) (L z) (raiz D z) ⌊β*s⌋₊
    have hL := H D hD
    obtain ⟨⟨Ω,m,μ,hμ,⟨g⟩⟩,hdiv⟩ := hi D hf hcol ⌊β*s⌋₊
      (fun i j => (hL 0 (by rw [norm_zero];linarith) i j).1)
    have aux := @hs D hD Ω m μ hμ g F
    rw [heq] at aux
    refine aux ?_ hdiv ?_
    · have hy : e.Y^2 * e.ρ^2 < 1 := by
        rw [← mul_pow]
        have hY : 0 < e.Y := by linarith only [hX,e.hy]
        nlinarith [e.hg,mul_nonneg hY.le e.hρ]
      intro z hz
      have hz' : ‖z‖ ≤ e.X := by simpa using hz
      have hmem : closedBall (0:ℂ) e.Y ∈ 𝓝 z :=
        mem_of_superset (isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) e.Y by
          simpa using hz'.trans_lt e.hy)) ball_subset_closedBall
      have hdet : AnalyticAt ℂ (raiz D) z :=
        ((logRaizAnalitico hD hy).analyticAt hmem).cexp
      exact (Piernas.regularS (w:=fun _ : ℂ => fun _ : Lado s => (1:ℂ))
        (K:=L) (D:=raiz D) (fun _ => analyticAt_const)
        (fun i j => (hL z hz' i j).1) hdet ⌊β*s⌋₊).differentiableAt.differentiableWithinAt
    intro z hz
    refine Piernas.acopla (fun _ : Lado s => (1:ℂ)) (L z) (raiz D z) _ s
      (B:=2) (C:=B) (by norm_num) (by linarith) ?_ (fun i j => (hL z hz i j).2)
    simp [Lado,two_mul]
  exact ⟨1,one_pos,Eventually.of_forall fun _ _ hD => (hK hD.uno).elim⟩

theorem anclada (hn : CotaNucleo) (hi : IdentidadWick) (a : Escala lam) (J : ℕ) (hA : 0 ≤ A)
    (hAK : constanteRecorte a.c A J ≤ tope a J)
    (hK : techo a.C a.E a.ρ + 1 + a.W ≤ tope a J)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Atomos} {w : Finset ℕ → ℝ} {L : Finset ℕ}
      (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ) (f g : Fin s → ℝ) (q V : ℝ),
    a.c * (n:ℝ) ≤ s → Clase D a.C a.ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
    (∀ i j, H.entrada i j = f i * g j * D i j) →
    (∏ v ∈ H.V, w {v}) * ((∏ i, f i) * ∏ j, g j) = Real.exp q →
    ∀ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 a.R) → P 0 = 0 →
    P 1 = ((V-q-logUnif s : ℝ):ℂ) →
    (∀ z ∈ closedBall (0:ℂ) a.R, ‖P z‖ ≤ a.W) →
    Recorte (ordenInsercion J n) J A s (fun i =>
      ‖coefGermen (desfase (polDisco D) P) i‖ * (2*a.r)^(i+1)) →
    ReinasRamas.Llegada.Corta a d n J U w L V := by
  obtain ⟨E₀,_,h⟩ := control hn hi a hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop a.hc
  filter_upwards [ht.eventually_ge_atTop (N:ℝ),
    ReinasC2Filas.Hojas.hoja a J E₀ hA hAK hK hC hd] with n hn he
  intro s U w L H D f g q V hs hD hf hj hfg hq
  have hh : (N:ℝ) ≤ (s:ℝ) := hn.trans hs
  have hNs : N ≤ s := by exact_mod_cast hh
  exact he H D f g q V hs hD hf hj hfg hq (hN s hNs D hD hf hj)

end
end ReinasC2Fisica.Ancla
