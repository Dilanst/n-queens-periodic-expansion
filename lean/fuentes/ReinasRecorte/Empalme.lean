import ReinasRecorte.Germen
import ReinasRecorte.Palabras
import ReinasRecorte.Marcas

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- La linealidad se usa en diferencias de potenciales, también en el punto
    singular del cociente dividido. -/
theorem colaDiferencia {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) : colaGermen (fun z => f z - g z) k =
      fun z => colaGermen f k z - colaGermen g k z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [colaGermen, ih]
    funext z
    by_cases hz : z = 0
    · subst z
      simp only [dslope_same]
      exact deriv_sub (regularCola hf k) (regularCola hg k)
    · apply mul_left_cancel₀ hz
      rw [mul_sub]
      have h (u : ℂ → ℂ) : z * dslope u 0 z = u z - u 0 := by
        simpa using sub_smul_dslope u 0 z
      rw [h,h,h]
      ring

def relativo (P L : ℂ → ℂ) (z : ℂ) := (P z - P 0) - (L z - L 0)

theorem separaCoef {Z P L : ℂ → ℂ} (hz : AnalyticAt ℂ Z 0) (hp : AnalyticAt ℂ P 0)
    (hl : AnalyticAt ℂ L 0) (hn : Z 0 ≠ 0) (a : ℕ) :
    coefGermen (desfase Z P) a =
      coefGermen (desfase Z L) a - coefGermen (relativo P L) a := by
  have hc : AnalyticAt ℂ (fun z => Z z / Z 0) 0 := hz.div analyticAt_const hn
  have h₁ : AnalyticAt ℂ (desfase Z L) 0 :=
    (hc.clog (by simp [div_self hn])).sub (hl.sub analyticAt_const)
  have h₂ : AnalyticAt ℂ (relativo P L) 0 :=
    (hp.sub analyticAt_const).sub (hl.sub analyticAt_const)
  have h₃ : desfase Z P = fun z => desfase Z L z - relativo P L z := by
    funext z
    unfold desfase relativo
    ring
  unfold coefGermen
  rw [h₃,colaDiferencia h₁ h₂]

/-- Dos igualdades de coeficientes con la misma parte estacionaria L.
    La primera usa pesos de torres a tamaño entero. La segunda sólo usa
    la lista formal truncada. El error total no es una entrada. -/
def Apertura (Z P : ℂ → ℂ) (r b C : ℝ) (J n : ℕ) : Prop :=
  let N := ordenInsercion J n
  ∃ (s : ℕ) (L : ℂ → ℂ) (W : ℕ → Palabras) (R : ℕ → ℕ → ℂ),
    b*(n:ℝ) ≤ (s:ℝ) ∧ 0 < s ∧ N ≤ s ∧ AnalyticAt ℂ L 0 ∧
    Complex.exp (P 0) = Z 0 ∧
    (∀ a < N, Admisible (W a) a s) ∧ DatosCoste N J C s R ∧
    (∀ a < N, ((2*r)^(a+1)) • coefGermen (desfase Z L) a = valorTorres (W a) s) ∧
    (∀ a < N, (∑ k ∈ range (gradoAux N J + 1), ((1/(s:ℝ))^k) • tablaIns (W a) k) =
      ((2*r)^(a+1)) • coefGermen (relativo P L) a + ∑ i ∈ range (costeMax N J-J), R i a)

theorem aperturaRecorta {Z P : ℂ → ℂ} {r b C : ℝ} {J n : ℕ}
    (hC : 0 ≤ C) (hz : AnalyticAt ℂ Z 0) (hp : AnalyticAt ℂ P 0)
    (h : Apertura Z P r b C J n) : RecorteMascara Z P r b (baseCoste C) J n := by
  obtain ⟨s,L,W,R,hb,hs,hN,hl,h0,hw,hr,hF,hg⟩ := h
  obtain ⟨G,hd,he,hdiv⟩ := germenLocal hz hp h0 (ordenInsercion J n)
  refine ⟨s,coefGermen (desfase Z P),G,hb,hd,he,hdiv,?_⟩
  apply recorteFirmado (F := fun a => valorIns (W a)) (g := fun a => tablaIns (W a))
    (fun a ha => palabrasAdmisibles ha (hw a ha)) (cotaDeCostes hC (by positivity) hr)
  intro a ha
  have hn : Z 0 ≠ 0 := by rw [← h0]; exact Complex.exp_ne_zero _
  rw [separaCoef (L := L) hz hp hl hn, smul_sub, hF a ha,
    valorEnFondo (hw a ha) (lt_of_lt_of_le ha hN), hg a ha]
  abel

theorem analiticaParticion (U : Finset (Finset ℕ)) (L : Finset ℕ)
    {w : Finset ℕ → ℂ → ℂ} (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0) :
    AnalyticAt ℂ (particionMascara U w L) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have h : ∀ᶠ z in 𝓝 (0:ℂ), ∀ e ∈ U, DifferentiableAt ℂ (w e) z :=
    (eventually_all_finset U).mpr fun e he =>
      Complex.analyticAt_iff_eventually_differentiableAt.mp (hw e he)
  filter_upwards [h] with z hz
  unfold particionMascara Zfila
  apply DifferentiableAt.sum (A := fun X : Finset (Finset ℕ) => fun x => ∏ e ∈ X, w e x)
  intro X hX
  apply DifferentiableAt.finset_prod (f := w)
  exact fun e he => hz e (mem_filter.mp ((enFamilia.mp hX).1 he)).1

theorem analiticaDisco {P : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : DifferentiableOn ℂ P (Metric.closedBall 0 (2*r))) : AnalyticAt ℂ P 0 := by
  exact h.analyticAt (Metric.closedBall_mem_nhds _ (by positivity))

def EntradaApertura (n J p : ℕ) (b A B : ℝ) (U : Finset (Finset ℕ)) (L : Finset ℕ)
    (j : ℕ) (w F : Finset ℕ → ℂ → ℂ) : Prop :=
  ∃ M C r : ℝ, M * Real.exp C ≤ B ∧ CaminoMascara U L j w F M C r p ∧
    (∀ e ∈ U, AnalyticAt ℂ (w e) 0) ∧
    Apertura (particionMascara U w L) (F L) r b A J n ∧
    ∀ e ∈ ramaFila U L j, Apertura (particionMascara U w (L \ e)) (F (L \ e)) r b A J n

theorem mascaraComun {n J p j : ℕ} {b A B : ℝ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
    {w F : Finset ℕ → ℂ → ℂ} (ha : 0 ≤ A) (h : EntradaApertura n J p b A B U L j w F) :
    EntradaMascara n J p b (baseCoste A) B U L j w F := by
  obtain ⟨M,C,r,hB,hc,hw,hf,he⟩ := h
  refine ⟨M,C,r,hB,hc,aperturaRecorta ha (analiticaParticion _ _ hw)
    (analiticaDisco hc.1 hc.2.1.1) hf,?_⟩
  exact fun e hmem => aperturaRecorta ha (analiticaParticion _ _ hw)
    (analiticaDisco hc.1 (hc.2.1.2.1 e hmem).2) (he e hmem)

end
end ReinasRecorte
