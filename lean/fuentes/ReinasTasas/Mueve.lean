import ReinasTasas.Cola
import ReinasTasas.Escalas

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- El mismo recinto vale en ambas direcciones. -/
def Cerca (i j k : ℕ) (b : ℝ) : Prop :=
  ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ →
          |P i m b ρ π t z - P j m b ρ π t z| ≤ A / (n:ℝ)^k

theorem simetria {i j k : ℕ} {b : ℝ} (h : Cerca i j k b) : Cerca j i k b := by
  obtain ⟨A,r,hA,hr,h⟩ := h
  refine ⟨A,r,hA,hr,fun ρ hρ hr' => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ hr'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := ha m hm
  refine ⟨N,fun n hn h0 π t ht z hz hd => ?_⟩
  rw [abs_sub_comm]
  exact hN n hn h0 π t ht z hz hd

theorem cambiaFila {i j : ℕ} (hc : ∀ b : ℝ, 0 < b → b < 1 → Cerca i j 4 b)
    (hf : FilaCuarta i) : FilaCuarta j := by
  intro b hb hb1
  obtain ⟨A,r,hA,hr,h⟩ := hc b hb hb1
  obtain ⟨r',hr',h'⟩ := hf b hb hb1
  refine ⟨min r r',lt_min hr hr',fun ρ hρ hρ' => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨a',ha'⟩ := h' ρ hρ (le_min_iff.mp hρ').2
  refine ⟨max a a',fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := ha m (by omega)
  obtain ⟨C,hC,N',hN'⟩ := ha' m (by omega)
  obtain ⟨L,hL⟩ := saltoPequeno hρ
  refine ⟨Real.exp (2*A) * (2*A) * (1+C) + C,by positivity,N+N'+L,?_⟩
  intro n hn hp π t ht htb z hz hs hd
  have hd' : totalTC (Dfis m n) π t z < ρ := hd
  have hh := hN n (by omega) hp π
  have hx := hN' n (by omega) hp π t ht htb z hz hs hd
  have hy := hh t htb.le z hz (by linarith only [hd',hρ])
  have h1 : 1 ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hp)
  let d := 2*A/(n:ℝ)^4
  unfold fila at hx ⊢
  refine (perturba _ _ _ (by positivity) (show 0 ≤ d by unfold d; positivity) hx ?_).trans ?_
  · intro k hk
    obtain ⟨hlegal,hdc⟩ := hija ht hz hd' (hL n (by omega) hp) hk
    have hv := hh (t+1) htb _ hlegal hdc
    rw [abs_sub_comm,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hv hy).trans_eq (by unfold d;ring))
  · have he := Real.exp_le_exp.mpr (show d ≤ 2*A from div_le_self (by positivity) h1)
    have hl := div_le_self hC h1
    calc
      _ ≤ Real.exp (2*A) * d * (1+C) + C/(n:ℝ)^4 := by
        unfold d at *
        gcongr
      _ = _ := by unfold d; ring

/-- Se elige el umbral de α antes de J. -/
def CorteFijo (i : ℕ) (M α b : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r → b + ρ/b < α →
    ∃ a : ℕ, ∀ m ≥ a, ∃ C : ℝ, 0 ≤ C ∧
      LlegadaFisica Λlazos i m b ρ α M (fun n => C / (n:ℝ)^3)

theorem cambiaCorte {i j : ℕ} {M α b : ℝ}
    (hc : Cerca i j 3 b) (hf : CorteFijo i M α b) : CorteFijo j M α b := by
  obtain ⟨A,r,hA,hr,h⟩ := hc
  obtain ⟨r',hr',h'⟩ := hf
  refine ⟨min r r',lt_min hr hr',fun ρ hρ hρ' hs => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨a',ha'⟩ := h' ρ hρ (le_min_iff.mp hρ').2 hs
  refine ⟨max a a',fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := ha m (by omega)
  obtain ⟨C,hC,N',hN'⟩ := ha' m (by omega)
  refine ⟨A+C,by positivity,max N N',?_⟩
  intro n hn hp π z hz hd hco hba
  have hd' : totalTC (Dfis m n) π (parada b n) z < ρ := hd
  have hq := hN n (by omega) hp π (parada b n) le_rfl z hz (by linarith only [hd',hρ])
  refine ampliar (hN' n (by omega) hp π z hz hd hco hba) ?_
  dsimp only
  rw [add_div]
  exact add_le_add hq le_rfl

/-- B5 a grado tres basta para el mismo juego de tasas, fijado antes de J. -/
theorem pasoDeTres (h : FilaCuarta 3) : LeyPasoFis Λlazos 1 1 1 0 := by
  intro J hJ b hb hb1
  have hj : 3 ≤ J := by
    have hw := hJ.2.2.2.2
    norm_num at hw
    exact_mod_cast (show (3:ℝ) ≤ (J:ℝ) by linarith)
  have hu : FilaCuarta J := cambiaFila (i:=3) (j:=J)
    (fun _ h₁ h₂ => simetria (i:=J) (j:=3) (k:=4) (cola h₁ h₂ hj)) h
  exact aRecorte hu hb hb1

/-- El radio de descarga de la llegada es el de grado dos y precede a J. -/
theorem llegadaDeDos (h : LlegaTres 2) : LeyLlegadaFis Λlazos 1 1 1 0 := by
  intro M hM
  obtain ⟨a,ha,H⟩ := h M hM
  refine ⟨a,ha,fun α hα hα' J hJ b hb hb1 => ?_⟩
  have hc : Cerca 2 J 3 b := simetria (i:=J) (j:=2) (k:=3) (cola hb hb1 hJ.1)
  obtain ⟨r,hr,hf⟩ := cambiaCorte hc (M:=M) (α:=α) (H α hα hα' b hb hb1)
  refine ⟨r,hr,fun ρ hρ hr' hs => ?_⟩
  obtain ⟨m₀,hm₀⟩ := hf ρ hρ hr' hs
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨C,hC,N,hN⟩ := hm₀ m hm
  refine ⟨C,1,hC,one_pos,N,?_⟩
  intro n hn h0 π z hz hd hco hba
  refine ampliar (hN n hn h0 π z hz hd hco hba) ?_
  rw [sub_self,abs_zero,zero_add]
  exact (by simpa only [mul_one,← mul_div_assoc] using
    (mul_le_mul_of_nonneg_left (pisoCoste (J:=J) h0 1 1 0 1) hC))

theorem conLasMismasTasas (hf : FilaCuarta 3) (hl : LlegaTres 2) : LeyTasasFisicas :=
  ⟨1,1,1,0,one_pos,one_pos,one_pos,pasoDeTres hf,llegadaDeDos hl⟩

/-- Necesidad además de suficiencia. Los dos controles a grado fijo
no refuerzan la hipótesis física. -/
theorem tasasIff : LeyTasasFisicas ↔ FilaCuarta 3 ∧ LlegaTres 2 := by
  refine ⟨?_,fun h => conLasMismasTasas h.1 h.2⟩
  rintro ⟨lam,cara,fuera,σ,hl,hc,hf,h1,h2⟩
  obtain ⟨J,hJ⟩ := escogeJ 2 σ hl hc hf
  have hJ' : Suficiente 2 (J+1) lam cara fuera σ := by
    obtain ⟨hj,hk,ha,hb,hd⟩ := hJ
    refine ⟨by omega,by omega,?_,?_,?_⟩ <;> rw [Nat.cast_add, Nat.cast_one] <;> linarith
  have hj : 3 ≤ J+1 := Nat.succ_le_succ hJ.1
  constructor
  · exact cambiaFila (i:=J+1) (j:=3) (fun _ hb hb1 => cola hb hb1 hj) (deRecorte h1 hJ')
  · intro M hM
    obtain ⟨a,ha,H⟩ := deCoste h2 hJ M hM
    exact ⟨a,ha,fun α hα hα' b hb hb1 =>
      cambiaCorte (i:=J) (j:=2) (M:=M) (α:=α) (cola hb hb1 hJ.1) (H α hα hα' b hb hb1)⟩

theorem c2Fijo (hf : FilaCuarta 3) (hl : LlegaTres 2) (hd : LeyFilasEstacionarias) :
    ObjetivoFinal := c2Fisico (conLasMismasTasas hf hl) hd

end
end ReinasTasas
