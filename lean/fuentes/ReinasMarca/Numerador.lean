import ReinasMarca.Momento
import ReinasMarca.Sitios
import ReinasCorrespondencia.Motor

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open ReinasRecorte ReinasInserta ReinasExtraccion ReinasCorrespondencia

variable {U Y : Atomos} {L R C : Finset ℕ} {s : ℕ}
    {P : ℂ → ℂ} {x : Finset ℕ → ℂ → ℂ}

def mitad : Formal := esc (1/2)
theorem dosMitades : 2 * mitad = 1 := by
  unfold mitad
  rw [← show esc 2 = (2:Formal) by rw [show (2:ℝ) = 1+1 by norm_num,map_add,map_one,one_add_one_eq_two],← map_mul]
  norm_num

def factorEn (R C : Finset ℕ) (i : ℕ) : Formal :=
  if i ∈ R then invEje (varV+varW) else if i ∈ C then invEje (varV-varW) else 1

/-- El peso de un subconjunto se calcula antes de promediar. Todavía no
    hay un test de compatibilidad ni un multiplicador factorial. -/
def fuente (L R C : Finset ℕ) (Y : Atomos) :=
  expFis accionVW * evaluaSitios L (R ∪ C) (usos Y id) (factorEn R C)
    (mitad*(invEje (varV+varW)+invEje (varV-varW))) (PowerSeries.X^2 * mitad)

theorem porSitio (H : FondoAxial U L R C s) (hy : Y ⊆ fibrasFila U L) :
    fuente L R C Y = if cabe U L Y then
      integrando (cuentaFila R Y) -
      PowerSeries.X^2 * ((cuentaFila R Y:Formal) * integrando (cuentaFila R Y))
      else 0 := by
  have hr : ∀ i ∈ R, factorEn R C i = invEje (varV+varW) :=
    fun i hi => if_pos hi
  have hc : ∀ i ∈ C, factorEn R C i = invEje (varV-varW) := by
    intro i hi
    rw [factorEn, if_neg (Finset.disjoint_left.mp H.separa.symm hi),if_pos hi]
  have ho : ∀ i ∈ L, i ∉ R ∪ C → factorEn R C i = 1 := by
    intro i _ hi
    rw [factorEn, if_neg (fun h => hi (mem_union_left _ h)),
      if_neg (fun h => hi (mem_union_right _ h))]
  rw [fuente,marcaDelExterior H hy hr hc ho (invDerecho _) (invDerecho _) dosMitades sumaEjes]
  split
  · unfold integrando inversoVW
    ring
  · exact mul_zero _

theorem leeSitio (H : FondoAxial U L R C s) (hy : Y ⊆ fibrasFila U L) (g : ℕ) :
    leeW (2*g) (fuente L R C Y) = if cabe U L Y then
      ReinasOperador.marca momento (cuentaFila R Y) g else 0 := by
  rw [porSitio H hy]
  split
  · exact leeContacto _ _
  · rw [leeW,map_zero,wick_cero]

def numerador (U : Atomos) (L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r : ℝ) (k g : ℕ) : ℂ :=
  ∑ Y ∈ (fibrasFila U L).powerset, (leeW (2*g) (fuente L R C Y):ℂ) *
    (((2*r)^k) • jet (pieza P x Y) k)

theorem extrae (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (k : ℕ) :
    numerador U L R C x P r k =
      conContacto momento (bruta U L x P (cuentaFila R) r) k := by
  funext g
  unfold conContacto bruta numerador
  simp only [mul_sum]
  rw [sum_comm (s:=range (k+1))]
  have hsub : (fibrasFila U L).powerset ⊆ U.powerset :=
    powerset_mono.mpr (filter_subset _ _)
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun Y hy => ?_
    have hY := mem_powerset.mp hy
    rw [leeSitio H hY]
    by_cases hc : cabe U L Y
    · rw [if_pos hc]
      by_cases hk : cuentaFila R Y ≤ k
      · rw [sum_eq_single_of_mem (cuentaFila R Y) (mem_range.mpr (Nat.lt_succ_of_le hk)),
          if_pos ⟨hc,rfl⟩]
        intro j _ hj
        rw [if_neg (fun h => hj h.2.symm),mul_zero]
      · have hlt := (lt_of_not_ge hk).trans_le (cuentaPar H (seleccionCabe hc)).2
        rw [anulaPieza hp (fun e he => hx e (mem_powerset.mp (hsub hy) he)) k hlt]
        simp
    · simp [hc]
  · intro Y _ hY
    have he : ¬cabe U L Y := fun h => hY (mem_powerset.mpr (seleccionCabe h).1)
    simp [he]

theorem constanteLibre (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) :
    numerador U L R C x P r 0 = libreFactor momento := by
  funext g
  unfold numerador
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · have hv : cabe U L ∅ := (cabeIff H).mpr ⟨empty_subset _,by simp⟩
    rw [leeSitio H (empty_subset _) g,if_pos hv]
    cases g <;> simp [cuentaFila,jetCero,pieza,cambio,ReinasOperador.marca,libreFactor]
  · intro Y hy hne
    rw [anulaPieza hp (fun e he => hx e (mem_filter.mp (mem_powerset.mp hy he)).1) 0
      (card_pos.mpr (nonempty_iff_ne_empty.mpr hne)),smul_zero,mul_zero]

theorem factorialFisico (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (k : ℕ) :
    numerador U L R C x P r k = estrella (numerador U L R C x P r 0)
      (brutaG (bruta U L x P (cuentaFila R) r) k) := by
  rw [constanteLibre H hp hx,extrae H hp hx,identificaContacto recurrencia]

end
end ReinasMarca
