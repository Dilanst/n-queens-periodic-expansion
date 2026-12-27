import ReinasComponentes.Induccion
namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}


open PowerSeries
/-- Momento sin marca. h cuenta las filas axiales ya usadas por la selección. -/
def brutoW (h g : ℕ) : ℂ := (leeW (2*g) (expFis accionVW * inversoVW^h) : ℂ)

theorem brutoInicial (h : ℕ) : brutoW h 0 = 1 := by
  simp only [brutoW,leeW,Nat.mul_zero, coeff_zero_eq_constantCoeff_apply,
    map_mul,expInicial,map_pow,inversoVW,invInicial,one_mul,one_pow,wick_uno,Complex.ofReal_one]

theorem baseSinMarca {T : Atomos} (H : FondoAxial U L R C s) (hy : T ⊆ fibrasFila U L) :
    fuentePar false L R C T =
    if cabe U L T then expFis accionVW * inversoVW^(cuentaFila R T) else 0 := by
  have hr : ∀ i ∈ R, factorEn R C i = invEje (varV+varW) :=
    fun i hi => if_pos hi
  have hc : ∀ i ∈ C, factorEn R C i = invEje (varV-varW) := by
    intro i hi
    rw [factorEn, if_neg (Finset.disjoint_left.mp H.separa.symm hi),if_pos hi]
  have ho : ∀ i ∈ L, i ∉ R ∪ C → factorEn R C i = 1 := by
    intro i _ hi
    rw [factorEn, if_neg (fun h => hi (mem_union_left _ h)),
      if_neg (fun h => hi (mem_union_right _ h))]
  have hR : ∑ i ∈ R, usos T id i = cuentaFila R T := totalUsos T id R
  have hC : ∑ i ∈ C, usos T id i = cuentaFila R T := by
    rw [totalUsos]
    exact sum_congr rfl fun e he => (H.ejes e (hy he)).1.symm
  simp only [fuentePar,Bool.false_eq_true,if_false]
  split
  next ht =>
    rw [ReinasMarca.evaluaSitios,one_mul,zero_mul,add_zero,basePorFamilia
      (union_subset H.filas H.cols) H.separa hr hc ho hR hC ((usosFisicos H hy).mpr ht)]
    rfl
  next ht =>
    have hf := mt (usosFisicos H hy).mp ht
    push_neg at hf
    obtain ⟨i,hi,hei⟩ := hf
    rw [mataRepeticion (union_subset H.filas H.cols) _ _ _ hi hei,mul_zero]

theorem leeSinMarca {T : Atomos} (H : FondoAxial U L R C s) (hy : T ⊆ fibrasFila U L)
    (g : ℕ) : (leeW (2*g) (fuentePar false L R C T) : ℂ) =
      if cabe U L T then brutoW (cuentaFila R T) g else 0 := by
  rw [baseSinMarca H hy]
  split
  · rfl
  · simp only [leeW,map_zero,wick_cero,Complex.ofReal_zero]

def fondoW (b : Serie2) (k g : ℕ) :=
  ∑ h ∈ range (k+1), brutoW h g * b k h

/-- El corte h ≤ k se obtiene del orden de anulación de la pieza completa. -/
theorem sinDesdeBruta (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (k : ℕ) :
    ReinasUnica.lado false U L R C x P r k =
      fondoW (bruta U L x P (cuentaFila R) r) k := by
  funext g
  unfold fondoW bruta ReinasUnica.lado
  simp only [mul_sum]
  rw [sum_comm (s:=range (k+1))]
  have hsub : (fibrasFila U L).powerset ⊆ U.powerset :=
    powerset_mono.mpr (filter_subset _ _)
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun T hy => ?_
    have hY := mem_powerset.mp hy
    rw [leeSinMarca H hY]
    by_cases hc : cabe U L T
    · rw [if_pos hc]
      by_cases hk : cuentaFila R T ≤ k
      · rw [sum_eq_single_of_mem (cuentaFila R T) (mem_range.mpr (Nat.lt_succ_of_le hk)),
          if_pos ⟨hc,rfl⟩]
        intro j _ hj
        rw [if_neg (fun h => hj h.2.symm),mul_zero]
      · have hlt := (lt_of_not_ge hk).trans_le (cuentaPar H (seleccionCabe hc)).2
        rw [anulaPieza hp (fun e he => hx e (mem_powerset.mp (hsub hy) he)) k hlt]
        simp
    · simp [hc]
  · intro T _ hY
    have he : ¬cabe U L T := fun h => hY (mem_powerset.mpr (seleccionCabe h).1)
    simp [he]

def marcaWick (b : Serie2) (k g : ℕ) :=
  conContacto momento b k g - fondoW b k g

theorem unaDesdeBruta (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (k : ℕ) :
    ReinasUnica.lado true U L R C x P r k =
      marcaWick (bruta U L x P (cuentaFila R) r) k := by
  funext g
  unfold marcaWick
  rw [← extrae H hp hx,parteFisica,← sinDesdeBruta H hp hx,add_sub_cancel_left]

theorem marcaCero (b : Serie2) (k : ℕ) : marcaWick b k 0 = 0 := by
  simp only [marcaWick,conContacto,fondoW,brutoInicial,ReinasOperador.marca,
    momentoInicial,Complex.ofReal_one,sub_self]

theorem sinCero (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (g : ℕ) :
    fondoW (bruta U L x P (cuentaFila R) r) 0 g = brutoW 0 g := by
  rw [← sinDesdeBruta H hp hx]
  unfold ReinasUnica.lado
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · have hv : cabe U L ∅ := (cabeIff H).mpr ⟨empty_subset _,by simp⟩
    rw [leeSinMarca H (empty_subset _) g,if_pos hv]
    simp [cuentaFila,jetCero,pieza,cambio]
  · intro T hy hne
    rw [anulaPieza hp (fun e he => hx e (mem_filter.mp (mem_powerset.mp hy he)).1) 0
      (card_pos.mpr (nonempty_iff_ne_empty.mpr hne)),smul_zero,mul_zero]

theorem conCero (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (g : ℕ) :
    marcaWick (bruta U L x P (cuentaFila R) r) 0 g =
      (momento 0 g:ℂ) - brutoW 0 g := by
  rw [marcaWick,sinCero H hp hx,← extrae H hp hx,constanteLibre H hp hx]
  rfl

/-- El cotejo de las dos sumas físicas requiere sólo una tabla bruta.
    La lectura con una marca conserva los contactos de todas las líneas. -/
theorem cotejoBruto (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (N G : ℕ) :
    let b := bruta U L x (accion U x) (cuentaFila R) r
    ReinasUnica.Canon.cotejo M U L R C x r N G ↔
      Inserta N G (serieU M (N+3*G)) (fondoW b) ∧
      Une N G (serieV M (N+3*G)) (fondoW b) (marcaWick b) := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  dsimp only [ReinasUnica.Canon.cotejo]
  rw [funext (sinDesdeBruta H hp hx r), funext (unaDesdeBruta H hp hx r), leyesIff]
end
end ReinasComponentes
