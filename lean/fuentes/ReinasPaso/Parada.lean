import ReinasPaso.ParadaMeta
import ReinasPaso.Historia
import ReinasPaso.Mascara
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n J t : ℕ} {a : Historia n} {π : OrdenFila n} {D : Datos n}

def recorrido (d : Datos n) (σ : OrdenFila n) : Recorrido n where
  ι := Historia n
  T := d.T
  s := tramoReal σ (d.F σ)
  padre := prevReal σ
  π := etiqueta σ (d.F σ) d.T
  p := d.p
  P := fun _ => pot d σ
  H := bueno d σ
  cubre := (salida σ (d.F σ) d.T).1
  sube := fun t _ => (salida σ (d.F σ) d.T).2.2.1 t
  origen := by
    rw [(salida σ (d.F σ) d.T).2.2.2]
    simp [pot,valorParado,potencialRuta]

def motor (d : ∀ n, Datos n) : OrdenMotor :=
  fun _ n => ordenUniforme (recorrido (d n)) (d n).p (fun _ => rfl)

theorem promedio (d : ∀ n, Datos n) (n J : ℕ) : OrdenMedia (motor d J n) = rara (d n) := by
  change (∑ π, pesoOrden n * excepcion (recorrido (d n) π)) = _
  rw [← mul_sum,pesoOrden,rara,div_eq_mul_inv,mul_comm]
  rfl

theorem porMascara (ha : a ∈ tramoReal π (D.F π) D.T) :
    masa (recorrido D π).π a = residualDe π a := by
  have hl : LegalEn (filasRuta π a.1) a.2 := (memTramo.mp ha).2.1.2
  rw [residualDe,←terminanMascara hl]
  unfold masa terminan terminaciones
  have h : ((soluciones n).filter fun x => (recorrido D π).π x = a) =
      ((soluciones n).filter fun x => ∀ i ∈ filasRuta π a.1, x i = a.2 i) := by
    exact filter_congr fun x _ => coincide ha x
  rw [h]

theorem fibra (ha : a ∈ tramoReal π (D.F π) D.T) :
    llegada (recorrido D π) a = residualDe π a * Real.exp (-pot D π a) := by
  rw [llegada,porMascara ha]; rfl

theorem costeSalida (ha : a ∈ tramoReal π (D.F π) D.T) (ht : D.T ≤ n) :
    residualDe π a ≤ (Nat.factorial (n-a.1) : ℝ) := by
  have hl : LegalEn (filasRuta π a.1) a.2 := (memTramo.mp ha).2.1.2
  rw [residualDe,←terminanMascara hl]
  have hc := (factorialResidual hl).2
  rw [tarjetaRuta π ((memTramo.mp ha).1.trans ht)] at hc
  exact hc

theorem filaReal (D : Datos n) (π : OrdenFila n) (t : ℕ) (a : Historia n) :
    fila (recorrido D π) t a =
      ∑ y ∈ hijosReales π (D.F π) t a, Real.exp (pot D π y - pot D π a) := by
  unfold fila
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  rw [mem_filter,hijosReales,mem_filter]
  rfl

theorem conserva (ha : a ∈ tramoReal π (D.F π) t) (h : D.F π a.1 a.2) :
    fila (recorrido D π) t a = 1 := by
  rw [filaReal]
  simp [fijo ha h]

theorem despliega (ha : a ∈ tramoReal π (D.F π) t) (h : ¬D.F π a.1 a.2) :
    fila (recorrido D π) t a = enlaceHijo D π t a.2 := by
  obtain ⟨he,hf⟩ := activo ha h
  rw [filaReal]
  rw [hf,sum_image]
  · subst t; rfl
  · intro x _ y _ heq
    exact congrArg Prod.snd heq

theorem unidad (n J : ℕ) (f L η : ℝ) (hL : 0 ≤ L) :
    RecorteHasta n J f L η 1 := by
  refine ⟨0,0,max 1 ((n:ℝ)^f),fun _ => 0,le_rfl,hL,le_max_right _ _,?_,?_,?_⟩
  · simp
  · refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,?_,?_,?_⟩
    · simp
    · intro i _
      simp only [range_zero,sum_empty,mayorante]
      positivity
    · simp
  · simpa using abs_nonneg η

theorem adapta {fuera L η δ b : ℝ} (hl : 0 ≤ L) (h : Local D J fuera L η δ b)
    (π : OrdenFila n) :
    let r := recorrido D π
    1 ≤ r.T ∧ r.T < n ∧
    (∀ t < r.T, ∀ j ∈ r.s t, RecorteHasta n J fuera L η (fila r t j)) ∧
    PrefijosBuenos r δ ∧ ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp b := by
  obtain ⟨ht,hn,hs⟩ := h
  obtain ⟨ha,hg,hb⟩ := hs π
  refine ⟨ht,hn,?_,?_,?_⟩
  · intro t hT a hA
    change a ∈ tramoReal π (D.F π) t at hA
    by_cases hF : D.F π a.1 a.2
    · rw [conserva hA hF]
      exact unidad n J fuera L η hl
    · rw [despliega hA hF]
      have he := (activo hA hF).1
      subst t
      exact ha _ hT _ (memTramo.mp hA).2.1 (memTramo.mp hA).2.2.1 hF
  · intro a hA hG
    change a ∈ tramoReal π (D.F π) D.T at hA
    change bueno D π a at hG
    have hh := (memTramo.mp hA).1.trans hn.le
    have hx : LegalEn (filasRuta π a.1) a.2 := (memTramo.mp hA).2.1.2
    refine ⟨filasRuta π a.1,a.2,(tarjetaRuta π hh).trans hG.1,
      fun x _ => coincide hA x,?_⟩
    rw [terminanMascara hx]
    exact hg _ hA hG
  · intro a hA hB
    change a ∈ tramoReal π (D.F π) D.T at hA
    rw [fibra hA]
    exact hb a hA hB

theorem motorFisico : LeyMotor := by
  intro d J lam cara fuera σ h
  obtain ⟨η,C,A,c,d₀,E,L,N,he,hC,hA,hc,hd,hE,hL,h⟩ := h
  refine ⟨motor d,fun n => rfl,η,C,A,c,d₀,E,L,N,he,hC,hA,hc,hd,hE,hL,?_⟩
  intro n hn hn'
  obtain ⟨hp,hl⟩ := h n hn hn'
  rw [promedio]
  exact ⟨hp,fun i _ _ => adapta hL hl i⟩

end
end ReinasPaso
