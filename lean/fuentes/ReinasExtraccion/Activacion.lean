import ReinasExtraccion.Cubiertas
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000


theorem jetNulo (k : ℕ) : jet (fun _ => 0) k = 0 := by
  simpa using jetEscala (f := fun _ => 0) 0 analyticAt_const k

theorem jetFinito {ι : Type} (T : Finset ι) (F : ι → ℂ → ℂ)
    (hf : ∀ i ∈ T, AnalyticAt ℂ (F i) 0) (k : ℕ) :
    jet (fun z => ∑ i ∈ T, F i z) k = ∑ i ∈ T, jet (F i) k := by
  induction T using Finset.induction_on with
  | empty => simp [jetNulo]
  | @insert i T hi ih =>
    have ht : ∀ j ∈ T, AnalyticAt ℂ (F j) 0 := fun j hj => hf j (mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [jetSuma (hf i (mem_insert_self _ _)) (Finset.analyticAt_sum (f:=F) T ht),ih ht]

variable {U Y : Atomos} {L : Finset ℕ} {P : ℂ → ℂ} {w : Finset ℕ → ℂ → ℂ}

theorem cambioAnalitico (hw : ∀ e ∈ Y, AnalyticAt ℂ (w e) 0) :
    AnalyticAt ℂ (cambio w Y) 0 :=
  Finset.analyticAt_prod (f := fun e z => w e z - w e 0) Y
    (fun e he => (hw e he).sub analyticAt_const)

theorem anulaCambio (hw : ∀ e ∈ Y, AnalyticAt ℂ (w e) 0) (k : ℕ) (hk : k < Y.card) :
    jet (cambio w Y) k = 0 := by
  induction Y using Finset.induction_on generalizing k with
  | empty => simp at hk
  | @insert e Y he ih =>
    rw [Finset.card_insert_of_not_mem he] at hk
    have hy : ∀ f ∈ Y, AnalyticAt ℂ (w f) 0 := fun f hf => hw f (mem_insert_of_mem hf)
    have h : cambio w (insert e Y) = fun z => (w e z - w e 0) * cambio w Y z := by
      funext z
      simp only [cambio, prod_insert he]
    have hd : AnalyticAt ℂ (fun z => w e z - w e 0) 0 :=
      (hw e (mem_insert_self _ _)).sub analyticAt_const
    rw [h,jetProducto hd (cambioAnalitico hy)]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    by_cases hz : i = 0
    · subst i; simp [jetCero]
    rw [ih hy _ (by omega),mul_zero]

def pieza (P : ℂ → ℂ) (w : Finset ℕ → ℂ → ℂ) (Y : Atomos) (z : ℂ) :=
  cambio w Y z * Complex.exp (P 0 - P z)

theorem piezaAnalitica (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ Y, AnalyticAt ℂ (w e) 0) : AnalyticAt ℂ (pieza P w Y) 0 :=
  (cambioAnalitico hw).mul ((analyticAt_const.sub hp).cexp)

theorem anulaPieza (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ Y, AnalyticAt ℂ (w e) 0) (k : ℕ) (hk : k < Y.card) :
    jet (pieza P w Y) k = 0 := by
  have hf : AnalyticAt ℂ (fun z => Complex.exp (P 0 - P z)) 0 :=
    (analyticAt_const.sub hp).cexp
  unfold pieza
  rw [jetProducto (cambioAnalitico hw) hf]
  exact sum_eq_zero fun i hi => by
    rw [anulaCambio hw i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt hk),zero_mul]

/-- Fórmula del menor sobre la máscara real, previa al logaritmo.
    No se divide por la amplitud de ningún átomo. -/
theorem jetDeParticion (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hn : particionMascara U w L 0 ≠ 0) (k : ℕ) :
    jet (fun z => Complex.exp (desfase (particionMascara U w L) P z)) k =
      ∑ Y ∈ U.powerset, (ultimas U L (fun e => w e 0) Y / particionMascara U w L 0) *
        jet (pieza P w Y) k := by
  let Z := particionMascara U w L
  let c := fun Y => ultimas U L (fun e => w e 0) Y / Z 0
  have hz : AnalyticAt ℂ Z 0 := analiticaParticion U L hw
  have eq : (fun z => Complex.exp (desfase Z P z)) =ᶠ[𝓝 0]
      (fun z => ∑ Y ∈ U.powerset, c Y * pieza P w Y z) := by
    filter_upwards [hz.continuousAt.eventually_ne hn] with z hne
    change Complex.exp (Complex.log (Z z / Z 0) - (P z - P 0)) = _
    rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_log (div_ne_zero hne hn),neg_sub]
    have hh : Z z = _ := particionAbierta U L w z
    rw [hh,Finset.sum_div,sum_mul]
    refine sum_congr rfl fun Y _ => ?_
    unfold c pieza
    ring
  have hm (Y) (hy : Y ∈ U.powerset) : AnalyticAt ℂ (pieza P w Y) 0 :=
    piezaAnalitica hp (fun e he => hw e (mem_powerset.mp hy he))
  rw [jetCongr eq,jetFinito U.powerset (fun Y z => c Y * pieza P w Y z)
    (fun Y hy => analyticAt_const.mul (hm Y hy))]
  exact sum_congr rfl fun Y hy => jetEscala (c Y) (hm Y hy) k

def bruta (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ) (P : ℂ → ℂ)
    (cuenta : Atomos → ℕ) (r : ℝ) (k h : ℕ) : ℂ :=
  ∑ Y ∈ U.powerset, if cabe U L Y ∧ cuenta Y = h then
    ((2*r)^k) • jet (pieza P w Y) k else 0

def Complementos (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (cuenta : Atomos → ℕ) (s N : ℕ) := ∀ Y, cabe U L Y → Y.card ≤ N →
      Zfila U (libre L Y) (fun e => w e 0) / particionMascara U w L 0 =
        ((fondo s (cuenta Y) / fondo s 0 : ℝ) : ℂ)

theorem porNumeroDeEjes {cuenta : Atomos → ℕ} {s N : ℕ}
    (hp : AnalyticAt ℂ P 0) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hv : ∀ e ∈ U, e.Nonempty) (hn : particionMascara U w L 0 ≠ 0)
    (hc : ∀ Y, cabe U L Y → cuenta Y ≤ Y.card)
    (hb : Complementos U L w cuenta s N) (r : ℝ) (k : ℕ) (hk : k ≤ N) :
    ((2*r)^k) • jet (fun z => Complex.exp (desfase (particionMascara U w L) P z)) k =
      ∑ h ∈ range (k+1), (fondo s h / fondo s 0) • bruta U L w P cuenta r k h := by
  rw [jetDeParticion hp hw hn]
  unfold bruta
  simp_rw [Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Y hy => ?_
  rw [trasBorrado hv]
  by_cases h : cabe U L Y
  · rw [if_pos h]
    by_cases ht : Y.card ≤ k
    · have hh : cuenta Y ∈ range (k+1) := mem_range.mpr (by have := hc Y h; omega)
      rw [sum_eq_single_of_mem (cuenta Y) hh]
      · rw [if_pos ⟨h,rfl⟩,hb Y h (ht.trans hk)]
        simp only [Complex.real_smul]
        ring
      · intro i _ hi
        rw [if_neg (fun hm => hi hm.2.symm),smul_zero]
    · rw [anulaPieza hp (fun e he => hw e (mem_powerset.mp hy he)) k (lt_of_not_ge ht)]
      simp
  · simp [h]


end
end ReinasExtraccion
