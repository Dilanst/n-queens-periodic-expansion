import ReinasComponentes.Fisica
namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}


variable {ι : Type} [DecidableEq ι]

theorem jetFinito (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) 0) :
    PowerSeries.mk (jet (fun z => ∏ i ∈ S, f i z)) =
      ∏ i ∈ S, PowerSeries.mk (jet (f i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    apply PowerSeries.ext
    intro j
    cases j with
    | zero => simp [jetCero]
    | succ j => simp [jetConstante,PowerSeries.coeff_one]
  | @insert i S h ih =>
    have hs : ∀ e ∈ S, AnalyticAt ℂ (f e) 0 :=
      fun e he => hf e (mem_insert_of_mem he)
    simp only [prod_insert h,← ih hs]
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_mk,jetProducto (hf i (mem_insert_self _ _))
      (Finset.analyticAt_prod (f:=f) S hs),PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]

/-- Una vez dados los grados locales, repartir los nombres de la derivada.
    Las permutaciones internas ya están en cada derivada local. -/
theorem jetConNombres [Fintype ι] (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (k : ℕ) :
    (k.factorial:ℂ) * jet (fun z => ∏ i, f i z) k =
      ∑ l ∈ finsuppAntidiag (univ : Finset ι) k,
        ∑ _ ∈ repartos (fun i => l i),
          ∏ i, ((l i).factorial:ℂ) * jet (f i) (l i) := by
  have q := congrArg (PowerSeries.coeff ℂ k) (jetFinito univ f (fun i _ => hf i))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod] at q
  simp only [PowerSeries.coeff_mk] at q
  rw [q,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have he : ∑ i, l i = k := (mem_finsuppAntidiag.mp hl).1
  have eq := cuentaRepartos (fun i => l i)
  rw [he] at eq
  rw [sum_const,nsmul_eq_mul,prod_mul_distrib,← mul_assoc,← eq]
  simp only [Nat.cast_mul,Nat.cast_prod]

/-- Ningún nombre se fuerza en el exponente, indexado por none. -/
def canales (P : ℂ → ℂ) (x : Finset ℕ → ℂ → ℂ) (Y : Atomos) :
    Option ↥Y → ℂ → ℂ
  | none => fun z => Complex.exp (P 0 - P z)
  | some i => fun z => x i.1 z - x i.1 0

theorem porCanales (P : ℂ → ℂ) (x : Finset ℕ → ℂ → ℂ) (Y : Atomos) :
    pieza P x Y = fun z => ∏ i, canales P x Y i z := by
  funext z
  rw [Fintype.prod_option,pieza,cambio,mul_comm]
  simp only [canales]
  exact congrArg (fun c => Complex.exp (P 0 - P z) * c)
    (Finset.prod_coe_sort (s:=Y) (f:=fun e => x e z - x e 0)).symm

def asignaciones (Y : Atomos) (k : ℕ) :=
  (finsuppAntidiag (univ : Finset (Option ↥Y)) k).filter
    (fun l => ∀ i : ↥Y, 0 < l (some i))

def repartida (P : ℂ → ℂ) (x : Finset ℕ → ℂ → ℂ) (Y : Atomos) (k : ℕ) :=
  ∑ l ∈ asignaciones Y k, ∑ _ ∈ repartos (fun i => l i),
    ∏ i, ((l i).factorial:ℂ) * jet (canales P x Y i) (l i)

theorem pesoConNombres (hp : AnalyticAt ℂ P 0)
    {Y : Atomos} (hx : ∀ e ∈ Y, AnalyticAt ℂ (x e) 0) (k : ℕ) :
    (k.factorial:ℂ) * jet (pieza P x Y) k = repartida P x Y k := by
  have hf (i : Option ↥Y) : AnalyticAt ℂ (canales P x Y i) 0 := by
    cases i with
    | none => exact (analyticAt_const.sub hp).cexp
    | some i => exact (hx _ i.2).sub analyticAt_const
  rw [porCanales,jetConNombres _ hf,repartida,asignaciones]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro l hl he
  have hno : ¬ ∀ i : ↥Y, 0 < l (some i) := fun hv => he (mem_filter.mpr ⟨hl,hv⟩)
  obtain ⟨i,hi⟩ := not_forall.mp hno
  have hh : l (some i) = 0 := Nat.eq_zero_of_not_pos hi
  refine sum_eq_zero fun t _ => ?_
  refine prod_eq_zero (mem_univ (some i)) ?_
  rw [hh,jetCero]
  simp [canales]

theorem recobraPieza (hp : AnalyticAt ℂ P 0)
    {Y : Atomos} (hx : ∀ e ∈ Y, AnalyticAt ℂ (x e) 0) (k : ℕ) :
    jet (pieza P x Y) k = repartida P x Y k / (k.factorial:ℂ) := by
  have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← pesoConNombres hp hx k, mul_comm, mul_div_cancel_right₀ _ hn]
end
end ReinasComponentes
