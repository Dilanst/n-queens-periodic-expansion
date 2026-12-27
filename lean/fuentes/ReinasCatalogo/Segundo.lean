import ReinasCatalogo.Lectura
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! El coeficiente cuadrático en cada menor. Doble cuenta con una
casilla marcada y lectura del determinante por los modos axiales. -/
namespace ReinasCatalogo.Segundo
open ReinasExtraccion ReinasComponentes.Llegada ReinasCatalogo.Lectura
open ReinasDiscos.Ancla Finset
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2000

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)
abbrev Sit (k : ℕ) := Fin k × Fin k

def pares (k : ℕ) := (parciales k).filter (fun U => U.card = 2)

def fuera (x : Sit k) := univ.filter (fun y : Sit k => y.1 ≠ x.1 ∧ y.2 ≠ x.2)

theorem admite {x y : Sit k} (h : x ≠ y) :
    {x,y} ∈ pares k ↔ y ∈ fuera x := by
  simp only [pares,parciales,mem_filter,mem_powerset,subset_univ,true_and,
    card_pair h,and_true,fuera,mem_univ,ejesLibres,coe_insert,coe_singleton,Set.injOn_pair]
  exact ⟨fun ⟨a,b⟩ => ⟨fun e => h (a e.symm),fun e => h (b e.symm)⟩,
    fun ⟨a,b⟩ => ⟨fun e => (a e.symm).elim,fun e => (b e.symm).elim⟩⟩

theorem marcado (x : Sit k) :
    (∑ U ∈ pares k with x ∈ U, ∏ e ∈ U, centrada Y e) =
      centrada Y x * ∑ y ∈ fuera x, centrada Y y := by
  have distinto (y : Sit k) (hy : y ∈ fuera x) : x ≠ y := by
    intro he; exact (mem_filter.mp hy).2.1 (congrArg Prod.fst he.symm)
  rw [mul_sum]
  symm
  refine sum_bij (fun y _ => ({x,y} : Finset _)) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨(admite (distinto y hy)).mpr hy,mem_insert_self _ _⟩
  · intro y hy z _ he
    change ({x,y}:Finset _) = {x,z} at he
    have hm : y ∈ ({x,z}: Finset _) := by rw [←he];simp
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (distinto y hy).symm)
  · intro U hU
    obtain ⟨hp,hx⟩ := mem_filter.mp hU
    obtain ⟨y,z,hy,rfl⟩ := card_eq_two.mp (mem_filter.mp hp).2
    rcases mem_insert.mp hx with rfl|h
    · exact ⟨z,(admite hy).mp hp,rfl⟩
    · obtain rfl := mem_singleton.mp h
      rw [pair_comm] at hp
      exact ⟨y,(admite hy.symm).mp hp,pair_comm _ _⟩
  · intro y hy
    simp [prod_insert,distinto y hy]

theorem exterior (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1)
    (x : Sit k) : ∑ y ∈ fuera x, centrada Y y = centrada Y x := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k by exact Nat.zero_lt_of_lt x.1.isLt).ne'
  have he : fuera x = (univ.erase x.1) ×ˢ (univ.erase x.2) := by
    ext y; simp [fuera]
  rw [he,sum_product]
  have hrow (i : Fin k) : ∑ j ∈ univ.erase x.2, centrada Y (i,j) =
      -centrada Y (i,x.2) := by
    rw [sum_erase_eq_sub (mem_univ x.2)]
    simp [centrada,sum_sub_distrib,hf,hk]
  simp_rw [hrow]
  rw [sum_neg_distrib,sum_erase_eq_sub (mem_univ x.1)]
  simp [centrada,sum_sub_distrib,hc,hk]

theorem dos (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) :
    (∑ U ∈ pares k, ∏ e ∈ U, centrada Y e) = (∑ i, modo Y i)/2 := by
  have h : ∀ x : Sit k, (∑ U ∈ pares k with x ∈ U, ∏ e ∈ U, centrada Y e) =
      centrada Y x ^ 2 := fun x => by rw [marcado,exterior Y hf hc, sq]
  have hh := sum_congr (s₁ := (univ:Finset (Sit k))) rfl (fun x _ => h x)
  simp only [sum_filter] at hh
  rw [sum_comm] at hh
  have hs (U : Finset (Sit k)) (hu : U ∈ pares k) :
      (∑ x : Sit k, if x ∈ U then ∏ e ∈ U, centrada Y e else 0) =
        2 * ∏ e ∈ U, centrada Y e := by
    rw [← sum_filter,show (univ.filter (fun x => x ∈ U)) = U by ext; simp,
      sum_const,nsmul_eq_mul,(mem_filter.mp hu).2]
    norm_num
  rw [sum_congr rfl hs,← mul_sum,Fintype.sum_prod_type] at hh
  conv_rhs => rw [trazaModos,sum_comm]
  linarith

def auxiliar (Y : Fin k → Fin k → ℝ) (z : ℂ) :=
  Complex.exp (-(∑ i, Complex.log (1-z*(modo Y i : ℂ)))/2)

theorem derivada : HasDerivAt (auxiliar Y) (∑ i, (modo Y i:ℂ) / 2) 0 := by
  have h (i : Fin k) : HasDerivAt (fun z : ℂ => Complex.log (1-z*(modo Y i:ℂ))) (-(modo Y i:ℂ)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (modo Y i : ℂ)).const_sub 1).clog (by simp)
  have hp := (((HasDerivAt.sum (u:=univ) (fun i _ => h i)).neg).div_const 2).cexp
  simpa [auxiliar,sum_neg_distrib,← sum_div] using hp

theorem regular : AnalyticAt ℂ (auxiliar Y) 0 := by
  have h (i : Fin k) : AnalyticAt ℂ (fun z : ℂ => Complex.log (1-z*(modo Y i : ℂ))) 0 := by
    apply AnalyticAt.clog
    · exact analyticAt_const.fun_sub ((show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id).fun_mul analyticAt_const)
    · simp
  have hs := univ.analyticAt_sum (f:=fun i (z:ℂ) => Complex.log (1-z*(modo Y i : ℂ))) (fun i _ => h i)
  exact analyticAt_cexp.comp (hs.neg.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0))

theorem cuadrado : lee 2 (raiz Y) = ∑ i, (modo Y i:ℂ) / 2 := by
  have h : dslope (raiz Y) 0 = fun z => z * dslope (auxiliar Y) 0 (z^2) := by
    funext z
    by_cases hz : z = 0
    · subst z
      have h₁ := (show HasDerivAt (auxiliar Y) (∑ i, (modo Y i:ℂ) / 2) ((0:ℂ)^2) by simpa using derivada Y).comp (0:ℂ) (by
        simpa using ((hasDerivAt_id' (0:ℂ)).pow 2) : HasDerivAt (fun z : ℂ => z^2) 0 0)
      rw [dslope_same,zero_mul]
      simpa [Function.comp_def,auxiliar,raiz,logRaiz] using h₁.deriv
    apply mul_left_cancel₀ hz
    rw [diferencia,←mul_assoc,←sq,diferencia]
    simp [auxiliar,raiz,logRaiz]
  have h₀ := (pendiente (regular Y)).differentiableAt
  have hd : DifferentiableAt ℂ (fun z : ℂ => dslope (auxiliar Y) 0 (z^2)) 0 :=
    DifferentiableAt.comp (0:ℂ) (show DifferentiableAt ℂ (dslope (auxiliar Y) 0) ((0:ℂ)^2) by simpa using h₀) ((hasDerivAt_id' (0:ℂ)).differentiableAt.pow 2)
  rw [Lectura.lee,h,Lectura.lee,Lectura.lee,dslope_same]
  simpa [dslope_same,(derivada Y).deriv] using ((hasDerivAt_id' (0:ℂ)).mul hd.hasDerivAt).deriv

theorem precio (hf : ∀ i, ∑ j, Y i j = 1) (hc : ∀ j, ∑ i, Y i j = 1) :
    lee 2 (raiz Y) = ∑ U ∈ parciales k with U.card = 2, ((∏ e ∈ U, centrada Y e : ℝ):ℂ) := by
  rw [cuadrado,← Complex.ofReal_sum,← sum_div]
  change _ = Complex.ofReal (∑ U ∈ pares k, ∏ e ∈ U, centrada Y e)
  rw [dos Y hf hc,Complex.ofReal_div,Complex.ofReal_sum]
  norm_num

end
end ReinasCatalogo.Segundo

