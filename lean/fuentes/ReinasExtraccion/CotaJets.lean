import ReinasExtraccion.Activacion
import ReinasExtraccion.Cargas
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000


variable {U Y : Atomos} {P : ℂ → ℂ} {w : Finset ℕ → ℂ → ℂ}

theorem derivaPieza (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ Y, AnalyticAt ℂ (w e) 0) :
    deriv (pieza P w Y) =ᶠ[𝓝 0] fun z =>
      (-1:ℂ) * (deriv P z * pieza P w Y z) +
      ∑ e ∈ Y, deriv (w e) z * pieza P w (Y.erase e) z := by
  have hw' : ∀ᶠ z in 𝓝 (0:ℂ), ∀ e ∈ Y, AnalyticAt ℂ (w e) z :=
    (eventually_all_finset Y).mpr fun e he => (hw e he).eventually_analyticAt
  filter_upwards [hp.eventually_analyticAt,hw'] with z hpz hwz
  have hc : HasDerivAt (cambio w Y)
      (∑ e ∈ Y, cambio w (Y.erase e) z * deriv (w e) z) z :=
    HasDerivAt.finset_prod (f := fun e t => w e t - w e 0)
      (f' := fun e => deriv (w e) z)
      (fun e he => (hwz e he).differentiableAt.hasDerivAt.sub_const (w e 0))
  have hd := (hpz.differentiableAt.hasDerivAt.const_sub (P 0)).cexp
  unfold pieza
  rw [(hc.mul hd).deriv,Finset.sum_mul,add_comm]
  congr 1
  · ring
  · exact sum_congr rfl fun e _ => by ring

theorem normaDerivProducto {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    ‖jet (fun z => deriv f z * g z) k‖ ≤
      ((k:ℝ)+1) * ∑ i ∈ range (k+1), ‖jet f (i+1)‖ * ‖jet g (k-i)‖ := by
  rw [jetProducto hf.deriv hg,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [jetDeriv hf,norm_mul,norm_mul,← Nat.cast_add_one,Complex.norm_natCast,
    mul_assoc,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) le_rfl) (by positivity)

theorem cotaPieza (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ Y, AnalyticAt ℂ (w e) 0) (k : ℕ) :
    ‖jet (pieza P w Y) (k+1)‖ ≤
      (∑ i ∈ range (k+1), ‖jet P (i+1)‖ * ‖jet (pieza P w Y) (k-i)‖) +
      ∑ e ∈ Y, ∑ i ∈ range (k+1), ‖jet (w e) (i+1)‖ * ‖jet (pieza P w (Y.erase e)) (k-i)‖ := by
  have hm := piezaAnalitica hp hw
  have hc : AnalyticAt ℂ (fun z => deriv P z * pieza P w Y z) 0 := hp.deriv.mul hm
  let t := fun e z => deriv (w e) z * pieza P w (Y.erase e) z
  have ht (e) (he : e ∈ Y) : AnalyticAt ℂ (t e) 0 :=
    (hw e he).deriv.mul (piezaAnalitica hp fun a ha => hw a (mem_erase.mp ha).2)
  have eq := jetCongr (derivaPieza hp hw) k
  rw [jetDeriv hm,jetSuma (f:=fun z => (-1:ℂ) * (deriv P z * pieza P w Y z))
    (analyticAt_const.mul hc) (Finset.analyticAt_sum (f:=t) Y ht),jetEscala _ hc,
    jetFinito Y t ht] at eq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  have h1 : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by rw [← Nat.cast_add_one,Complex.norm_natCast]; simp
  rw [← h1,← norm_mul,eq,h1,mul_add,Finset.mul_sum (s:=Y)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_neg,norm_one,one_mul]
    exact normaDerivProducto hp hm k
  exact (norm_sum_le _ _).trans (sum_le_sum fun e he =>
    normaDerivProducto (hw e he) (piezaAnalitica hp fun a ha => hw a (mem_erase.mp ha).2) k)

/-- Se usa inyectividad al borrar una etiqueta fija, sin factor 2^|U|. -/
theorem sobreBorrados (U : Atomos) (F : Finset ℕ → Atomos → ℝ)
    (hF : ∀ e Y, 0 ≤ F e Y) :
    (∑ Y ∈ U.powerset, ∑ e ∈ Y, F e (Y.erase e)) ≤
      ∑ e ∈ U, ∑ Y ∈ U.powerset, F e Y := by
  have h (Y) (hy : Y ∈ U.powerset) :
      ∑ e ∈ Y, F e (Y.erase e) = ∑ e ∈ U, if e ∈ Y then F e (Y.erase e) else 0 := by
    rw [← sum_filter,show U.filter (· ∈ Y) = Y from by
      ext e; rw [mem_filter]; exact ⟨And.right,fun he => ⟨mem_powerset.mp hy he,he⟩⟩]
  rw [sum_congr rfl h, sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter]
  let S := U.powerset.filter (e ∈ ·)
  let g := fun Y : Atomos => Y.erase e
  have hg : Set.InjOn g S := by
    intro X hx Y hy he
    have hx' := (mem_filter.mp (show X ∈ S from hx)).2
    have hy' := (mem_filter.mp (show Y ∈ S from hy)).2
    exact (insert_erase hx').symm.trans ((congrArg (insert e) he).trans (insert_erase hy'))
  have hs : S.image g ⊆ U.powerset := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    exact mem_powerset.mpr (subset_trans (erase_subset _ _) (mem_powerset.mp (mem_filter.mp hx).1))
  change (∑ Y ∈ S, F e (g Y)) ≤ _
  rw [← sum_image (f:=F e) hg]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hF _ _)

def cargaLocal (P : ℂ → ℂ) (U : Atomos) (w : Finset ℕ → ℂ → ℂ) (k : ℕ) :=
  ‖jet P k‖ + ∑ e ∈ U, ‖jet (w e) k‖

def totalPiezas (P : ℂ → ℂ) (U : Atomos) (w : Finset ℕ → ℂ → ℂ) (k : ℕ) :=
  ∑ Y ∈ U.powerset, ‖jet (pieza P w Y) k‖

theorem pasoTotal (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0) (k : ℕ) :
    totalPiezas P U w (k+1) ≤
      ∑ i ∈ range (k+1), cargaLocal P U w (i+1) * totalPiezas P U w (k-i) := by
  refine (sum_le_sum (s:=U.powerset) (fun Y hy =>
    cotaPieza hp (fun e he => hw e (mem_powerset.mp hy he)) k)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add le_rfl (sobreBorrados U (fun e Y =>
      ∑ i ∈ range (k+1), ‖jet (w e) (i+1)‖ * ‖jet (pieza P w Y) (k-i)‖)
      (fun e Y => by positivity))).trans ?_
  unfold cargaLocal totalPiezas
  simp_rw [add_mul,sum_add_distrib]
  apply le_of_eq
  congr 1
  · rw [sum_comm]; simp_rw [mul_sum]
  · simp_rw [sum_mul,mul_sum]
    rw [sum_comm (s:=range (k+1)) (t:=U)]
    exact sum_congr rfl (fun _ _ => sum_comm)

theorem totalCero (hp : AnalyticAt ℂ P 0)
    (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0) : totalPiezas P U w 0 = 1 := by
  unfold totalPiezas
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [jetCero,pieza,cambio]
  intro Y hy hne
  rw [anulaPieza hp (fun e he => hw e (mem_powerset.mp hy he)) 0
    (card_pos.mpr (nonempty_iff_ne_empty.mpr hne)),norm_zero]

theorem mitadSerie (k : ℕ) :
    ∑ i ∈ range (k+1), (2:ℝ)^(k-i) ≤ 2^(k+1) := by
  change (∑ i ∈ range (k+1), (2:ℝ)^(k+1-1-i)) ≤ _
  rw [sum_range_reflect (fun i => (2:ℝ)^i) (k+1)]
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,pow_succ _ (k+1)]; linarith

theorem mayorante {N k : ℕ} {D : ℝ} {s : ℕ}
    (hp : AnalyticAt ℂ P 0) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hs : 0 < s) (hd : 0 ≤ D)
    (hc : ∀ i, 0 < i → i ≤ N → cargaLocal P U w i ≤ s*D^i) (hk : k ≤ N) :
    totalPiezas P U w k ≤ (2*D*s)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [totalCero hp hw,pow_zero]
    | succ k =>
      refine (pasoTotal hp hw k).trans ?_
      calc
        _ ≤ ∑ i ∈ range (k+1), (2:ℝ)^(k-i) * (D*s)^(k+1) := by
          refine sum_le_sum fun i hi => ?_
          have hi' := mem_range.mp hi
          have hh : (s:ℝ) ≤ (s:ℝ)^(i+1) := by
            have h1 := one_le_pow₀ (show 1 ≤ (s:ℝ) from by exact_mod_cast hs) (n:=i)
            rw [pow_succ]
            exact le_mul_of_one_le_left (by positivity) h1
          refine (mul_le_mul (hc (i+1) (by omega) (by omega))
            (ih (k-i) (by omega) (by omega)) (by unfold totalPiezas; positivity)
            (by positivity)).trans ?_
          refine (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hh (show 0 ≤ D^(i+1) by positivity))
              (show 0 ≤ (2*D*s:ℝ)^(k-i) by positivity)).trans_eq ?_
          rw [show (D*s:ℝ)^(k+1) = (D*s)^(i+1)*(D*s)^(k-i) by
            rw [← pow_add,show i+1+(k-i)=k+1 from by omega]]
          simp only [mul_pow]
          ring
        _ ≤ _ := by
          rw [← sum_mul,mul_assoc (2:ℝ) D s,mul_pow 2]
          exact mul_le_mul_of_nonneg_right (mitadSerie k) (by positivity)

theorem presupuestoFisico (L : Finset ℕ) (cuenta : Atomos → ℕ) {N s : ℕ} {r D : ℝ}
    (hp : AnalyticAt ℂ P 0) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hs : 0 < s) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (hc : ∀ i, 0 < i → i ≤ N → cargaLocal P U w i ≤ s*D^i) :
    Presupuesto (bruta U L w P cuenta r) N ((2*r)*(2*D*s)) := by
  intro k _ hk
  unfold bruta
  refine (sum_le_sum fun h _ => norm_sum_le _ _).trans ?_
  rw [sum_comm, mul_pow (2*r) (2*D*s) k]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mayorante hp hw hs hd hc hk) (by positivity : 0 ≤ (2*r)^k))
  unfold totalPiezas
  rw [mul_sum]
  refine sum_le_sum fun Y _ => ?_
  by_cases h : cabe U L Y ∧ cuenta Y ∈ range (k+1)
  · rw [sum_eq_single_of_mem (cuenta Y) h.2]
    · rw [if_pos ⟨h.1,rfl⟩,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*r)^k)]
    · intro i _ hi
      rw [if_neg (fun ha => hi ha.2.symm),norm_zero]
  · have hh : ∀ i ∈ range (k+1), ¬(cabe U L Y ∧ cuenta Y = i) := by
      intro i hi hy
      exact h ⟨hy.1,hy.2.symm ▸ hi⟩
    rw [sum_eq_zero (fun i hi => by rw [if_neg (hh i hi),norm_zero])]
    positivity


end
end ReinasExtraccion

