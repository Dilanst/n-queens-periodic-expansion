import ReinasComponentes
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Matrix
import Mathlib.Topology.Instances.Matrix

/-! Resolvente y ciclos completos. Se usa un mismo disco para todas las
longitudes, tanto en caminos abiertos como en trazas. La escala del motor
sólo interviene en la lectura de los jets y no cambia al reducir el disco. -/
namespace ReinasDiscos
open ReinasComponentes ReinasExtraccion ReinasCorrespondencia ReinasUnica
open Filter Topology Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

variable {R : ℝ} {S : Finset Linea} {B : MatPaq} {β : TramosB B} {H : AristasZ}

def FondoDos (β : TramosB B) : Prop :=
  ∀ (T : Finset Linea) (i : Linea), ∑ j ∈ T, ‖valorB β 1 i j‖ ≤ 2

def Cuarto (S : Finset Linea) (H : AristasZ) (z : ℂ) : Prop :=
  ∀ i ∈ S, ∑ j ∈ S, ‖H i j z‖ ≤ 1/4

theorem torresDos {A D : Finset Linea} {s : ℝ} (hs : 0 < s) (hd : Disjoint A D)
    (ha : (A.card:ℝ) ≤ s) (hc : (D.card:ℝ) ≤ s) :
    FondoDos (tramosTorres A D s) := by
  intro T i
  let H₀ : MatPaq := fun _ _ => atomoPaq 0
  have h := radioTorres (S:=T) (H:=H₀) (u:=0) hs hd ha hc le_rfl
    (by norm_num) (fun i => by simp [filaPaq,H₀,cargaAtomo])
    (fun i j => by simp [H₀,cargaAtomo])
  apply le_trans _ (h.bf i)
  refine sum_le_sum fun j _ => ?_
  unfold valorB
  simp only [one_pow,mul_one]
  exact norm_sum_le _ _

/-- La finitud del tablero da un disco local común incluso si no se fija
previamente una cota cuantitativa para las incidencias. -/
theorem circuloCuarto (S : Finset Linea) (hr : 0 < R)
    (ha : ∀ i j, DifferentiableOn ℂ (H i j) (Metric.closedBall 0 R))
    (hz : ∀ i j, H i j 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ z ∈ Metric.ball (0:ℂ) r, Cuarto S H z := by
  have hv : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ S, ∑ j ∈ S, ‖H i j z‖ ≤ 1/4 := by
    rw [eventually_all_finset]
    intro i _
    have h : ContinuousAt (fun z => ∑ j ∈ S, ‖H i j z‖) 0 := by
      exact tendsto_finset_sum _ fun j _ =>
        ((ha i j).differentiableAt (Metric.closedBall_mem_nhds _ hr)).continuousAt.norm.tendsto
    exact (h.eventually (gt_mem_nhds (show (∑ j ∈ S, ‖H i j 0‖) < 1/4 by
      simp only [hz,norm_zero,sum_const_zero]; norm_num))).mono fun _ h' => le_of_lt h'
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp hv
  exact ⟨min r R,lt_min hr' hr,min_le_right _ _,fun z hz =>
    hs (Metric.ball_subset_ball (min_le_left _ _) hz)⟩

theorem sumaCircular {F : ℕ → ℂ → ℂ} {u : ℕ → ℝ} (c : ℂ) (hr : 0 < R)
    (hs : Summable u)
    (ha : ∀ n, DifferentiableOn ℂ (F n) (Metric.ball 0 R))
    (hb : ∀ n z, z ∈ Metric.ball (0:ℂ) R → ‖F n z‖ ≤ u n) :
    LimiteCircular (fun n z => c + ∑ l ∈ range n, F l z)
      (fun z => c + ∑' l, F l z) := by
  have h := Complex.differentiableOn_tsum_of_summable_norm hs ha Metric.isOpen_ball hb
  have he := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hs hb)
  have hm : Metric.closedBall (0:ℂ) (R/2) ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨R/2,by positivity,(differentiableOn_const _).add (h.mono hm),?_⟩
  intro ε hε n
  obtain ⟨m,hm',hh⟩ := ((eventually_ge_atTop n).and (he ε hε)).exists
  refine ⟨m,hm',(differentiableOn_const _).add
    (DifferentiableOn.sum (A:=F) fun i _ => (ha i).mono hm),?_⟩
  intro z hz
  have hz' := hh z (hm (by simp [Metric.mem_closedBall,hz]))
  rw [add_sub_add_left_eq_sub]
  rw [dist_eq_norm] at hz'
  exact hz'.le

theorem precioCaminoZ (hb : FondoDos β) {z : ℂ} (hh : Cuarto S H z) (l : ℕ)
    (i : Linea) (T : Finset Linea) :
    (∑ j ∈ T, ‖caminoZ S β H l i j z‖) ≤ 2 * (1/2:ℝ)^l := by
  induction l generalizing T with
  | zero => simpa only [caminoZ,pow_zero,mul_one] using hb T i
  | succ l ih =>
    let p := fun u => caminoZ S β H l i u z
    let a := fun k => ∑ u ∈ S, p u * H u k z
    have h₁ : ∑ k ∈ S, ‖a k‖ ≤ (2*(1/2:ℝ)^l) * (1/4) := by
      calc
        _ ≤ ∑ k ∈ S, ∑ u ∈ S, ‖p u‖ * ‖H u k z‖ := by
          refine sum_le_sum fun k _ => ?_
          simpa only [norm_mul] using norm_sum_le S (fun u => p u * H u k z)
        _ = ∑ u ∈ S, ‖p u‖ * ∑ k ∈ S, ‖H u k z‖ := by
          rw [sum_comm]
          simp only [mul_sum]
        _ ≤ (∑ u ∈ S, ‖p u‖) * (1/4) := by
          rw [sum_mul]
          exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hh u hu) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih S) (by norm_num)
    calc
      _ ≤ ∑ j ∈ T, ∑ k ∈ S, ‖a k‖ * ‖valorB β 1 k j‖ := by
        refine sum_le_sum fun j _ => ?_
        change ‖∑ k ∈ S, a k * valorB β 1 k j‖ ≤ _
        simpa only [norm_mul] using norm_sum_le S (fun k => a k * valorB β 1 k j)
      _ = ∑ k ∈ S, ‖a k‖ * ∑ j ∈ T, ‖valorB β 1 k j‖ := by
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ (∑ k ∈ S, ‖a k‖) * 2 := by
        rw [sum_mul]
        exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb T k) (norm_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_of_eq (by rw [pow_succ]; ring))

theorem regularCaminoZ (S : Finset Linea) (β : TramosB B)
    (ha : ∀ i j, DifferentiableOn ℂ (H i j) (Metric.ball 0 R))
    (l : ℕ) (i j : Linea) : DifferentiableOn ℂ (caminoZ S β H l i j) (Metric.ball 0 R) := by
  induction l generalizing i j with
  | zero => exact differentiableOn_const _
  | succ l ih =>
    rw [caminoZ]
    apply DifferentiableOn.sum
    intro k _
    apply DifferentiableOn.mul _ (differentiableOn_const _)
    apply DifferentiableOn.sum
    intro u _
    exact (ih i u).mul (ha u k)

def campoSerie (S : Finset Linea) (β : TramosB B) (E : MatPaq) (H : AristasZ) : AristasZ :=
  fun i j z => totalPaq (E i j) + ∑' l : ℕ, (-1:ℂ)^l * caminoZ S β H (l+1) i j z

def piezaCiclo (S : Finset Linea) (β : TramosB B) (H : AristasZ) (l : ℕ) (z : ℂ) : ℂ :=
  ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
    ∑ i ∈ S, ∑ j ∈ S, caminoZ S β H l i j z * H j i z

def ciclosSerie (S : Finset Linea) (β : TramosB B) (H : AristasZ) (z : ℂ) : ℂ :=
  ∑' l, piezaCiclo S β H l z

theorem circuloArista (hr : 0 < R) (hb : FondoDos β)
    (ha : ∀ i j, DifferentiableOn ℂ (H i j) (Metric.ball 0 R))
    (hh : ∀ z ∈ Metric.ball (0:ℂ) R, Cuarto S H z)
    (E : MatPaq) (i j : Linea) :
    LimiteCircular (fun m => aristaZ S β E H m i j) (campoSerie S β E H i j) := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply sumaCircular (F:=fun l z => (-1:ℂ)^l * caminoZ S β H (l+1) i j z)
    (totalPaq (E i j)) hr hs
  · intro l
    exact (differentiableOn_const _).mul (regularCaminoZ S β ha (l+1) i j)
  · intro l z hz
    have h := precioCaminoZ hb (hh z hz) (l+1) i {j}
    simp only [sum_singleton] at h
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact h.trans (le_of_eq (by rw [pow_succ]; ring))

theorem precioCicloZ (hb : FondoDos β) {z : ℂ} (hh : Cuarto S H z) (l : ℕ) :
    ‖piezaCiclo S β H l z‖ ≤ S.card * (1/2:ℝ)^l := by
  have hh' (i j : Linea) (hi : i ∈ S) (hj : j ∈ S) : ‖H j i z‖ ≤ 1/4 :=
    (single_le_sum (f:=fun k => ‖H j k z‖) (fun _ _ => norm_nonneg _) hi).trans (hh j hj)
  have hr (i : Linea) (hi : i ∈ S) :
      ‖∑ j ∈ S, caminoZ S β H l i j z * H j i z‖ ≤ (1/2:ℝ)^l := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ (∑ j ∈ S, ‖caminoZ S β H l i j z‖) * (1/4) := by
        rw [sum_mul]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hh' i j hi hj) (norm_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (precioCaminoZ hb hh l i S)
        (by norm_num : (0:ℝ) ≤ 1/4)).trans (by nlinarith [show (0:ℝ) ≤ (1/2:ℝ)^l by positivity])
  have hcoef : ‖(-1:ℂ)^(l+1)/(2*((l:ℂ)+1))‖ ≤ 1 := by
    have he : ‖(l:ℂ)+1‖ = (l:ℝ)+1 := by
      rw [← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
    rw [norm_div,norm_pow,norm_neg,norm_one,one_pow,norm_mul,he,Complex.norm_two]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l]) (by positivity)
  unfold piezaCiclo
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ((norm_sum_le _ _).trans ?_)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hr

theorem circuloCiclos (hr : 0 < R) (hb : FondoDos β)
    (ha : ∀ i j, DifferentiableOn ℂ (H i j) (Metric.ball 0 R))
    (hh : ∀ z ∈ Metric.ball (0:ℂ) R, Cuarto S H z) :
    LimiteCircular (ciclosZ S β H) (ciclosSerie S β H) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (S.card:ℝ)
  have hf (l : ℕ) : DifferentiableOn ℂ (piezaCiclo S β H l) (Metric.ball 0 R) := by
    unfold piezaCiclo
    apply DifferentiableOn.mul (differentiableOn_const _)
    apply DifferentiableOn.sum
    intro i _
    apply DifferentiableOn.sum
    intro j _
    exact (regularCaminoZ S β ha l i j).mul (ha j i)
  have h := sumaCircular 0 hr hs hf (fun l z hz => precioCicloZ hb (hh z hz) l)
  simpa only [zero_add,ciclosZ, piezaCiclo,ciclosSerie] using h

theorem circulosComunes (S : Finset Linea) (E : MatPaq)
    (hr : 0 < R) (hb : FondoDos β)
    (ha : ∀ i j, DifferentiableOn ℂ (H i j) (Metric.closedBall 0 R))
    (hz : ∀ i j, H i j 0 = 0) :
    (∀ i j, LimiteCircular (fun m => aristaZ S β E H m i j) (campoSerie S β E H i j)) ∧
      LimiteCircular (ciclosZ S β H) (ciclosSerie S β H) := by
  obtain ⟨r,hp,hle,hh⟩ := circuloCuarto S hr ha hz
  have hv (i j) := (ha i j).mono ((Metric.ball_subset_ball hle).trans Metric.ball_subset_closedBall)
  exact ⟨circuloArista hp hb hv hh E,circuloCiclos hp hb hv hh⟩


/-! Identificación matricial en todas las líneas vivas. -/
section
variable (S : Finset Linea) (β : TramosB B) (H : AristasZ) (z : ℂ)

def fondoM := matrizDe S (valorB β 1)
def deltaM := matrizDe S (fun i j => H i j z)
def pasoM := -(fondoM S β * deltaM S H z)

theorem caminoM (l : ℕ) :
    matrizDe S (fun i j => caminoZ S β H l i j z) =
      (fondoM S β * deltaM S H z)^l * fondoM S β := by
  induction l with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ l ih =>
    simp only [caminoZ]
    rw [matrizMultiplica S (fun i k => ∑ u ∈ S, caminoZ S β H l i u z * H u k z) (valorB β 1),
      matrizMultiplica S (fun i u => caminoZ S β H l i u z) (fun u k => H u k z),ih,
      pow_succ,mul_assoc _ (fondoM S β)]
    rfl

theorem piezaTraza (l : ℕ) :
    piezaCiclo S β H l z = Matrix.trace ((pasoM S β H z)^(l+1)) / (2*((l:ℂ)+1)) := by
  have eq : Matrix.trace ((fondoM S β * deltaM S H z)^(l+1)) =
      ∑ i ∈ S, ∑ j ∈ S, caminoZ S β H l i j z * H j i z := by
    rw [pow_succ,← mul_assoc,← caminoM]
    unfold deltaM
    rw [← matrizMultiplica, Matrix.trace,univ_eq_attach]
    exact sum_attach S (fun i => ∑ j ∈ S, caminoZ S β H l i j z * H j i z)
  rw [pasoM,← neg_one_smul ℂ (fondoM S β * deltaM S H z),smul_pow,
    Matrix.trace_smul,smul_eq_mul,eq]
  unfold piezaCiclo
  ring

end

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem normaPorFilas {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  rw [Matrix.linfty_opNorm_def]
  change ((univ : Finset ι).sup (fun i => ∑ j, ‖A i j‖₊)) ≤ (⟨c,hc⟩ : NNReal)
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  exact h i

theorem contraccionM (hb : FondoDos β) {z : ℂ} (hh : Cuarto S H z) :
    ‖pasoM S β H z‖ ≤ 1/2 := by
  have h₁ : ‖fondoM S β‖ ≤ 2 := by
    apply normaPorFilas _ (by norm_num)
    intro i
    rw [univ_eq_attach]
    exact (sum_attach S (fun j => ‖valorB β 1 i j‖)).le.trans (hb S i)
  have h₂ : ‖deltaM S H z‖ ≤ 1/4 := by
    apply normaPorFilas _ (by norm_num)
    intro i
    rw [univ_eq_attach]
    exact (sum_attach S (fun j => ‖H i j z‖)).le.trans (hh i i.property)
  rw [pasoM,norm_neg]
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans
    (by norm_num))

theorem geometricaM {ι : Type} [Fintype ι] [DecidableEq ι] (M D : Matrix ι ι ℂ)
    (hm : ‖M‖ < 1) (i j : ι) :
    (∑' l : ℕ, (M^(l+1) * D) i j) = ((1 - M)⁻¹ * D - D) i j := by
  have hs : Summable (fun l : ℕ => M^(l+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hm)
  have h : HasSum (fun l : ℕ => M^(l+1)) ((1-M)⁻¹ - 1) := by
    rw [Matrix.nonsing_inv_eq_ringInverse,← geom_series_eq_inverse M hm,← geom_series_succ M hm]
    exact hs.hasSum
  have h' := h.mul_right D
  rw [sub_mul,one_mul] at h'
  have hc : Continuous (Matrix.entryAddMonoidHom ℂ i j) :=
    (show Continuous (fun M : Matrix ι ι ℂ => M i j) from continuous_id.matrix_elem i j)
  exact (h'.map (Matrix.entryAddMonoidHom ℂ i j) hc).tsum_eq

theorem matrizDeSerie (E : MatPaq) (hb : FondoDos β) {z : ℂ} (hh : Cuarto S H z) :
    matrizDe S (fun i j => campoSerie S β E H i j z) =
      matrizDe S (fun i j => totalPaq (E i j)) + fondoM S β -
        (1 - pasoM S β H z)⁻¹ * fondoM S β := by
  apply Matrix.ext
  intro i j
  have he (l : ℕ) : (-1:ℂ)^l * caminoZ S β H (l+1) i j z =
      - ((pasoM S β H z)^(l+1) * fondoM S β) i j := by
    rw [pasoM,← neg_one_smul ℂ (fondoM S β * deltaM S H z),smul_pow,
      Matrix.smul_mul,← caminoM, Matrix.smul_apply,smul_eq_mul,pow_succ]
    simp [matrizDe]
  change totalPaq (E i j) + (∑' l : ℕ, (-1:ℂ)^l * caminoZ S β H (l+1) i j z) = _
  rw [tsum_congr he,tsum_neg,geometricaM _ _ ((contraccionM hb hh).trans_lt (by norm_num))]
  simp only [Matrix.sub_apply,Matrix.add_apply,matrizDe]
  ring

theorem matrizTorres (S A D : Finset Linea) (s : ℝ) :
    matrizDe S (fun i j => totalPaq (eTorres A D s i j)) +
      fondoM S (tramosTorres A D s) = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply,Matrix.one_apply]
  change totalPaq (eTorres A D s i j) + valorB (tramosTorres A D s) 1 i j = _
  rw [valorTorres]
  simp [eTorres,totalPaq,atomoPaq,Subtype.val_inj]

/-- Al multiplicar el perturbador por el proyector se anula la dirección axial.
La misma factorización identifica el determinante y el núcleo completo. -/
theorem resolventeFisico {A D : Finset Linea} {s : ℝ} {z : ℂ}
    (hb : FondoDos (tramosTorres A D s)) (hh : Cuarto S H z)
    (W P : Matrix S S ℂ) (hw : IsUnit W.det)
    (hbase : fondoM S (tramosTorres A D s) = W⁻¹ - P)
    (hp : P * deltaM S H z = 0) (hp' : deltaM S H z * P = 0) :
    let β := tramosTorres A D s
    let V := W + deltaM S H z
    V.det = W.det * (1 - pasoM S β H z).det ∧ IsUnit V.det ∧
    matrizDe S (fun i j => campoSerie S β (eTorres A D s) H i j z) = 1 - V⁻¹ + P := by
  intro β V
  let M := 1 - pasoM S β H z
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_of_norm_lt_one ((contraccionM hb hh).trans_lt (by norm_num)))
  have he : W * M = V := by
    unfold M pasoM
    change W * (1 - -(fondoM S (tramosTorres A D s) * deltaM S H z)) = _
    rw [hbase,sub_mul,hp,sub_zero,sub_neg_eq_add,mul_add,mul_one,
      W.mul_nonsing_inv_cancel_left _ hw]
  have he' : V.det = W.det * M.det := by rw [← he,Matrix.det_mul]
  have hv : IsUnit V.det := he'.symm ▸ hw.mul hu
  refine ⟨he',hv,?_⟩
  have hm : M * P = P := by
    unfold M pasoM
    rw [sub_neg_eq_add,add_mul,one_mul,mul_assoc,hp',mul_zero,add_zero]
  have hi : M⁻¹ * fondoM S β = V⁻¹ - P := by
    calc
      _ = V⁻¹ * (V * (M⁻¹ * fondoM S β)) := (V.nonsing_inv_mul_cancel_left _ hv).symm
      _ = V⁻¹ * (W * fondoM S β) := by
        congr 1
        rw [← he,mul_assoc,M.mul_nonsing_inv_cancel_left _ hu]
      _ = V⁻¹ - P := by
        have hf : W * fondoM S β = 1 - V * P := by
          rw [← he,mul_assoc,hm]
          change W * fondoM S (tramosTorres A D s) = _
          rw [hbase,mul_sub,W.mul_nonsing_inv hw]
        rw [hf,mul_sub,mul_one,V.nonsing_inv_mul_cancel_left _ hv]
  rw [matrizDeSerie _ hb hh,matrizTorres]
  change 1 - M⁻¹ * fondoM S β = _
  rw [hi]
  abel

end
end ReinasDiscos
