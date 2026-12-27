import ReinasEmpareja
import Mathlib.Topology.MetricSpace.Contracting

/-! B6. De los márgenes de Bethe de la trayectoria a la máscara de torres.
Se mantienen las etiquetas originales de las dos diagonales. -/
namespace ReinasNexos.Escala
open Finset Filter Topology ReinasEstabilidad ReinasMascara ReinasDiscrepancia
open ReinasTrayecto hiding axial
open ReinasEnergia (idD idA)
open ReinasDiscos.Ancla (Clase axial)
open ReinasComponentes.Llegada (centrada)
open ReinasEmpareja.Precios (mascara)
open scoped Classical Matrix Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

variable {s n t : ℕ} {p M : Fin s → Fin s → ℝ} {γ C c ε δ : ℝ}

def cen (p : Fin s → Fin s → ℝ) (i j : Fin s) := p i j - (s:ℝ)⁻¹

theorem centra (hs : 0 < s) (hf : ∀ i, ∑ j, p i j = 1) (hg : segunda p γ)
    (y : Fin s → ℝ) :
    (∑ i, (∑ j, cen p i j * y j)^2) ≤ (1-γ)^2 * ∑ j, (y j)^2 := by
  let b := (s:ℝ)⁻¹ * ∑ j, y j
  let z := fun j => y j - b
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hb : (s:ℝ)*b = ∑ j, y j := by unfold b; rw [← mul_assoc,mul_inv_cancel₀ hs'.ne',one_mul]
  have hz : (∑ j, z j) = 0 := by
    simp only [z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb,sub_self]
  have hv : (∑ j, (z j)^2) ≤ ∑ j, (y j)^2 := by
    have hyj (j : Fin s) : (z j)^2 = (y j)^2 - 2*b*y j + b^2 := by unfold z; ring
    simp only [hyj,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    linarith only [mul_nonneg hs'.le (sq_nonneg b),congrArg (fun t : ℝ => 2*b*t) hb]
  have he (i : Fin s) : (∑ j, cen p i j * y j) = ∑ j, p i j * z j := by
    simp only [cen,z,sub_mul,mul_sub,sum_sub_distrib,← mul_sum,← sum_mul,hf,one_mul,b]
  simp_rw [he]
  exact (hg z hz).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

theorem norma (hs : 0 < s) (hf : ∀ i, ∑ j, p i j = 1) (hg : segunda p γ)
    (hγ : γ ≤ 1) : ‖axial p‖ ≤ 1-γ := by
  have h0 := sub_nonneg.mpr hγ
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  change ‖(EuclideanSpace.equiv (Fin s) ℂ).symm (axial p *ᵥ v)‖ ≤ (1-γ)*‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h0 (norm_nonneg _))).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖(axial p *ᵥ v) i‖^2) ≤ (1-γ)^2 * ∑ i, ‖v i‖^2
  have he (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have re (i : Fin s) : ((axial p *ᵥ v) i).re = ∑ j, cen p i j * (v j).re := by
    simp [Matrix.mulVec,dotProduct,axial,centrada,cen]
  have im (i : Fin s) : ((axial p *ᵥ v) i).im = ∑ j, cen p i j * (v j).im := by
    simp [Matrix.mulVec,dotProduct,axial,centrada,cen]
  simp only [he,re,im,sum_add_distrib,mul_add]
  exact add_le_add (centra hs hf hg (fun j => (v j).re))
    (centra hs hf hg (fun j => (v j).im))

theorem traza (hs : 0 < s) (h : ∀ i j, |M i j| ≤ δ/s) :
    cuatroTraza M ≤ δ^4 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  calc
    _ ≤ ∑ _i : Fin s, ∑ _k : Fin s, ∑ _j : Fin s, ∑ _l : Fin s, (δ/s)^4 := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun j _ =>
        sum_le_sum fun l _ => ?_
      refine (le_abs_self _).trans ?_
      simp only [abs_mul,show ∀ x : ℝ, x^4 = x*x*x*x from fun x => by ring]
      have hd := (abs_nonneg _).trans (h i j)
      gcongr <;> exact h _ _
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

theorem perturba (hs : 0 < s) (hg : segunda p γ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hf : ∀ i, ∑ j, M i j = 1) (hC : 1 ≤ C)
    (hm : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 2*C/s)
    (hd : ∀ i j, |M i j - p i j| ≤ (γ/2)/s) :
    Clase M (2*C) (1-γ/2) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  let E := fun i j => M i j - p i j
  have ht := segundaSuma hg (by positivity : 0 ≤ γ/2) h1 (traza (M:=E) hs hd)
  rw [show (fun i j => p i j + E i j) = M by funext i j; unfold E; ring,
      show γ-γ/2 = γ/2 by ring] at ht
  refine ⟨hs,by linarith,fun i j => ⟨(hm i j).1,?_⟩,norma hs hf ht (by linarith)⟩
  rw [mul_comm]
  exact (le_div_iff₀ hs').mp (hm i j).2

/-- Se acota el logaritmo también en el extremo de vacante uno. -/
theorem logCerca {x : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1/2) (hl : 1-ε ≤ x) (hu : x ≤ 1) :
    |Real.log x| ≤ 2*ε := by
  have hp : 0 < x := by linarith
  rw [abs_of_nonpos (Real.log_nonpos hp.le hu),← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2*ε+1 by positivity),mul_le_mul_of_nonneg_left hε h0]

variable {π : OrdenFila n} {z : Posicion n} {q : Peso}
  {R G : Fin (n-t) → Fin n}

theorem vacante (h : Perfil π t z q C c γ) (hb : Baja π t z q ε)
    {j : ℕ} (hj : j ∈ vivas π t z) (hl : 2*n ≤ j) (hu : j < 6*n) :
    1-ε ≤ q {j} ∧ q {j} ≤ 1 := by
  have hv : {j} ∈ atomos n (vivas π t z) :=
    memAtomo.mpr ⟨singleton_subset_iff.mpr hj,Or.inr ⟨j,hl,hu,rfl⟩⟩
  have he : ((atomos n (vivas π t z)).filter (fun S => j ∈ S)) =
      insert {j} (tramoD π t z j) := by
    ext S
    simp only [mem_filter,mem_insert,tramoD]
    constructor
    · rintro ⟨ha,hj'⟩
      rcases (memAtomo.mp ha).2 with ⟨x,y,hxy⟩|⟨k,_,_,hk⟩
      · exact Or.inr ⟨ha,by rw [hxy,cardCuatro],hj'⟩
      · subst S
        exact Or.inl (by rw [mem_singleton.mp hj'])
    · rintro (rfl|⟨ha,_,hj'⟩)
      · exact ⟨hv,mem_singleton_self _⟩
      · exact ⟨ha,hj'⟩
  have hh := h.eq j hj
  rw [he,sum_insert (by simp [tramoD])] at hh
  have hp : 0 ≤ ∑ S ∈ tramoD π t z j, q S :=
    sum_nonneg fun S hs => (h.pos S (mem_filter.mp hs).1).le
  constructor <;> linarith only [hp,hh,(hb j hj hl).1]

def semilla (p W : Fin s → Fin s → ℝ) (i j : Fin s) := p i j * Real.exp (W i j)

def binaria (A : Finset (Fin s × Fin s)) (i j : Fin s) :=
  if (i,j) ∈ A then (1:ℝ) else 0

/-- La desviación logarítmica usa los dos precios de las vacantes de la
misma casilla y las ecuaciones de Bethe de la máscara de llegada. -/
theorem factoriza (h : Perfil π t z q C c γ) (hb : Baja π t z q ε)
    (h0 : 0 ≤ ε) (hε : ε ≤ 1/2) (hd : C/((n-t:ℕ):ℝ) ≤ ε)
    (R G : Fin (n-t) → Fin n) :
    ∃ (W : Fin (n-t) → Fin (n-t) → ℝ) (l₁ l₂ : Fin (n-t) → ℝ),
      (∀ i j, |W i j| ≤ 10*ε) ∧
      ∀ i j, semilla (axialReal (vivas π t z) q R G) W i j =
        binaria (mascara π t z R G) i j * Real.exp (l₁ i + l₂ j) := by
  obtain ⟨w,hw⟩ := h.bethe
  have hw' (j : ℕ) (hj : j ∈ vivas π t z) (hl : 2*n ≤ j) (hu : j < 6*n) : |w j| ≤ 2*ε := by
    have hv : {j} ∈ atomos n (vivas π t z) :=
      memAtomo.mpr ⟨singleton_subset_iff.mpr hj,Or.inr ⟨j,hl,hu,rfl⟩⟩
    have he := hw {j} hv
    simp only [card_singleton,show (1:ℕ) ≠ 4 by decide,if_false,sum_singleton] at he
    have hv' := vacante h hb hj hl hu
    simpa only [he,Real.log_exp] using logCerca h0 hε hv'.1 hv'.2
  let d := fun i j => 2*n + (idD (R i) (G j)).val
  let a := fun i j => 4*n + (idA (R i) (G j)).val
  let S := fun i j => cuatro (R i) (G j)
  let W := fun i j => if S i j ⊆ vivas π t z then
    (3:ℝ)*Real.log (1-q (S i j)) - w (d i j) - w (a i j) else 0
  refine ⟨W,fun i => w (R i).val,fun j => w (n+(G j).val),?_,?_⟩
  · intro i j
    unfold W
    split
    next hv =>
      have hh := h.pos _ ((celda _ _).mpr hv)
      have hq : q (S i j) ≤ ε := (h.dif _ _ hv).trans hd
      have hm := logCerca h0 hε (show 1-ε ≤ 1-q (S i j) by linarith)
        (show 1-q (S i j) ≤ 1 by linarith)
      have h₁ := hw' (d i j) (hv (by simp [S,cuatro,d])) (by unfold d; omega) (by unfold d; omega)
      have h₂ := hw' (a i j) (hv (by simp [S,cuatro,a])) (by unfold a; omega) (by unfold a; omega)
      exact abs_le.mpr ⟨by linarith [abs_le.mp hm,abs_le.mp h₁,abs_le.mp h₂],
        by linarith [abs_le.mp hm,abs_le.mp h₁,abs_le.mp h₂]⟩
    next => rw [abs_zero]; positivity
  · intro i j
    have hp : (i,j) ∈ mascara π t z R G ↔ S i j ⊆ vivas π t z := by simp [mascara,S]
    by_cases hv : S i j ⊆ vivas π t z
    · have ht : 0 < 1 - q (S i j) := by
        have hq : q (S i j) ≤ ε := (h.dif _ _ hv).trans hd
        linarith
      have hw'' := hw (S i j) ((celda _ _).mpr hv)
      have h4 : (S i j).card = 4 := cardCuatro _ _
      have hs : ∑ k ∈ S i j, w k =
          w (R i).val + (w (n+(G j).val) + (w (d i j) + w (a i j))) := by
        unfold S cuatro d a
        rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
          sum_insert (by simp only [mem_insert,mem_singleton]; omega),
          sum_insert (by simp only [mem_singleton]; omega),sum_singleton]
      rw [if_pos h4,hs] at hw''
      rw [semilla,binaria,if_pos (hp.mpr hv),one_mul]
      change (if S i j ⊆ vivas π t z then q (S i j) else 0) * Real.exp (W i j) = _
      unfold W
      simp only [if_pos hv]
      rw [Real.exp_sub,Real.exp_sub,
        show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log ht,
        ← mul_div_assoc,← mul_div_assoc,hw'']
      rw [← Real.exp_sub,← Real.exp_sub]
      congr 1
      ring
    · have he : axialReal (vivas π t z) q R G i j = 0 := if_neg hv
      rw [semilla,he,zero_mul,binaria,if_neg (mt hp.mp hv),zero_mul]

abbrev Par (s : ℕ) := (Fin s → ℝ) × (Fin s → ℝ)

theorem parLe {v : Par s} (h : 0 ≤ δ) : ‖v‖ ≤ δ ↔
    (∀ i, |v.1 i| ≤ δ) ∧ (∀ j, |v.2 j| ≤ δ) := by
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg h,Real.norm_eq_abs]

theorem coords (v : Par s) :
    (∀ i, |v.1 i| ≤ ‖v‖) ∧ (∀ j, |v.2 j| ≤ ‖v‖) :=
  (parLe (norm_nonneg v)).mp le_rfl

def J (p : Fin s → Fin s → ℝ) : Par s →ₗ[ℝ] Par s where
  toFun v := (fun i => v.1 i + ∑ j, cen p i j * v.2 j,
    fun j => v.2 j + ∑ i, cen p i j * v.1 i)
  map_add' x y := by
    ext i <;> simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib] <;> ring
  map_smul' a x := by
    ext i <;> simp [smul_eq_mul,mul_add,mul_left_comm _ a,mul_sum]

theorem energia (hs : 0 < s) (hf : ∀ i, ∑ j, p i j = 1) (hg : segunda p γ)
    (hγ : γ ≤ 1) (v : Par s) :
    γ * ((∑ i, (v.1 i)^2) + ∑ j, (v.2 j)^2) ≤
      (∑ i, v.1 i * (J p v).1 i) + ∑ j, v.2 j * (J p v).2 j := by
  let X := ∑ i, (v.1 i)^2
  let Y := ∑ j, (v.2 j)^2
  let T := ∑ i, v.1 i * ∑ j, cen p i j * v.2 j
  have hx : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have ht : T^2 ≤ X*((1-γ)^2*Y) :=
    (sum_mul_sq_le_sq_mul_sq univ v.1 (fun i => ∑ j, cen p i j * v.2 j)).trans
      (mul_le_mul_of_nonneg_left (centra hs hf hg v.2) hx)
  have hz : -(2*T) ≤ (1-γ)*(X+Y) := by
    have hp := mul_nonneg (sub_nonneg.mpr hγ) (add_nonneg hx hy)
    by_contra! h
    have hu := pow_lt_pow_left₀ h hp (by decide : 2 ≠ 0)
    linarith only [hu,ht,sq_nonneg ((1-γ)*(X-Y))]
  have he : (∑ j, v.2 j * ∑ i, cen p i j * v.1 i) = T := by
    unfold T
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  change γ * (X + Y) ≤ (∑ i, v.1 i * (v.1 i + ∑ j, cen p i j * v.2 j)) +
    ∑ j, v.2 j * (v.2 j + ∑ i, cen p i j * v.1 i)
  conv_rhs => simp only [mul_add,sum_add_distrib,← sq,he]
  change γ * (X + Y) ≤ X + T + (Y + T)
  linarith only [hz]

theorem sumaAbs (u : Fin s → ℝ) (B γ : ℝ) :
    2*B*γ * (∑ i, |u i|) ≤ s*B^2 + γ^2 * ∑ i, (u i)^2 := by
  have h : ∑ i, 2*B*γ * |u i| ≤ ∑ i, (B^2 + γ^2*(u i)^2) := by
    refine sum_le_sum fun i _ => ?_
    have hh := sq_nonneg (B-γ*|u i|)
    rw [sub_sq,mul_pow,sq_abs] at hh
    linarith only [hh]
  rwa [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at h

theorem sumaCruz (u w : Fin s → ℝ) (h : ∀ i, |w i| ≤ δ) :
    ∑ i, u i * w i ≤ δ * ∑ i, |u i| := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

def coste (C γ : ℝ) := 1 + 4*C/γ

theorem jacobiano (hs : 0 < s) (hf : ∀ i, ∑ j, p i j = 1) (hg : segunda p γ)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hC : 1 ≤ C)
    (hc : ∀ i j, |cen p i j| ≤ C/s) (v : Par s) :
    ‖v‖ ≤ coste C γ * ‖J p v‖ := by
  let B := ‖J p v‖
  have h0 := zero_lt_one.trans_le hC
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hB : 0 ≤ B := norm_nonneg _
  obtain ⟨h₁,h₂⟩ := coords (J p v)
  let X := ∑ i, |v.1 i|
  let Y := ∑ j, |v.2 j|
  have hx : 0 ≤ X := sum_nonneg fun _ _ => abs_nonneg _
  have hy : 0 ≤ Y := sum_nonneg fun _ _ => abs_nonneg _
  have he : γ * ((∑ i, (v.1 i)^2) + ∑ j, (v.2 j)^2) ≤ B*(X+Y) := by
    rw [mul_add B]
    exact (energia hs hf hg h1 v).trans (add_le_add (sumaCruz v.1 _ h₁) (sumaCruz v.2 _ h₂))
  have hl : γ*(X+Y) ≤ 4*s*B := by
    have ha := sumaAbs v.1 (2*B) γ
    have hb := sumaAbs v.2 (2*B) γ
    have hh := mul_le_mul_of_nonneg_left he hγ.le
    by_cases hz : B = 0
    · have hsum : (∑ i, (v.1 i)^2) + ∑ j, (v.2 j)^2 ≤ 0 := by
        rw [hz,zero_mul] at he
        exact nonpos_of_mul_nonpos_right he hγ
      have hz' (u : Fin s → ℝ) (hu : (∑ i, (u i)^2) ≤ 0) : ∑ i, |u i| = 0 := by
        refine sum_eq_zero fun i _ => ?_
        have hq := (single_le_sum (f:=fun k => (u k)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hu
        exact abs_eq_zero.mpr (by nlinarith)
      have hx' : X = 0 := hz' _ (by linarith [show 0 ≤ ∑ j, (v.2 j)^2 from sum_nonneg fun _ _ => sq_nonneg _])
      have hy' : Y = 0 := hz' _ (by linarith [show 0 ≤ ∑ i, (v.1 i)^2 from sum_nonneg fun _ _ => sq_nonneg _])
      simp [hx',hy',hz]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hB (Ne.symm hz))
    change 2*(2*B)*γ*X ≤ _ at ha
    change 2*(2*B)*γ*Y ≤ _ at hb
    linarith only [ha,hb,hh,mul_nonneg hs'.le (sq_nonneg B)]
  have aux (u a : Fin s → ℝ) (w : ℝ) (hw : |w + ∑ i, a i * u i| ≤ B)
      (ha : ∀ i, |a i| ≤ C/s) (hu : (∑ i, |u i|) ≤ X+Y) :
      |w| ≤ coste C γ * B := by
    have ht : |∑ i, a i * u i| ≤ C/s * (X+Y) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C/s))
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
    have hh := abs_sub (w + ∑ i, a i * u i) (∑ i, a i * u i)
    rw [add_sub_cancel_right] at hh
    refine (hh.trans (add_le_add hw ht)).trans ?_
    rw [coste,add_mul,one_mul]
    refine add_le_add le_rfl ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hs' hγ]
    linarith only [mul_le_mul_of_nonneg_left hl h0.le]
  apply (parLe (by unfold coste; positivity)).mpr
  exact ⟨fun i => aux v.2 (cen p i) _ (h₁ i) (hc i) (le_add_of_nonneg_left hx),
    fun j => aux v.1 (fun i => cen p i j) _ (h₂ j) (fun i => hc i j) (le_add_of_nonneg_right hy)⟩

variable {W : Fin s → Fin s → ℝ} {a : ℝ}

def expo (W : Fin s → Fin s → ℝ) (v : Par s) (i j : Fin s) :=
  W i j + v.1 i + v.2 j

def resto (W : Fin s → Fin s → ℝ) (v : Par s) (i j : Fin s) :=
  1 + v.1 i + v.2 j - Real.exp (expo W v i j)

def junta (p f : Fin s → Fin s → ℝ) : Par s :=
  (fun i => ∑ j, p i j * f i j, fun j => ∑ i, p i j * f i j)

theorem juntaLe (h : bistocastica p) {f g : Fin s → Fin s → ℝ} (hd : 0 ≤ δ)
    (hf : ∀ i j, |f i j - g i j| ≤ δ) : ‖junta p f - junta p g‖ ≤ δ := by
  have aux (u v w : Fin s → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 1)
      (hv : ∀ i, |v i - w i| ≤ δ) :
      |(∑ i, u i * v i) - ∑ i, u i * w i| ≤ δ := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, u i * δ := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_sub,abs_mul,abs_of_nonneg (hu i)]
        exact mul_le_mul_of_nonneg_left (hv i) (hu i)
      _ = _ := by rw [← sum_mul,ht,one_mul]
  exact (parLe hd).mpr ⟨fun i => aux (p i) (f i) (g i) (h.1 i) (h.2.1 i) (hf i),
    fun j => aux (fun i => p i j) (fun i => f i j) (fun i => g i j)
      (fun i => h.1 i j) (h.2.2 j) (fun i => hf i j)⟩

theorem expAcotada {v : Par s} (hw : ∀ i j, |W i j| ≤ a)
    (he : a ≤ δ) (hv : ‖v‖ ≤ δ) (i j : Fin s) : |expo W v i j| ≤ 3*δ := by
  obtain ⟨h₁,h₂⟩ := (parLe ((norm_nonneg _).trans hv)).mp hv
  unfold expo
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((hw i j).trans he) (h₁ i))) (h₂ j)).trans_eq (by ring))

theorem diferenciaExp {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (h1 : R ≤ 1) :
    |(a - Real.exp a) - (b - Real.exp b)| ≤ 2*R * |a-b| := by
  have aux (x y : ℝ) (h : |y| ≤ R) : x - Real.exp x - (y - Real.exp y) ≤
      2*R*|x-y| := by
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
    rw [← Real.exp_add,show y+(x-y) = x by ring] at h'
    calc
      _ ≤ (1-Real.exp y)*(x-y) := by linarith only [h']
      _ ≤ _ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul,abs_sub_comm 1]
        exact mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le (h.trans h1)).trans
          (mul_le_mul_of_nonneg_left h (by norm_num))) (abs_nonneg _)
  have hh := aux b a ha
  rw [abs_sub_comm b a] at hh
  exact abs_le.mpr ⟨by linarith only [hh],aux a b hb⟩

def rhs (p W : Fin s → Fin s → ℝ) (v : Par s) := junta p (resto W v)

theorem lip (hp : bistocastica p) (hw : ∀ i j, |W i j| ≤ a)
    (hδ : 0 ≤ δ) (he : a ≤ δ) (h1 : 3*δ ≤ 1)
    {v u : Par s} (hv : ‖v‖ ≤ δ) (hu : ‖u‖ ≤ δ) :
    ‖rhs p W v - rhs p W u‖ ≤ 12*δ*‖v-u‖ := by
  refine juntaLe hp (by positivity) fun i j => ?_
  have h := diferenciaExp (expAcotada hw he hv i j) (expAcotada hw he hu i j) h1
  have ht : |expo W v i j - expo W u i j| ≤ 2*‖v-u‖ := by
    rw [show expo W v i j - expo W u i j =
        (v-u).1 i + (v-u).2 j by simp only [expo,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]; ring,
        two_mul]
    exact (abs_add_le _ _).trans (add_le_add ((coords _).1 i) ((coords _).2 j))
  rw [show resto W v i j - resto W u i j = (expo W v i j - Real.exp (expo W v i j)) -
      (expo W u i j - Real.exp (expo W u i j)) by unfold resto expo; ring]
  exact h.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))

theorem inicio (hp : bistocastica p) (hw : ∀ i j, |W i j| ≤ a)
    (ha : 0 ≤ a) (h1 : a ≤ 1) : ‖rhs p W 0‖ ≤ 2*a := by
  have hz : junta p (fun _ _ => 0) = 0 := by ext i <;> simp [junta]
  have h := juntaLe (f:=resto W 0) (g:=fun _ _ => 0) hp (by positivity : 0 ≤ 2*a)
    (fun i j => by
      simp only [resto,expo,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,add_zero,sub_zero]
      rw [abs_sub_comm]
      exact (Real.abs_exp_sub_one_le ((hw i j).trans h1)).trans
        (mul_le_mul_of_nonneg_left (hw i j) (by norm_num)))
  rwa [hz,sub_zero] at h

theorem fijo (F : Par s → Par s) (hδ : 0 ≤ δ) (h0 : ‖F 0‖ ≤ δ/2)
    (hl : ∀ v u, ‖v‖ ≤ δ → ‖u‖ ≤ δ → ‖F v-F u‖ ≤ (1/2)*‖v-u‖) :
    ∃ v, ‖v‖ ≤ δ ∧ F v = v := by
  let S := Metric.closedBall (0 : Par s) δ
  have mem (v : Par s) : v ∈ S ↔ ‖v‖ ≤ δ := by simp [S]
  have hzero : (0 : Par s) ∈ S := (mem _).mpr (by simpa using hδ)
  have hs : Set.MapsTo F S S := by
    intro v hv
    have hv' := (mem v).mp hv
    have hd := hl v 0 hv' ((mem 0).mp hzero)
    rw [sub_zero] at hd
    apply (mem _).mpr
    have hh := norm_add_le (F v - F 0) (F 0)
    rw [sub_add_cancel] at hh
    linarith only [hh,hv',hd,h0]
  have hcontr : ContractingWith (1/2) (hs.restrict F S S) := by
    refine ⟨one_half_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x.val) (F y.val) ≤ ((1/2 : NNReal) : ℝ) * dist x.val y.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      hl x y ((mem _).mp x.property) ((mem _).mp y.property)
  obtain ⟨v,hv,hf,_⟩ := ContractingWith.exists_fixedPoint'
    (show IsComplete S from Metric.isClosed_closedBall.isComplete)
    hs hcontr hzero (edist_ne_top _ _)
  exact ⟨v,(mem v).mp hv,hf⟩

theorem resuelve (hp : bistocastica p) (hw : ∀ i j, |W i j| ≤ a)
    {K : ℝ} (hk : 1 ≤ K) (hj : ∀ v, ‖v‖ ≤ K*‖J p v‖)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (he : 4*K*a ≤ δ) (h1 : 24*K*δ ≤ 1) :
    ∃ v, ‖v‖ ≤ δ ∧ J p v = rhs p W v := by
  have hk' := zero_lt_one.trans_le hk
  have he' : a ≤ δ := by nlinarith only [ha,he,mul_le_mul_of_nonneg_right hk ha]
  have h1' : 3*δ ≤ 1 := by nlinarith only [hδ,h1,mul_le_mul_of_nonneg_right hk hδ]
  have hinj : Function.Injective (J p) := by
    intro u v huv
    have h := hj (u-v)
    rw [map_sub,huv,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hsur : ∀ y : Par s, ∃ x, J p x = y := LinearMap.injective_iff_surjective.mp hinj
  choose F hF using hsur
  let T := fun v => F (rhs p W v)
  have ht (v) : J p (T v) = rhs p W v := hF _
  have h0 : ‖T 0‖ ≤ δ/2 := by
    have h := hj (T 0)
    rw [ht] at h
    linarith only [h,he,mul_le_mul_of_nonneg_left (inicio hp hw ha (by linarith)) hk'.le]
  have hl (v u : Par s) (hv : ‖v‖ ≤ δ) (hu : ‖u‖ ≤ δ) :
      ‖T v - T u‖ ≤ (1/2)*‖v-u‖ := by
    have h := hj (T v - T u)
    rw [map_sub,ht,ht] at h
    linarith only [h,mul_le_mul_of_nonneg_left (lip hp hw hδ he' h1' hv hu) hk'.le,
      mul_le_mul_of_nonneg_right h1 (norm_nonneg (v-u))]
  obtain ⟨v,hv,ht'⟩ := fijo T hδ h0 hl
  exact ⟨v,hv,by simpa only [ht'] using ht v⟩

def bruta (p W : Fin s → Fin s → ℝ) (v : Par s) (i j : Fin s) :=
  p i j * Real.exp (expo W v i j)

theorem fila (r x y : Fin s → ℝ) (t : ℝ)
    (hr : ∑ i, r i = 1)
    (he : t + (∑ i, (r i - (s:ℝ)⁻¹) * y i) =
      ∑ i, r i * (1 + t + y i - x i)) :
    ∑ i, r i * x i = 1 + (s:ℝ)⁻¹ * ∑ i, y i := by
  simp only [mul_sub,sub_mul,mul_add,sum_sub_distrib,sum_add_distrib,mul_one,← sum_mul,
    ← mul_sum,hr,one_mul] at he
  linarith only [he]

theorem iguala (hs : 0 < s) (hp : bistocastica p)
    {v : Par s} (h : J p v = rhs p W v) (hv : ‖v‖ ≤ δ) :
    ∃ d : ℝ, |d-1| ≤ δ ∧ (∀ i, ∑ j, bruta p W v i j = d) ∧
      (∀ j, ∑ i, bruta p W v i j = d) := by
  let d := 1 + (s:ℝ)⁻¹ * ∑ j, v.2 j
  let e := 1 + (s:ℝ)⁻¹ * ∑ i, v.1 i
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hf (i : Fin s) : ∑ j, bruta p W v i j = d :=
    fila (p i) (fun j => Real.exp (expo W v i j)) v.2 (v.1 i) (hp.2.1 i)
      (congrFun (congrArg Prod.fst h) i)
  have hg (j : Fin s) : ∑ i, bruta p W v i j = e := by
    refine fila (fun i => p i j) (fun i => Real.exp (expo W v i j)) v.1 (v.2 j) (hp.2.2 j) ?_
    refine (congrFun (congrArg Prod.snd h) j).trans ?_
    change (∑ i, p i j * resto W v i j) = _
    exact sum_congr rfl fun i _ => by unfold resto; ring
  have he : d = e := by
    have hm := sum_comm (s:=univ) (t:=univ) (f:=bruta p W v)
    simp only [hf,hg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
    exact mul_left_cancel₀ hs'.ne' hm
  refine ⟨d,?_,hf,fun j => (hg j).trans he.symm⟩
  unfold d
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (inv_pos.mpr hs'),inv_mul_le_iff₀ hs']
  have h₂ := ((parLe ((norm_nonneg _).trans hv)).mp hv).2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h₂ j).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem cociente {d t : ℝ} (hδ : 0 ≤ δ) (h₁ : 4*δ ≤ 1) (hd : |d-1| ≤ δ)
    (ht : |t| ≤ 3*δ) : |Real.exp t/d - 1| ≤ 14*δ := by
  have hd' : 1/2 ≤ d := by linarith [(abs_le.mp hd).1]
  have hp : 0 < d := by linarith
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have he := (Real.abs_exp_sub_one_le (ht.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))
  have h := abs_sub (Real.exp t-1) (d-1)
  rw [sub_sub_sub_cancel_right] at h
  linarith only [h,hd,he,mul_le_mul_of_nonneg_left hd' hδ]

theorem logCociente {d t : ℝ} (hδ : 0 ≤ δ) (h₁ : 4*δ ≤ 1) (hd : |d-1| ≤ δ)
    (ht : |t| ≤ 3*δ) : |Real.log (Real.exp t/d)| ≤ 5*δ := by
  have hp : 0 < d := by linarith only [h₁,(abs_le.mp hd).1]
  have hlog : |Real.log d| ≤ 2*δ := by
    rcases le_total d 1 with hu|hl
    · exact logCerca hδ (by linarith) (by linarith only [(abs_le.mp hd).1]) hu
    · rw [abs_of_nonneg (Real.log_nonneg hl)]
      linarith only [Real.log_le_sub_one_of_pos hp,(abs_le.mp hd).2,hδ]
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp]
  exact (abs_sub _ _).trans ((add_le_add ht hlog).trans_eq (by ring))

def Equilibrio (A : Finset (Fin s × Fin s)) (C σ : ℝ)
    (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ) : Prop :=
  Clase M C σ ∧
    (∀ i, ∑ j, M i j = 1) ∧ (∀ j, ∑ i, M i j = 1) ∧
    (∀ i j, (if (i,j) ∈ A then (1:ℝ) else 0) = u i * v j * M i j) ∧
    0 < (∏ i, u i) * ∏ j, v j

def Escalado (A : Finset (Fin s × Fin s)) (C σ : ℝ) : Prop :=
  ∃ M u v, Equilibrio A C σ M u v

def Cercano (A : Finset (Fin s × Fin s)) (p : Fin s → Fin s → ℝ) (C σ δ : ℝ) : Prop :=
  ∃ M u v, Equilibrio A C σ M u v ∧
    ∀ i j, p i j ≠ 0 → |M i j/p i j - 1| ≤ 14*δ ∧ |Real.log (M i j/p i j)| ≤ 5*δ

theorem regular (hs : 0 < s) (hp : bistocastica p) (hg : segunda p γ)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (hC : 1 ≤ C)
    (hd : ∀ i j, p i j ≤ C/s)
    {A : Finset (Fin s × Fin s)} {u v : Fin s → ℝ}
    (hw : ∀ i j, |W i j| ≤ a)
    (hb : ∀ i j, semilla p W i j = binaria A i j * Real.exp (u i + v j))
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (he : 4*coste C γ*a ≤ δ)
    (hsmall : 24*coste C γ*δ ≤ 1) (hgap : 28*C*δ ≤ γ) :
    Cercano A p (2*C) (1-γ/2) δ := by
  have h0 := zero_lt_one.trans_le hC
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hk : 1 ≤ coste C γ := le_add_of_nonneg_right (by positivity)
  have hc (i j : Fin s) : |cen p i j| ≤ C/s := by
    have hle : (s:ℝ)⁻¹ ≤ C/s := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hC hs'.le
    unfold cen
    exact abs_le.mpr ⟨by linarith [hp.1 i j],by linarith [hd i j,inv_nonneg.mpr hs'.le]⟩
  obtain ⟨x,hx,hJ⟩ := resuelve hp hw hk (jacobiano hs hp.2.1 hg hγ h1 hC hc) ha hδ he hsmall
  obtain ⟨d,hd',hf,hg'⟩ := iguala hs hp hJ hx
  have h4 : 4*δ ≤ 1 := by linarith only [hsmall,mul_le_mul_of_nonneg_right hk hδ,hδ]
  have h14 : 14*δ ≤ 1 := by linarith only [hgap,mul_le_mul_of_nonneg_right hC hδ,hδ,h1]
  have hd0 : 0 < d := by linarith only [h4,(abs_le.mp hd').1]
  have ha' : a ≤ δ := by linarith only [ha,he,mul_le_mul_of_nonneg_right hk ha]
  let M := fun i j => bruta p W x i j / d
  have hf' (i : Fin s) : ∑ j, M i j = 1 := by
    unfold M
    rw [← sum_div,hf,div_self hd0.ne']
  have hg'' (j : Fin s) : ∑ i, M i j = 1 := by
    unfold M
    rw [← sum_div,hg',div_self hd0.ne']
  have hdiff (i j : Fin s) : |M i j - p i j| ≤ C/s*(14*δ) := by
    rw [show M i j - p i j = p i j * (Real.exp (expo W x i j)/d - 1) by
      unfold M bruta; rw [mul_sub,mul_one,← mul_div_assoc],abs_mul,abs_of_nonneg (hp.1 i j)]
    exact mul_le_mul (hd i j) (cociente hδ h4 hd' (expAcotada hw ha' hx i j))
      (abs_nonneg _) (by positivity)
  have hm (i j : Fin s) : 0 ≤ M i j ∧ M i j ≤ 2*C/s := by
    refine ⟨div_nonneg (mul_nonneg (hp.1 i j) (Real.exp_pos _).le) hd0.le,?_⟩
    rw [mul_div_assoc]
    linarith only [(abs_le.mp (hdiff i j)).2,hd i j,
      mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ C/s)]
  have he' (i j : Fin s) : |M i j - p i j| ≤ (γ/2)/s := by
    refine (hdiff i j).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hgap]) hs'.le
  refine ⟨M,fun i => d * Real.exp (-(u i + x.1 i)),fun j => Real.exp (-(v j + x.2 j)),
    ⟨perturba hs hg hγ h1 hf' hC hm he',hf',hg'',?_,?_⟩,?_⟩
  · intro i j
    change binaria A i j = d * Real.exp (-(u i + x.1 i)) * Real.exp (-(v j + x.2 j)) * M i j
    have hm' : bruta p W x i j =
        binaria A i j * Real.exp ((u i + x.1 i) + (v j + x.2 j)) := by
      rw [bruta,expo,Real.exp_add,Real.exp_add,← mul_assoc,← mul_assoc,
        show p i j * Real.exp (W i j) = _ from hb i j]
      rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
    unfold M
    rw [hm',Real.exp_add,Real.exp_neg,Real.exp_neg]
    have hu := Real.exp_pos (u i + x.1 i)
    have hv := Real.exp_pos (v j + x.2 j)
    field_simp
    ring
  · exact mul_pos (prod_pos fun i _ => mul_pos hd0 (Real.exp_pos _))
      (prod_pos fun j _ => Real.exp_pos _)
  · intro i j hj
    have hh : M i j/p i j = Real.exp (expo W x i j)/d := by
      unfold M bruta
      rw [mul_div_assoc,mul_div_cancel_left₀ _ hj]
    rw [hh]
    have ht := expAcotada hw ha' hx i j
    exact ⟨cociente hδ h4 hd' ht,logCociente hδ h4 hd' ht⟩

/-- Los parámetros del escalado se eligen antes de la trayectoria.
La dimensión sólo debe bastar para que la difusión quede bajo el umbral. -/
theorem llegadaCercana (hC : 1 ≤ C) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {c ε : ℝ}
        {R G : Fin (n-t) → Fin n},
        0 < n-t → Perfil π t z q C c γ → Baja π t z q ε →
        0 ≤ ε → ε ≤ ε₀ → C/((n-t:ℕ):ℝ) ≤ ε → numerados π t z R G →
        Cercano (mascara π t z R G) (axialReal (vivas π t z) q R G)
          (2*C) (1-γ/2) (40*coste C γ*ε) := by
  let K := coste C γ
  have h0 := zero_lt_one.trans_le hC
  have hk : 0 < K := by unfold K coste; positivity
  let d := min (1/(24*K)) (γ/(28*C))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min (1/2) (d/(40*K)),by positivity,?_⟩
  intro n t π z q c ε R G hs h hb he he' hd' hr
  obtain ⟨hw,hu⟩ := le_min_iff.mp he'
  obtain ⟨W,u,v,hW,hv⟩ := factoriza h hb he hw hd' R G
  have hf := bistocasticaReal hr h.pos h.eq
  have hp (i j : Fin (n-t)) : axialReal (vivas π t z) q R G i j ≤ C/((n-t:ℕ):ℝ) := by
    unfold axialReal
    split
    next h' => exact h.dif _ _ h'
    next => positivity
  have hu' : 40*K*ε ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 40*K)).mp hu
  refine regular (δ:=40*K*ε) hs hf (h.gap R G hr) hγ h1 hC hp hW hv
    (by positivity) (by positivity) ?_ ?_ ?_
  · change 4*K*(10*ε) ≤ 40*K*ε
    exact le_of_eq (by ring)
  · change 24*K*(40*K*ε) ≤ 1
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 24*K)).mp (hu'.trans (min_le_left _ _))
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 28*C)).mp (hu'.trans (min_le_right _ _))

theorem llegada (hC : 1 ≤ C) (hγ : 0 < γ) (h1 : γ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {c ε : ℝ}
        {R G : Fin (n-t) → Fin n},
        0 < n-t → Perfil π t z q C c γ → Baja π t z q ε →
        0 ≤ ε → ε ≤ ε₀ → C/((n-t:ℕ):ℝ) ≤ ε → numerados π t z R G →
        Escalado (mascara π t z R G) (2*C) (1-γ/2) := by
  obtain ⟨e,he,h⟩ := llegadaCercana hC hγ h1
  refine ⟨e,he,?_⟩
  intro n t π z q c ε R G hs hr hb h0 hε hd hn
  obtain ⟨M,u,v,hm,_⟩ := h hs hr hb h0 hε hd hn
  exact ⟨M,u,v,hm⟩


open ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTramo ReinasTasas ReinasExistencia

/-- El umbral de longitud de las oblicuas y la brecha se fijan antes
de b. La hipótesis de masa pequeña se deduce de la propia difusión. -/
theorem fisica :
    ∃ C σ α₀ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < α₀ ∧
      ∀ α, 0 < α → α ≤ α₀ → ∀ b : ℝ, 0 < b → b < 1 →
      ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop, 0 < n →
      ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
      totalTC (Dfis m n) π (parada b n) z < ρ → Corto π (parada b n) z α →
      ∀ R G, numerados π (parada b n) z R G →
        Escalado (mascara π (parada b n) z R G) C σ := by
  obtain ⟨B,c,γ,hB,_,hγ,h1,h⟩ := reconstruccionFisica
  let C := max 1 B
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨e,he,hf⟩ := llegada hC hγ h1
  refine ⟨2*C,1-γ/2,e/B,by linarith,by linarith,by positivity,?_⟩
  intro α hα hu b hb hb'
  obtain ⟨r,hr,h⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  refine ⟨r,hr,fun ρ hp hp' => ?_⟩
  obtain ⟨a,h⟩ := h ρ hp hp'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := h m hm
  filter_upwards [eventually_ge_atTop (max N N₀),eventually_ge_atTop ⌈C/(B*α)/b⌉₊] with n hn hn'
  intro h0 π z hz hd hco R G hRG
  obtain ⟨_,htn,hbₙ⟩ := hN₀ n (by omega) h0
  have hs := Nat.sub_pos_of_lt htn
  have hR := reconstruyeTC (hN n (by omega) h0 π (parada b n) le_rfl z hz (by linarith only [hd,hp]))
  have hlow := ReinasTrayecto.baja hB.le hR hco
  have hsize : C/((n-parada b n:ℕ):ℝ) ≤ B*α := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < ((n-parada b n:ℕ):ℝ)),mul_comm]
    apply (div_le_iff₀ (by positivity : 0 < B*α)).mp
    refine le_trans ?_ (hbₙ _ le_rfl)
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'))
  refine hf hs (c:=c) ?_ hlow (by positivity) ?_ hsize hRG
  · exact ⟨hR.pos,hR.eq,fun i j hv => (hR.dif i j hv).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)),hR.vac,hR.bethe,hR.gap⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hB).mp hu

end
end ReinasNexos.Escala
