import ReinasFibras.GramFisico

/-! Control uniforme del término de determinante. Se aplica λ ≤ exp (λ-1)
a los valores propios del producto del adjunto con la matriz, y luego
a la inversa. La contribución diagonal de la identidad se cancela. -/
namespace ReinasFibras.Tubo
open Finset Filter Topology ReinasFirmada ReinasMetas.Exterior ReinasRefina
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasDiscos ReinasDoble.Equilibrio
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

variable {A r : ℝ} {n s : ℕ} {U : Atomos} {L R C : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ}

open scoped Matrix
open ReinasTrayecto hiding soporte
open ReinasFila.Fisico
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {B K b H : ℝ} {D : Finset ℕ} {j p J s₀ : ℕ}

/-- Una cota de determinante que no requiere la proximidad espectral
a la identidad. -/
theorem trazaDet (G : Matrix ι ι ℂ) :
    ‖G.det‖^2 ≤ Real.exp ((∑ j, ∑ i, ‖G i j‖^2) - Fintype.card ι) := by
  have hh := Matrix.isHermitian_transpose_mul_self G
  let μ := hh.eigenvalues
  have ht : Matrix.trace (Gᴴ * G) = ∑ i, (μ i:ℂ) := by
    conv_lhs => rw [hh.spectral_theorem]
    rw [Matrix.trace_mul_cycle,unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
    rfl
  have hs : ∑ i, μ i = ∑ j, ∑ i, ‖G i j‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,← ht,Complex.ofReal_sum,Matrix.trace]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  have hd : ‖G.det‖^2 = ∏ i, μ i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    have he := hh.det_eq_prod_eigenvalues
    rw [Matrix.det_mul,Matrix.det_conjTranspose] at he
    exact he
  have hc (i : ι) : μ i ≤ Real.exp (μ i - 1) := by
    linarith only [Real.add_one_le_exp (μ i - 1)]
  rw [hd]
  refine (prod_le_prod (fun i _ => Matrix.eigenvalues_conjTranspose_mul_self_nonneg G i)
    (fun i _ => hc i)).trans_eq ?_
  rw [← Real.exp_sum,sum_sub_distrib,hs,sum_const,card_univ,nsmul_eq_mul,mul_one]

def costeDet (x : ℝ) := 2*x + x^2

theorem trazaCentrada {G : Matrix ι ι ℂ} (hr : 0 ≤ r)
    (hg : ∀ i j, ‖(1-G) i j‖ ≤ r) :
    (∑ j, ∑ i, ‖G i j‖^2) - Fintype.card ι ≤ costeDet (Fintype.card ι * r) := by
  have he (i j : ι) :
      ‖G i j‖^2 ≤ (if i = j then 1+2*r else 0) + r^2 := by
    have h := hg i j
    rw [Matrix.sub_apply,Matrix.one_apply] at h
    by_cases hij : i = j
    · rw [if_pos hij] at h ⊢
      have h₀ := norm_sub_le (1:ℂ) (1-G i j)
      rw [sub_sub_cancel,norm_one] at h₀
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (h₀.trans (add_le_add le_rfl h)) 2).trans_eq (by ring)
    · rw [if_neg hij,zero_sub,norm_neg] at h
      rw [if_neg hij,zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine sub_le_iff_le_add.mpr ((sum_le_sum fun j _ => sum_le_sum fun i _ => he i j).trans_eq ?_)
  simp [sum_add_distrib,costeDet]
  <;> ring

theorem cotaLogDet {G : Matrix ι ι ℂ} (hn : G.det ≠ 0)
    (hr : 0 ≤ r) (hg : ∀ i j, ‖(1-G) i j‖ ≤ r)
    (hk : (Fintype.card ι:ℝ)*r ≤ K) :
    2 * Real.log ‖G.det‖ ≤ costeDet K := by
  have h := Real.log_le_log (pow_pos (norm_pos_iff.mpr hn) 2) (trazaDet G)
  rw [Real.log_exp,Real.log_pow,Nat.cast_ofNat] at h
  refine (h.trans (trazaCentrada hr hg)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hk (by norm_num))
    (pow_le_pow_left₀ (by positivity) hk 2)

theorem entradasInversa {G : Matrix ι ι ℂ} (hn : G.det ≠ 0)
    (hr : 0 ≤ r) (hg : ∀ i j, ‖(1-G) i j‖ ≤ r) (hi : filasC G⁻¹ H)
    (i j : ι) : ‖(1-G⁻¹) i j‖ ≤ H*r := by
  have he : G⁻¹*(1-G) = G⁻¹-1 := by
    rw [mul_sub,mul_one,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)]
  rw [← neg_sub G⁻¹,← he,Matrix.neg_apply,norm_neg,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hi i) hr))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg k j) (norm_nonneg _)

theorem dosLados {G : Matrix ι ι ℂ} (hn : G.det ≠ 0)
    (hr : 0 ≤ r) (hg : ∀ i j, ‖(1-G) i j‖ ≤ r)
    (hi : filasC G⁻¹ H) (hh : 1 ≤ H)
    (hk : (Fintype.card ι:ℝ)*r ≤ K) :
    |2 * Real.log ‖G.det‖| ≤ costeDet (H*K) := by
  have hh' := zero_le_one.trans hh
  have h0 := mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hr
  have hn' : G⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hn
  have hl := cotaLogDet hn' (mul_nonneg hh' hr) (entradasInversa hn hr hg hi)
    (show (Fintype.card ι:ℝ)*(H*r) ≤ H*K by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hk hh')
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_inv,Real.log_inv] at hl
  exact abs_le.mpr ⟨by linarith only [hl],
    cotaLogDet hn hr hg (hk.trans (le_mul_of_one_le_left (h0.trans hk) hh))⟩

def presupuesto (A K B : ℝ) := costeDet ((2*(2*(2*A)))*(K*(11*(2*B))))

theorem cotaRama {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (h : Listo Y A) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : s ≤ s₀) (hL : L ⊆ D) {z : ℂ} (hz : z ∈ tubo r)
    (hy : ∀ a ∈ fibrasFila (catalogo n D) D, 1 < a.card →
      ‖via n s₀ D a z‖ ≤ 5*B/s₀) :
    |2 * Real.log ‖detRama Y z‖| ≤ presupuesto A K B := by
  have hs' : (0:ℝ) < s := by exact_mod_cast Y.hs
  have hb := zero_le_one.trans hB
  have hk := zero_le_one.trans Y.hk
  have hc := Subset.refl (catalogo n D)
  obtain ⟨hm,hv,hn,hi⟩ := h.2.2 z hz
  have hf (a) (ha : a ∈ fibrasFila (catalogo n D) L) (ht : 1 < a.card) :
      ‖Y.x a z‖ ≤ 5*(2*B)/s := by
    have hd : a ∈ fibrasFila (catalogo n D) D :=
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hL⟩
    rw [Y.hcal a ha z]
    have hh := cotaCorreccion (w:=via n s₀ D) (v:=fun t i => Y.v i t) (z:=z)
      (by norm_num : 8*((1:ℝ)/8) ≤ 1) hv (tamanio hc (mem_filter.mp ha).1)
    refine hh.trans ((mul_le_mul_of_nonneg_left (hy a hd ht) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [← mul_div_assoc,show 2*(5*B) = 5*(2*B) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hs' (by exact_mod_cast hs)
  rw [detRama,detSoporte n Y.H]
  refine dosLados hn (by positivity : 0 ≤ 11*(2*B)/s)
    (onceEntradas R C hc hm (by linarith : 1 ≤ 2*B) hf) hi (by linarith) ?_
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right Y.ht (by positivity : 0 ≤ 11*(2*B)/s)).trans_eq
    (by rw [mul_assoc,mul_div_cancel₀ _ hs'.ne'])

/-- Se usan exactamente los mismos pesos y las mismas constantes para
el padre y cada hija. El coste no depende de la línea retirada. -/
theorem variacionDet {Z : MotoresFila n s j J p b B K r L}
    (hZ : TieneTubo Z A) (hw : PesosFila n s L B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : 1 < s) (hu : 76800*(2*(2*A))^2*B ≤ s) :
    ∃ c : ℂ → ℂ, LogRama Z.padre c ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, ∃ g : ℂ → ℂ, LogRama (Z.hija d hd) g ∧
        ∀ z ∈ tubo r, |(g z - c z).re| ≤ presupuesto A K B / 2 := by
  obtain ⟨h₁,h₂⟩ := listos hZ hw hA hB hs hu
  obtain ⟨c,hc⟩ := logDeRama h₁ hw
  refine ⟨c,hc,?_⟩
  intro d hd
  obtain ⟨g,hg⟩ := logDeRama (h₂ d hd) hw
  refine ⟨g,hg,?_⟩
  intro z hz
  have ht : z ∈ entorno A := by
    obtain ⟨u,hu',hz'⟩ := hz
    exact hZ.2.1 u hu' hz'
  have hm := (equilibrioPadre Z.padre.H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1
  have hy := (cotasFisicas hw.pos hB hw.dif hm (entornoAcotado hA z ht)).1
  have h₃ := abs_le.mp (cotaRama h₁ hA hB le_rfl (Subset.refl L) hz hy)
  have h₄ := abs_le.mp (cotaRama (h₂ d hd) hA hB (Nat.sub_le _ _) sdiff_subset hz hy)
  rw [Complex.sub_re,hg.parteReal z hz,hc.parteReal z hz]
  exact abs_le.mpr ⟨by linarith only [h₃.1,h₄.2],by linarith only [h₃.2,h₄.1]⟩

/-! Variación de la constante plana y de la acción axial. -/
variable {w : Finset ℕ → ℂ → ℂ} {d : Finset ℕ}

theorem planoSuc {m : ℕ} (hm : 0 < m) :
    (logPlano m - logPlano (m+1)).re ≤ 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hpos : 0 < (m:ℝ)+1 := by positivity
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hpos hm')) hm'.le
  have he : (m:ℝ)*(((m:ℝ)+1)/m - 1) = 1 := by field_simp <;> ring
  rw [he,Real.log_div hpos.ne' hm'.ne'] at hh
  simp only [logPlano,Complex.sub_re,Complex.ofReal_re,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Real.log_div hf.ne' (pow_ne_zero _ hm'.ne'),
    Real.log_div (mul_ne_zero hpos.ne' hf.ne') (pow_ne_zero _ hpos.ne'),
    Real.log_mul hpos.ne' hf.ne',Real.log_pow]
  linarith only [hh]

theorem planoBaja (hs : 1 < s) : (logPlano (s-1) - logPlano s).re ≤ 1 := by
  have h := planoSuc (m:=s-1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h

def localAccion (Y : DatosRama n s J p b B K r D L R C w) :=
  ReinasCorrespondencia.accion (catalogo n D) (viva L Y.x)

theorem activaAccion (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ) (z : ℂ) :
    ReinasCorrespondencia.accion U (viva L w) z = ∑ e ∈ fibrasFila U L, w e z := by
  simp only [ReinasCorrespondencia.accion,viva,fibrasFila,sum_filter]

theorem unaAccion {v : ℕ → ℂ → ℂ} {z : ℂ}
    (hc : Calibre U (L \ d) w x v) (hv : ∀ a ∈ fibrasFila U (L \ d), ‖∑ i ∈ a, v i z‖ ≤ 1/2)
    (a : Finset ℕ) (ha : a ∈ fibrasFila U L) :
    ‖viva (L \ d) x a z - w a z‖ ≤
      (∑ i ∈ a, ((if i ∈ d then 1 else 0) + 2*‖v i z‖)) * ‖w a z‖ := by
  have hp (i : ℕ) : (0:ℝ) ≤ if i ∈ d then 1 else 0 := by split <;> simp
  by_cases h : a ⊆ L \ d
  · have ha' : a ∈ fibrasFila U (L \ d) := mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩
    rw [ReinasMetas.Exterior.activa ha',hc a ha' z,← mul_sub_one,norm_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ((Complex.norm_exp_sub_one_le
      ((hv a ha').trans (by norm_num))).trans ?_) (norm_nonneg _)
    rw [sum_add_distrib,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_left (sum_nonneg fun i _ => hp i))
  · obtain ⟨i,hi,hi'⟩ := not_subset.mp h
    have hid : i ∈ d := by
      by_contra he
      exact hi' (mem_sdiff.mpr ⟨(mem_filter.mp ha).2 hi,he⟩)
    rw [viva,if_neg h,zero_sub,norm_neg]
    apply le_mul_of_one_le_left (norm_nonneg _)
    have ht (i) (_ : i ∈ a) : (0:ℝ) ≤ (if i ∈ d then 1 else 0) + 2*‖v i z‖ :=
      add_nonneg (hp i) (by positivity)
    exact (show (1:ℝ) ≤ (if i ∈ d then 1 else 0) + 2*‖v i z‖ by
      rw [if_pos hid]; exact le_add_of_nonneg_right (by positivity)).trans (single_le_sum ht hi)

theorem cambioAccion {v : ℕ → ℂ → ℂ} {z : ℂ} {M : ℝ}
    (hc : Calibre U (L \ d) w x v) (hv : ∀ a ∈ fibrasFila U (L \ d), ‖∑ i ∈ a, v i z‖ ≤ 1/2)
    (hL : ∀ i ∈ L, ∑ a ∈ ramaFila U L i, ‖w a z‖ ≤ 5)
    (hd : d.card ≤ 4) (hm : ∑ i ∈ L, ‖v i z‖ ≤ M) :
    ‖ReinasCorrespondencia.accion U (viva (L \ d) x) z -
      ReinasCorrespondencia.accion U (viva L w) z‖ ≤ (4+2*M)*5 := by
  let f (i : ℕ) := ((if i ∈ d then 1 else 0) + 2*‖v i z‖)
  have he : ReinasCorrespondencia.accion U (viva (L \ d) x) z =
      ∑ a ∈ fibrasFila U L, viva (L \ d) x a z := by
    rw [ReinasCorrespondencia.accion]
    refine (sum_subset (filter_subset (· ⊆ L) U) ?_).symm
    intro a ha ha'
    have h : ¬a ⊆ L \ d := fun h => ha' (mem_filter.mpr ⟨ha,h.trans sdiff_subset⟩)
    exact if_neg h
  have hsum : (∑ a ∈ fibrasFila U L, (∑ i ∈ a, f i) * ‖w a z‖) =
      ∑ i ∈ L, f i * ∑ a ∈ ramaFila U L i, ‖w a z‖ := by
    simp only [ramaFila,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s:=L)]
    refine sum_congr rfl fun a ha => ?_
    have hi : L.filter (fun i => i ∈ a) = a := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp ha).2 h)
    rw [← sum_filter,hi,← sum_mul]
  rw [he,activaAccion,← sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (sum_le_sum (unaAccion hc hv))).trans ?_
  change (∑ a ∈ fibrasFila U L, (∑ i ∈ a, f i) * ‖w a z‖) ≤ _
  rw [hsum]
  have hs : ∑ i ∈ L, f i ≤ 4+2*M := by
    unfold f
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hh : (L.filter (· ∈ d)).card ≤ 4 :=
      (card_le_card fun _ h => (mem_filter.mp h).2).trans hd
    exact add_le_add (by exact_mod_cast hh) (mul_le_mul_of_nonneg_left hm (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 5))
  rw [sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hL _ hi) ?_
  unfold f
  split <;> positivity

theorem accionFila {Z : MotoresFila n s j J p b B K r L}
    (hZ : TieneTubo Z A) (hw : PesosFila n s L B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    {d : Finset ℕ} {hd : d ∈ opciones n L j} (h : Listo (Z.hija d hd) A)
    {z : ℂ} (hz : z ∈ tubo r) :
    ‖localAccion (Z.hija d hd) z - localAccion Z.padre z‖ ≤
      (4+2*costeCalibre K A B)*5 := by
  have ht : z ∈ entorno A := by
    obtain ⟨u,hu,hz'⟩ := hz
    exact hZ.2.1 u hu hz'
  have hm := (equilibrioPadre Z.padre.H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1
  have hy := (cotasFisicas hw.pos hB hw.dif hm (entornoAcotado hA z ht)).2
  have hh := tamanio (Subset.refl (catalogo n L)) (mem_filter.mp (mem_filter.mp hd).1).1
  unfold localAccion
  rw [hZ.1]
  refine cambioAccion (Z.hija d hd).hcal (fasePequena h hz) hy hh ?_
  have hx := (hZ.2.2.2 d hd).2.2 z ht
  have hu := sum_le_sum (s:=L) (fun i _ => hx.2.1 i)
  rw [sum_const,nsmul_eq_mul] at hu
  have hs := Z.padre.hs
  have ha := zero_le_one.trans (show 1 ≤ A by linarith)
  have hb := zero_le_one.trans hB
  exact hu.trans ((mul_le_mul_of_nonneg_right Z.padre.ht
    (by positivity : 0 ≤ 80*(2*(2*A))*B/s)).trans_eq
    (by unfold costeCalibre; rw [mul_assoc,mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)]))

end
end ReinasFibras.Tubo
