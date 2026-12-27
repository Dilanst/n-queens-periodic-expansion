import ReinasFibras.LogGram

/-! La calibración de una hija es compleja. Sobre el segmento real, la
suma de las partes imaginarias de los márgenes, ponderadas por las
fases de las líneas, obliga a cada peso a ser real. -/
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

open ReinasTrayecto hiding soporte
open ReinasMascara ReinasFila.Fisico
variable {B K b : ℝ} {D : Finset ℕ} {j p J s₀ : ℕ} {w : Finset ℕ → ℂ → ℂ}

/-- El tensor de columnas del germen y el Gram axial difieren sólo
en el nombre de las líneas. -/
def nombres (n : ℕ) (L : Finset ℕ) : L ≃ (soporte n L) :=
  Equiv.ofBijective (fun i => ⟨nombre n i,(pertenece n i L).mpr i.property⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (inyectivo n (congrArg Subtype.val h))
    · rintro ⟨t,ht⟩
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      exact ⟨⟨k,hk⟩,rfl⟩)

def soporteGram (n : ℕ) (U : Atomos) (L R C : Finset ℕ) (s : ℕ)
    (x : Finset ℕ → ℂ → ℂ) :=
  gramCorregida (soporte n L) (soporte n R) (soporte n C) s
    (fibrasFila U L) (columna n) (viva L x)

theorem renombra (n : ℕ) (H : FondoAxial U L R C s)
    (x : Finset ℕ → ℂ → ℂ) (z : ℂ) :
    (soporteGram n U L R C s x z).submatrix (nombres n L) (nombres n L) =
      gramAxial U L R C s x z := by
  have hs (i : L) : signoEjes (soporte n L) (soporte n R) (soporte n C)
      (nombres n L i) = signo R C i := by
    change (if nombre n i ∈ soporte n R then (1:ℂ)
      else if nombre n i ∈ soporte n C then -1 else 0) = _
    by_cases hr : i.val ∈ R
    · simp [pertenece,signo,hr,show i.val ∉ C from disjoint_left.mp H.separa hr]
    · by_cases hc : i.val ∈ C <;> simp [pertenece,signo,hr,hc]
  apply Matrix.ext
  intro i k
  simp only [Matrix.submatrix_apply,soporteGram,gramCorregida,Matrix.add_apply,
    proyeccion,proyUno,hs,Complex.ofReal_natCast,gramAxial,ReinasDoble.Equilibrio.entrada,ramaFila,sum_filter]
  congr 1
  · refine sum_congr rfl fun a ha => ?_
    change columna n a (nombre n i) * viva L x a z * columna n a (nombre n k) = _
    rw [ReinasMetas.Exterior.activa ha,leeColumna,leeColumna]
    split_ifs <;> simp
  · ring

theorem detSoporte (n : ℕ) (H : FondoAxial U L R C s)
    (x : Finset ℕ → ℂ → ℂ) (z : ℂ) :
    (soporteGram n U L R C s x z).det = (gramAxial U L R C s x z).det := by
  rw [← renombra n H x z,Matrix.det_submatrix_equiv_self]

theorem fase {a : ℝ} {u : ℂ} (ha : 0 ≤ a) (hu : ‖u‖ ≤ 1/2) :
    0 ≤ u.im * ((a:ℂ)*Complex.exp u).im := by
  have h := abs_lt.mp ((Complex.abs_im_le_norm u).trans_lt
    (hu.trans_lt (by linarith only [Real.two_le_pi] : (1:ℝ)/2 < Real.pi)))
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,Complex.exp_im]
  rcases lt_trichotomy u.im 0 with h' | h' | h'
  · exact mul_nonneg_of_nonpos_of_nonpos h'.le (mul_nonpos_of_nonneg_of_nonpos ha
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (Real.sin_neg_of_neg_of_neg_pi_lt h' h.1).le))
  · rw [h',zero_mul]
  · exact mul_nonneg h'.le (mul_nonneg ha (mul_nonneg (Real.exp_pos _).le
      (Real.sin_pos_of_pos_of_lt_pi h' h.2).le))

theorem realPorMargen {v : ℕ → ℂ → ℂ} {z : ℂ}
    (hm : Margen U L x z) (hcal : Calibre U L w x v)
    (hw : ∀ a, ∃ c : ℝ, 0 ≤ c ∧ w a z = c)
    (hk : ∀ a ∈ fibrasFila U L, ‖∑ i ∈ a, v i z‖ ≤ 1/2) :
    ∀ a ∈ fibrasFila U L, conj (x a z) = x a z := by
  let u (a : Finset ℕ) := ∑ i ∈ a, v i z
  have hn (a) (ha : a ∈ fibrasFila U L) : 0 ≤ (u a).im * (x a z).im := by
    obtain ⟨c,hc,h⟩ := hw a
    rw [hcal a ha z,h]
    exact fase hc (hk a ha)
  have h0 : (∑ i ∈ L, (v i z).im * ∑ a ∈ ramaFila U L i, (x a z).im) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← Complex.im_sum,hm i hi,Complex.one_im,mul_zero]
  have he : (∑ a ∈ fibrasFila U L, (u a).im * (x a z).im) = 0 := by
    simp only [ramaFila,sum_filter,mul_sum,mul_ite,mul_zero] at h0
    rw [sum_comm] at h0
    refine Eq.trans (sum_congr rfl fun a ha => ?_) h0
    have hi : L.filter (fun i => i ∈ a) = a := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp ha).2 h)
    rw [← sum_filter,hi,← sum_mul,← Complex.im_sum]
  intro a ha
  apply Complex.conj_eq_iff_im.mpr
  have hp := (sum_eq_zero_iff_of_nonneg hn).mp he a ha
  rcases mul_eq_zero.mp hp with h|h
  · obtain ⟨c,_,hc⟩ := hw a
    rw [hcal a ha z,hc]
    change ((c:ℂ)*Complex.exp (u a)).im = 0
    simp [Complex.mul_im,Complex.exp_im,h]
  exact h

theorem viaReal (hw : PesosFila n s L B) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a : Finset ℕ) : ∃ c : ℝ, 0 ≤ c ∧ via n s L a t = c := by
  let y := if a ∈ atomos n L then masaPoisson n L a else 0
  let p := precioOrigen (ejesF n L) (ejesC n L) s a
  have hp : 0 ≤ p := by unfold p precioOrigen; split_ifs <;> positivity
  have hy : 0 ≤ y := by unfold y; split; exact hw.pos _ (by assumption); exact le_rfl
  refine ⟨(1-t)*p + t*y,add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hp)
    (mul_nonneg ht.1 hy),?_⟩
  by_cases h : a ∈ atomos n L <;> simp [via,ReinasCorrespondencia.recorrido,p,y,h,ejesF,ejesC]

theorem detReal {z : ℂ} (R C : Finset ℕ) (s : ℕ)
    (h : ∀ a ∈ fibrasFila U L, conj (x a z) = x a z) :
    conj (gramAxial U L R C s x z).det = (gramAxial U L R C s x z).det := by
  have he (i : ℕ) : conj (signo R C i) = signo R C i := by simp [signo,apply_ite conj]
  have hg (i k : L) : conj (gramAxial U L R C s x z i k) = gramAxial U L R C s x z i k := by
    simp only [gramAxial,ReinasDoble.Equilibrio.entrada,map_add,map_sum,map_div₀,map_mul,map_ofNat,map_natCast,he]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    split <;> simp [h a (mem_filter.mp ha).1]
  simp only [Matrix.det_apply',map_sum,map_mul,map_intCast,map_prod,hg]

def Listo (Y : DatosRama n s J p b B K r D L R C w) (A : ℝ) : Prop :=
  (∀ i, DifferentiableOn ℂ (Y.v i) (tubo r)) ∧
  (∀ a, DifferentiableOn ℂ (Y.x a) (tubo r)) ∧
  ∀ z ∈ tubo r, Margen (catalogo n D) L Y.x z ∧
    (∀ i, ‖Y.v i z‖ ≤ 1/8) ∧
    (gramAxial (catalogo n D) L R C s Y.x z).det ≠ 0 ∧
    filasC (gramAxial (catalogo n D) L R C s Y.x z)⁻¹ (2*(2*(2*A)))

theorem listos {Z : MotoresFila n s j J p b B K r L}
    (hZ : TieneTubo Z A) (hw : PesosFila n s L B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : 1 < s) (hu : 76800*(2*(2*A))^2*B ≤ s) :
    Listo Z.padre A ∧ ∀ d, ∀ hd : d ∈ opciones n L j, Listo (Z.hija d hd) A := by
  have ht : tubo r ⊆ entorno A := by
    rintro z ⟨u,h,hz⟩
    exact hZ.2.1 u h hz
  constructor
  · unfold Listo
    rw [Z.padreCero,hZ.1]
    refine ⟨fun i => differentiableOn_const _,?_,?_⟩
    · exact fun a z _ => (analiticoRecorrido (atomos n L) (ejesF n L) (ejesC n L) s (masaPoisson n L) a z).differentiableAt.differentiableWithinAt
    intro z hz
    obtain ⟨hd,hg⟩ := hZ.2.2.1 z (ht hz)
    exact ⟨(equilibrioPadre Z.padre.H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1 z,
      fun _ => by norm_num,hd,fun i => (hg i).trans (by linarith)⟩
  intro d hd
  obtain ⟨hv,hx,h⟩ := hZ.2.2.2 d hd
  refine ⟨fun i => (hv i).mono ht,fun a => (hx a).mono ht,?_⟩
  intro z hz
  obtain ⟨hm,hv',hg⟩ := h z (ht hz)
  have hh := (umbralHija hs hB (by linarith : 1 ≤ 2*(2*A)) hu).1
  exact ⟨hm,fun i => (hv' i).trans (by linarith only [hh]),hg⟩

def detRama (Y : DatosRama n s J p b B K r D L R C w) (z : ℂ) :=
  (soporteGram n (catalogo n D) L R C s Y.x z).det

structure LogRama (Y : DatosRama n s J p b B K r D L R C w) (c : ℂ → ℂ) : Prop where
  regular : DifferentiableOn ℂ c (tubo r)
  germen : c =ᶠ[𝓝 0] (fun z => -Complex.log (detRama Y z / 2) / 2)
  exp : ∀ z ∈ tubo r, Complex.exp (-2*c z) = detRama Y z / 2
  parteReal : ∀ z ∈ tubo r, (c z).re = -(Real.log ‖detRama Y z‖ - Real.log 2) / 2
  extremo : c 1 = (-(Real.log ‖detRama Y 1‖ - Real.log 2) / 2 : ℝ)

theorem fasePequena {Y : DatosRama n s J p b B K r D L R C w}
    (h : Listo Y A) {z : ℂ} (hz : z ∈ tubo r)
    (a : Finset ℕ) (ha : a ∈ fibrasFila (catalogo n D) L) :
    ‖∑ i ∈ a, Y.v i z‖ ≤ 1/2 := by
  have hh := cotaLee (v:=fun i => Y.v i z) (by norm_num : (0:ℝ) ≤ 1/8)
    (h.2.2 z hz).2.1 (tamanio (Subset.refl (catalogo n D)) (mem_filter.mp ha).1)
  exact hh.trans (by norm_num)

theorem logDeRama {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (h : Listo Y A) (hw : PesosFila n s₀ D B) : ∃ c, LogRama Y c := by
  let G := gramAxial (catalogo n D) L R C s Y.x
  let f := fun z => (G z).det / 2
  have hf : DifferentiableOn ℂ f (tubo r) :=
    (detHolomorfo (G:=G) (gramHolomorfa R C s fun a _ => h.2.1 a)).div_const _
  have hn (z) (hz : z ∈ tubo r) : f z ≠ 0 :=
    div_ne_zero (h.2.2 z hz).2.2.1 (by norm_num)
  have hd (z : ℂ) : detRama Y z = (G z).det := detSoporte n Y.H Y.x z
  have h0 : f 0 = 1 := by
    unfold f
    rw [← hd,detRama,soporteGram,fondoGram n Y.H (origenVivo Y.ho)]
    have hu := fondoTorresCompleto (soporte n L) (soporte n R) (soporte n C)
      (by exact_mod_cast Y.hs : (0:ℝ)<s) (restringe n Y.H.filas) (restringe n Y.H.cols)
      (separadas n Y.H.separa) (by rw [cardinal,Y.H.nr]) (by rw [cardinal,Y.H.nc])
    rw [hu.1,div_self (by norm_num)]
  obtain ⟨g,hg,he,hg₀,hg₁⟩ := logRadial Y.e.positiva hf hn h0
  have hi (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (t:ℂ) ∈ tubo r :=
    ⟨t,ht,Metric.mem_closedBall_self (mul_nonneg (by norm_num) Y.e.positiva.le)⟩
  have hreal : ∀ t ∈ Set.Icc (0:ℝ) 1, conj (f t) = f t := by
    intro t ht
    have h₁ := realPorMargen (h.2.2 t (hi t ht)).1 Y.hcal (viaReal hw ht)
      (fasePequena h (hi t ht))
    unfold f G
    rw [map_div₀,map_ofNat,detReal R C s h₁]
  have hlog (z) (hz : z ∈ tubo r) :
      Real.log ‖f z‖ = Real.log ‖detRama Y z‖ - Real.log 2 := by
    rw [hd]
    unfold f
    rw [norm_div,Complex.norm_ofNat,Real.log_div (norm_ne_zero_iff.mpr
      (show (G z).det ≠ 0 from (h.2.2 z hz).2.2.1)) (by norm_num)]
  refine ⟨fun z => -g z / 2,hg.neg.div_const _,?_,?_,?_,?_⟩
  · filter_upwards [hg₀] with z hz
    rw [hz,hd]
  · intro z hz
    rw [show -2 * (-g z / 2) = g z by ring,he z hz,hd]
  · intro z hz
    rw [← hlog z hz,← he z hz,Complex.norm_exp,Real.log_exp]
    simp [Complex.div_re]
  have h1 : (1:ℂ) ∈ tubo r := by simpa using hi 1 ⟨zero_le_one,le_rfl⟩
  rw [hg₁ hreal,← hlog 1 h1]
  push_cast
  ring

end
end ReinasFibras.Tubo
