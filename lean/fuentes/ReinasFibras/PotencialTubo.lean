import ReinasFibras.VariacionGram

/-! Potencial holomorfo de toda la fila. Una vez elegida la rama del
logaritmo sólo se precisa controlar la variación de los lazos finitos.
La comparación del extremo usa la fórmula real de determinante. -/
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

open ReinasFila.Fisico
open ReinasTrayecto hiding soporte accion
open ReinasComponentes ReinasUnica
open ReinasCoste (Fam Tablero Diagrama Puerto)
variable {B K b M : ℝ} {D : Finset ℕ} {t j p J : ℕ}
  {w : Finset ℕ → ℂ → ℂ} {c : ℂ → ℂ}

theorem holomorfoConjunto {T : Tablero} {a : SitiosZ T} {d : AristasZ}
    (ha : ∀ F i j, DifferentiableOn ℂ (a F i j) (tubo r))
    (hd : ∀ i j, DifferentiableOn ℂ (d i j) (tubo r)) (S : Finset Diagrama) :
    DifferentiableOn ℂ (conjuntoZ a d S) (tubo r) := by
  have hp (G : Diagrama) (pos : Fin G.q → Fin T.n × Fin T.n)
      (lam : Fin G.m → ℤ) (mu : ℤ) (p : Puerto) :
      DifferentiableOn ℂ (parZ G pos lam mu d p) (tubo r) := by
    unfold parZ
    cases G.tipo p <;> cases p.esNudo <;> cases (G.par p).esNudo <;>
      first | exact differentiableOn_const _ | exact hd _ _ | exact (hd _ _).const_mul _
  unfold conjuntoZ
  apply DifferentiableOn.sum
  intro G _
  unfold contraccionZ
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.sum
  intro pos _
  apply DifferentiableOn.sum
  intro lam _
  apply DifferentiableOn.sum
  intro mu _
  unfold terminoZ
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.mul
  · apply DifferentiableOn.finset_prod
    exact fun _ _ => ha _ _ _
  · apply DifferentiableOn.finset_prod
    exact fun _ _ => hp G pos lam mu _

theorem holomorfoLazos {T : Tablero} {a : SitiosZ T} {d : AristasZ}
    (ha : ∀ F i j, DifferentiableOn ℂ (a F i j) (tubo r))
    (hd : ∀ i j, DifferentiableOn ℂ (d i j) (tubo r)) (J : ℕ) :
    DifferentiableOn ℂ (lazosZ a d J) (tubo r) := by
  have hc (l : List ℕ) : DifferentiableOn ℂ (cadenas (VZ a d) l) (tubo r) := by
    induction l with
    | nil => exact differentiableOn_const _
    | cons j l ih =>
      have h : DifferentiableOn ℂ (VZ a d j) (tubo r) := holomorfoConjunto ha hd _
      exact h.mul ih
  have hL (L : List (List ℕ)) :
      DifferentiableOn ℂ (fun z => (L.map fun l => cadenas (VZ a d) l z).sum) (tubo r) := by
    induction L with
    | nil => exact differentiableOn_const _
    | cons l L ih => exact (hc l).add ih
  unfold lazosZ campoOrden
  apply DifferentiableOn.sum
  intro j _
  unfold filaCampo
  apply DifferentiableOn.add
  · exact holomorfoConjunto ha hd _
  apply DifferentiableOn.sum
  intro p _
  exact (hL _).const_mul _

variable {Y : DatosRama n s J p b B K r D L R C w}

def sitios (Y : DatosRama n s J p b B K r D L R C w) :
    SitiosZ (techoTablero (tablero n s L) K) :=
  let X := sitio (n:=n) (catalogo n D) L (viva L Y.x)
  fun F i j z => ∑ u : Unit, (X F i j u z - X F i j u 0)

def aristas (Y : DatosRama n s J p b B K r D L R C w) : AristasZ :=
  let W := soporteGram n (catalogo n D) L R C s Y.x
  fun i j z => extiendeCero (soporte n L)
    (1 - (W z)⁻¹ + proyeccion (soporte n L) (soporte n R) (soporte n C) s) i j

def lazos (Y : DatosRama n s J p b B K r D L R C w) (z : ℂ) :=
  lazosZ (sitios Y) (aristas Y) J z - lazosZ (sitios Y) (aristas Y) J 0

def potencial (Y : DatosRama n s J p b B K r D L R C w) (c : ℂ → ℂ) (z : ℂ) :=
  logPlano s + (localAccion Y z - localAccion Y 0) + (c z - c 0) + lazos Y z -
    ReinasCorrespondencia.sumaCampo L Y.v z

theorem vivaRegular (h : Listo Y A) (e : Finset ℕ) :
    DifferentiableOn ℂ (viva L Y.x e) (tubo r) := by
  unfold viva
  by_cases he : e ⊆ L
  · simp only [if_pos he]
    exact h.2.1 e
  · simp only [if_neg he]
    exact differentiableOn_const _

theorem sitiosRegulares (h : Listo Y A) (F : Finset Fam) (i j : Fin n) :
    DifferentiableOn ℂ (sitios Y F i j) (tubo r) := by
  unfold sitios
  apply DifferentiableOn.sum
  intro u _
  refine DifferentiableOn.sub ?_ (differentiableOn_const _)
  unfold sitio
  split
  · exact vivaRegular h _
  · exact differentiableOn_const _

theorem aristasRegulares (h : Listo Y A) (i j : Linea) :
    DifferentiableOn ℂ (aristas Y i j) (tubo r) := by
  let W := soporteGram n (catalogo n D) L R C s Y.x
  have hW (k l : soporte n L) : DifferentiableOn ℂ (fun z => W z k l) (tubo r) := by
    simp only [W,soporteGram,gramCorregida,Matrix.add_apply]
    refine DifferentiableOn.add ?_ (differentiableOn_const _)
    apply DifferentiableOn.sum
    intro e _
    exact ((vivaRegular h e).const_mul _).mul_const _
  have hn (z) (hz : z ∈ tubo r) : (W z).det ≠ 0 := by
    unfold W
    rw [detSoporte n Y.H]
    exact (h.2.2 z hz).2.2.1
  by_cases hi : i ∈ soporte n L
  · by_cases hj : j ∈ soporte n L
    · simp only [aristas,extiendeCero,dif_pos hi,dif_pos hj,Matrix.add_apply,Matrix.sub_apply]
      exact ((differentiableOn_const _).sub
        (inversaHolomorfa hW hn ⟨i,hi⟩ ⟨j,hj⟩)).add (differentiableOn_const _)
    · simp only [aristas,extiendeCero,dif_pos hi,dif_neg hj]
      exact differentiableOn_const _
  · simp only [aristas,extiendeCero,dif_neg hi]
    exact differentiableOn_const _

theorem potencialRegular (h : Listo Y A) (hc : LogRama Y c) :
    DifferentiableOn ℂ (potencial Y c) (tubo r) := by
  have ha : DifferentiableOn ℂ (localAccion Y) (tubo r) := by
    unfold localAccion ReinasCorrespondencia.accion
    exact DifferentiableOn.sum fun e _ => vivaRegular h e
  have hl : DifferentiableOn ℂ (lazos Y) (tubo r) :=
    (holomorfoLazos (a:=sitios Y) (sitiosRegulares h) (aristasRegulares h) J).sub
      (differentiableOn_const _)
  have hv : DifferentiableOn ℂ (ReinasCorrespondencia.sumaCampo L Y.v) (tubo r) :=
    DifferentiableOn.sum fun i _ => h.1 i
  exact ((((differentiableOn_const _).add (ha.sub (differentiableOn_const _))).add
    (hc.regular.sub (differentiableOn_const _))).add hl).sub hv

theorem ceroLog (hc : LogRama Y c) : c 0 = 0 := by
  have hu := fondoTorresCompleto (soporte n L) (soporte n R) (soporte n C)
    (by exact_mod_cast Y.hs : (0:ℝ)<s) (restringe n Y.H.filas) (restringe n Y.H.cols)
    (separadas n Y.H.separa) (by rw [cardinal,Y.H.nr]) (by rw [cardinal,Y.H.nc])
  have h : c 0 = -Complex.log (detRama Y 0 / 2) / 2 := hc.germen.self_of_nhds
  rw [h,detRama,soporteGram,fondoGram n Y.H (origenVivo Y.ho),hu.1,
    div_self (by norm_num),Complex.log_one,neg_zero,zero_div]

def punto (Y : DatosRama n s J p b B K r D L R C w) :=
  logPlano s + (localAccion Y 1 - localAccion Y 0) +
    ((-(Real.log ‖detRama Y 1‖ - Real.log 2) / 2 : ℝ) : ℂ) + lazos Y 1 -
      ReinasCorrespondencia.sumaCampo L Y.v 1

theorem extremo (hc : LogRama Y c) : potencial Y c 1 = punto Y := by
  rw [potencial,punto,hc.extremo,ceroLog hc,sub_zero]

theorem germenLocal (hc : LogRama Y c) :
    potencial Y c =ᶠ[𝓝 0] potencial Y (fun z => -Complex.log (detRama Y z / 2) / 2) := by
  filter_upwards [hc.germen] with z hz
  unfold potencial
  rw [hz,hc.germen.self_of_nhds]

set_option maxHeartbeats 300000 in
theorem positivaGermen (hc : LogRama Y c) (h : ∃ f, Positiva Y f) :
    Positiva Y (potencial Y c) :=
  ⟨h.choose_spec.1,germenLocal hc⟩

/-- La única variación de integrandos que queda es la de los lazos,
restando en cada rama los del origen. -/
def precio (A K B M : ℝ) := 1 + 2*((4+2*costeCalibre K A B)*5) + presupuesto A K B / 2 + M

theorem daPrecio {Z : MotoresFila n s j J p b B K r L}
    (hZ : TieneTubo Z A) (hw : PesosFila n s L B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : 1 < s) {d : Finset ℕ} {hd : d ∈ opciones n L j} {g : ℂ → ℂ}
    (h : Listo (Z.hija d hd) A) (hc : LogRama Z.padre c) (hg : LogRama (Z.hija d hd) g)
    {z : ℂ} (hz : z ∈ tubo r) (hdet : |(g z - c z).re| ≤ presupuesto A K B / 2)
    (hl : (lazos (Z.hija d hd) z - lazos Z.padre z).re ≤ M) :
    (potencial (Z.hija d hd) g z + ReinasCorrespondencia.sumaCampo (L \ d)
        (Z.hija d hd).v z - potencial Z.padre c z).re ≤ precio A K B M := by
  have h0 : (0:ℂ) ∈ tubo r := ⟨0,⟨le_rfl,zero_le_one⟩,by
    rw [Complex.ofReal_zero]
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Z.padre.e.positiva.le)⟩
  have h₁ := (Complex.re_le_norm _).trans (accionFila hZ hw hA hB h hz)
  have h₃ := Complex.abs_re_le_norm (localAccion (Z.hija d hd) 0 - localAccion Z.padre 0)
  have h₄ := (abs_le.mp (h₃.trans (accionFila hZ hw hA hB h h0))).1
  have h₅ := (abs_le.mp hdet).2
  have h₆ := planoBaja hs
  have hv : ReinasCorrespondencia.sumaCampo L Z.padre.v z = 0 := by
    simp [ReinasCorrespondencia.sumaCampo,Z.padreCero]
  unfold potencial precio
  rw [hv,ceroLog hc,ceroLog hg]
  simp only [Complex.add_re,Complex.sub_re,Complex.zero_re] at h₁ h₄ h₅ h₆ hl ⊢
  linarith only [h₁,h₄,h₅,h₆,hl]

def ensambla (n j : ℕ) (L : Finset ℕ) (f : ℂ → ℂ)
    (g : ∀ d, d ∈ opciones n L j → ℂ → ℂ) (P : Finset ℕ) : ℂ → ℂ :=
  if P = L then f else if h : L \ P ∈ opciones n L j then g (L \ P) h else fun _ => 0

theorem enHija {d : Finset ℕ} (hd : d ∈ opciones n L j) (f : ℂ → ℂ)
    (g : ∀ d, d ∈ opciones n L j → ℂ → ℂ) : ensambla n j L f g (L \ d) = g d hd := by
  have h : d ⊆ L := (mem_filter.mp (mem_filter.mp hd).1).2
  have hj : j ∈ d := (mem_filter.mp hd).2
  have hn : L \ d ≠ L := by
    intro he
    have hu : j ∈ L \ d := by rw [he]; exact h hj
    exact (mem_sdiff.mp hu).2 hj
  simp only [ensambla,if_neg hn,Finset.sdiff_sdiff_eq_self h,dif_pos hd]
  have hg (e) (he : e ∈ opciones n L j) (heq : e = d) : g e he = g d hd := by
    subst e
    rfl
  exact hg _ _ (Finset.sdiff_sdiff_eq_self h)

/-- La longitud del modo nulo se obtiene del fondo del motor, sin
otra hipótesis sobre la máscara. -/
theorem longitudFisica (H : FondoAxial U L (ejesF n L) (ejesC n L) s) :
    ∑ k, (polar n L k)^2 = 2*(s:ℝ) := by
  let f (i : ℕ) := ReinasDoble.Equilibrio.signo (ejesF n L) (ejesC n L) i
  have hs : ∑ i ∈ L, f i * f i = 2*(s:ℂ) := ReinasDoble.Equilibrio.longitud H
  rw [sumaL,← L.equivFin.symm.sum_comp (fun i : L => f i * f i)] at hs
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Complex.ofReal_pow,sq,← signoEnumerado]
  exact hs

/-- La fase de un peso no nulo, real después de calibrar, es cero en
la determinación pequeña de la suma de los campos. -/
theorem faseNula {u : ℂ} {a : ℝ} (ha : a ≠ 0) (hu : ‖u‖ ≤ 1/2)
    (h : conj ((a:ℂ)*Complex.exp u) = (a:ℂ)*Complex.exp u) : (u.re : ℂ) = u := by
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj] at h
  have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha) h
  have hi := abs_lt.mp ((Complex.abs_im_le_norm u).trans_lt
    (hu.trans_lt (by linarith only [Real.two_le_pi] : (1:ℝ)/2 < Real.pi)))
  have he' := congrArg Complex.log he
  rw [Complex.log_exp (x:=conj u) (by rw [Complex.conj_im]; linarith only [hi.2])
    (by rw [Complex.conj_im]; linarith only [hi.1]),Complex.log_exp hi.1 hi.2.le] at he'
  exact Complex.conj_eq_iff_re.mp he'

theorem identificaPoisson {a : Finset ℕ → ℂ → ℂ} {v : ℕ → ℝ}
    (hm : Margen U L a 1) (hs : atomos n L ⊆ fibrasFila U L)
    (hp : ∀ e ∈ atomos n L, a e 1 = (Real.exp (∑ i ∈ e, v i) : ℂ))
    (hz : ∀ e ∈ fibrasFila U L, e ∉ atomos n L → a e 1 = 0) :
    ∀ e ∈ atomos n L, a e 1 = (masaPoisson n L e : ℂ) := by
  let q := fun e : Finset ℕ => Real.exp (∑ i ∈ e, v i)
  have he (i) (hi : i ∈ L) : ∑ e ∈ atomos n L with i ∈ e, q e = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← hm i hi]
    refine Eq.trans (sum_congr rfl fun e h => (hp e (mem_filter.mp h).1).symm) ?_
    refine sum_subset (filter_subset_filter _ hs) ?_
    intro e h h'
    exact hz e (mem_filter.mp h).1 (fun h₁ => h' (mem_filter.mpr ⟨h₁,(mem_filter.mp h).2⟩))
  have hq : EsPunto n L 0 (q ∘ enumera (atomos n L)) := by
    refine ⟨fun _ => Real.exp_pos _,?_,fun _ _ => by simp,fun i => v (enumera L i),?_⟩
    · intro j _
      have hj := he _ (enum_mem L j)
      rw [← enum_filtro (atomos n L) (fun S => enumera L j ∈ S),sum_image (enum_iny _).injOn] at hj
      change (∑ k ∈ univ with j ∈ inc n L k, q (enumera (atomos n L) k)) = 1
      simpa only [reduce_mem] using hj
    intro k
    simp only [Function.comp_apply,q,mul_zero,zero_mul,sub_zero,one_pow,mul_one,ite_self,
      ReinasMascara.lectura]
    rw [← original n L k,sum_image (enum_iny L).injOn]
  have hq' := puntoUnico hq (puntoElegido ⟨_,hq⟩)
  intro e h
  rw [hp e h]
  obtain ⟨k,rfl⟩ := enum_ex h
  rw [masaPoisson,fp_pesoEnumera]
  exact congrArg Complex.ofReal (congrFun hq' k)

theorem extremoPesos {s₀ : ℕ} {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D) :
    ∀ a ∈ fibrasFila (catalogo n D) L, Y.x a 1 =
      if a ∈ atomos n L then (masaPoisson n L a : ℂ) else 0 := by
  have h1 : (1:ℂ) ∈ tubo r := ⟨1,⟨zero_le_one,le_rfl⟩,by
    rw [Complex.ofReal_one]
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Y.e.positiva.le)⟩
  have hm := (h.2.2 1 h1).1
  have ht : ∀ a, ∃ c : ℝ, 0 ≤ c ∧ via n s₀ D a 1 = c := by
    simpa only [Complex.ofReal_one] using viaReal hw (t:=1) ⟨zero_le_one,le_rfl⟩
  have hr := realPorMargen hm Y.hcal ht (fasePequena h h1)
  have hs : atomos n L ⊆ fibrasFila (catalogo n D) L := by
    intro a ha
    exact mem_filter.mpr ⟨mem_union_left _ (conservaSub hL ha),(memAtomo.mp ha).1⟩
  obtain ⟨u,hu⟩ := hw.dual
  let v := fun i => u i + (Y.v i 1).re
  have hp (a) (ha : a ∈ atomos n L) : Y.x a 1 = (Real.exp (∑ i ∈ a, v i) : ℂ) := by
    have hd := conservaSub hL ha
    have hy : Y.x a 1 = (masaPoisson n D a : ℂ)*Complex.exp (∑ i ∈ a, Y.v i 1) := by
      rw [Y.hcal a (hs ha) 1]
      simp [via,ReinasCorrespondencia.recorrido,hd]
    have hc := hr a (hs ha)
    rw [hy] at hc
    have hn : masaPoisson n D a ≠ 0 := by rw [hu a hd]; exact (Real.exp_pos _).ne'
    have hv := faseNula hn (fasePequena h h1 a (hs ha)) hc
    unfold v
    rw [hy,hu a hd,sum_add_distrib,Real.exp_add,Complex.ofReal_mul,← Complex.re_sum]
    congr 1
    rw [Complex.ofReal_exp,hv]
  have hz (a) (ha : a ∈ fibrasFila (catalogo n D) L) (hn : a ∉ atomos n L) :
      Y.x a 1 = 0 := by
    have hd : a ∉ atomos n D := fun ht' => hn (memAtomo.mpr
      ⟨(mem_filter.mp ha).2,(memAtomo.mp ht').2⟩)
    rw [Y.hcal a ha 1]
    simp [via,ReinasCorrespondencia.recorrido,hd]
  intro a ha
  by_cases h' : a ∈ atomos n L
  · rw [if_pos h',identificaPoisson hm hs hp hz a h']
  · rw [if_neg h',hz a ha h']

theorem extremoDet {s₀ : ℕ} {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) : detRama Y 1 = (detPoisson n L : ℂ) := by
  subst R
  subst C
  have he : (fisica n s L 1).submatrix L.equivFin.symm L.equivFin.symm =
      Complex.ofRealHom.mapMatrix (ReinasTasas.wPaso n L) :=
    Matrix.ext (extremoEnumerado (longitudFisica Y.H))
  have hs : atomos n L ⊆ fibrasFila (catalogo n D) L := by
    intro a ha
    exact mem_filter.mpr ⟨mem_union_left _ (conservaSub hL ha),(memAtomo.mp ha).1⟩
  have hg : gramAxial (catalogo n D) L (ejesF n L) (ejesC n L) s Y.x 1 = fisica n s L 1 := by
    apply Matrix.ext
    intro i k
    let I := (atomos n L).filter (fun a => i.val ∈ a)
    let f := fun a : Finset ℕ => if k.val ∈ a then (masaPoisson n L a : ℂ) else 0
    have hu (U : Atomos) (x : Finset ℕ → ℂ → ℂ) (ha : atomos n L ⊆ fibrasFila U L)
        (hx : ∀ a ∈ fibrasFila U L, x a 1 =
          if a ∈ atomos n L then (masaPoisson n L a : ℂ) else 0) :
        (∑ a ∈ ramaFila U L i, if k.val ∈ a then x a 1 else 0) = ∑ a ∈ I, f a := by
      symm
      refine Eq.trans (sum_congr rfl fun a ha' => ?_)
        (sum_subset (show I ⊆ ramaFila U L i from filter_subset_filter _ ha) ?_)
      · have hm := (mem_filter.mp ha').1
        unfold f
        rw [hx a (ha hm),if_pos hm]
      · intro a hh hn
        have hd : a ∉ atomos n L := fun hu' => hn (mem_filter.mpr ⟨hu',(mem_filter.mp hh).2⟩)
        simp only [hx a (mem_filter.mp hh).1,if_neg hd,ite_self]
    simp only [fisica,gramAxial,ReinasDoble.Equilibrio.entrada,
      hu _ _ hs (extremoPesos h hw hL),
      hu _ (via n s L) (soportePadre n L) (fun a _ => by simp [via,ReinasCorrespondencia.recorrido])]
  rw [detRama,detSoporte n Y.H,hg,← Matrix.det_submatrix_equiv_self L.equivFin.symm,he,
    ← RingHom.map_det]
  rfl

theorem extremoLog {s₀ : ℕ} {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) (hg : LogRama Y c) :
    c 1 = ((-Real.log (detPoisson n L / 2) / 2 : ℝ) : ℂ) := by
  have hd := extremoDet h hw hL hr hc
  have hn : detPoisson n L ≠ 0 := by
    intro h'
    have h1 : (1:ℂ) ∈ tubo r := ⟨1,⟨zero_le_one,le_rfl⟩,by
      rw [Complex.ofReal_one]
      exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Y.e.positiva.le)⟩
    have he := hg.exp 1 h1
    rw [hd,h',Complex.ofReal_zero,zero_div] at he
    exact Complex.exp_ne_zero _ he
  rw [hg.extremo,hd,Complex.norm_real,Real.norm_eq_abs,Real.log_abs,
    Real.log_div hn (by norm_num)]

open ReinasConjunto

structure Faltan (Z : MotoresFila n s j J p b B K r L) (t : ℕ) (M : ℝ) : Prop where
  padre : ∃ f, Positiva Z.padre f
  hijas : ∀ d, ∀ hd : d ∈ opciones n L j, ∃ f, Positiva (Z.hija d hd) f
  variacion : ∀ d, ∀ hd : d ∈ opciones n L j, ∀ z ∈ tubo r,
    (lazos (Z.hija d hd) z - lazos Z.padre z).re ≤ M
  inicio : punto Z.padre = (potencialMascara Λlazos J n L s : ℂ) + (promedioLog n L : ℂ)
  finales : ∀ d, ∀ hd : d ∈ opciones n L j, d ∈ atomos n L →
    punto (Z.hija d hd) = (potencialMascara Λlazos J n (L \ d) (n-(t+1)) : ℂ) +
      ((promedioLog n L - Real.log (masaPoisson n L d) : ℝ) : ℂ)

theorem catalogoPorLazos (hA : 2 ≤ A) (hB : 1 ≤ B) (hs : 1 < n-t)
    (hu : 76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ)) (hw : PesosFila n (n-t) L B)
    (h : ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A → Faltan Z t M) :
    CatalogoTubo n t J p j L b B K r A (precio A K B M) := by
  intro Z hZ
  have H := h Z hZ
  obtain ⟨hp,hd⟩ := listos hZ hw hA hB hs hu
  obtain ⟨c,hc,he⟩ := variacionDet hZ hw hA hB hs hu
  choose g hg hv using he
  let f := potencial Z.padre c
  let u := fun d (hd' : d ∈ opciones n L j) => potencial (Z.hija d hd') (g d hd')
  let F := ensambla n j L f u
  have h₀ : F L = potencial Z.padre c := if_pos rfl
  have h₁ (d) (hd' : d ∈ opciones n L j) : F (L \ d) = potencial (Z.hija d hd') (g d hd') :=
    enHija hd' f u
  refine ⟨F,?_,?_,?_,?_⟩
  · rw [h₀]
    exact positivaGermen hc H.padre
  · intro d hd'
    rw [h₁ d hd']
    exact positivaGermen (hg d hd') (H.hijas d hd')
  · intro t' ht'
    have hs' : Metric.closedBall (t':ℂ) (4*r) ⊆ tubo r := fun _ hz => ⟨t',ht',hz⟩
    constructor
    · rw [h₀]
      exact (potencialRegular hp hc).mono hs'
    intro d hd'
    have hsum : DifferentiableOn ℂ
        (ReinasCorrespondencia.sumaCampo (L \ d) (Z.hija d hd').v) (tubo r) :=
      DifferentiableOn.sum fun i _ => (hd d hd').1 i
    constructor
    · rw [h₁ d hd']
      exact ((potencialRegular (hd d hd') (hg d hd')).add hsum).mono hs'
    intro z hz
    rw [h₀,h₁ d hd']
    exact daPrecio hZ hw hA hB hs (hd d hd') hc (hg d hd') (hs' hz)
      (hv d hd' z (hs' hz)) (H.variacion d hd' z (hs' hz))
  · constructor
    · rw [h₀,extremo hc,H.inicio]
    intro d hd' ha
    rw [h₁ d hd',extremo (hg d hd'),H.finales d hd' ha]

end
end ReinasFibras.Tubo
