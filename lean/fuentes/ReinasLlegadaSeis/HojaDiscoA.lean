import ReinasLlegadaSeis.MasasComunes
import ReinasLlegadaSeis.escala

/-!
# L4, primera parte: ajustes del motor, holomorfía de los lazos y umbral del orden

* `hdAjustesGram`, `hdAjustesRama`: los sitios, el campo d = I − W⁻¹ + Π y −½ log(det W/2) de cualquier
  `DatosRama` ajustan las etiquetas y los ciclos de su motor (`ReinasRamas.Balance.motor`).
* `hdLazosRegulares`: los lazos son holomorfos en todo conjunto donde lo sean sitios y campo.
* `hdUmbral`: ordenInsercion J n ≤ ordenInsercion (J+1) s ≤ s si s ≥ c n y n es grande.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasRefina (DatosRama)
open ReinasCoste (Fam Tablero Diagrama Puerto sumasFinitas)
open ReinasFibras.Tubo (sitios aristas detRama)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

/-- Las tres comparaciones locales de `ReinasDiscos.campoDesdeGram`, sin sumar todavía los diagramas. -/
theorem hdAjustesGram {s : ℕ} {K r : ℝ} {ι κ : Type} {S R₀ C₀ : Finset Linea} {R B : ℝ}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) = T.s)
    (hc₀ : (C₀.card:ℝ) = T.s) (hR : R₀ ⊆ S) (hC : C₀ ⊆ S)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (v : ι → Linea → ℂ) (m : ι → ℂ → ℂ)
    (hv : ∀ a ∈ I, ∑ k : S, signoEjes S R₀ C₀ k * v a k = 0)
    (hmar : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S, ∑ a ∈ I, v a i * m a z * v a i = 1)
    (hbase : gramCorregida S R₀ C₀ T.s I v m 0 = matrizBase S R₀ C₀ T.s)
    (h : Incidencias S I (columnasGram v m) R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N : ℕ) :
    let M := desdeCampos T he hs hn hl hk ha hr₀.le hc₀.le hr hp hh hb hu hk'
      I (columnasGram v m) h O X hd hx N
    let W := gramCorregida S R₀ C₀ T.s I v m
    (∀ F i j, Ajuste r N (fun z => ∑ a ∈ O, (X F i j a z - X F i j a 0)) (sitioZ M.etiquetas F i j)) ∧
    (∀ i j, Ajuste r N (fun z => extiendeCero S (1 - (W z)⁻¹ + proyeccion S R₀ C₀ T.s) i j)
      (campoZ M.etiquetas i j)) ∧
    AlRadio r N (fun z => -Complex.log ((W z).det / 2) / 2) (olvidaG M.ciclos) := by
  intro M W
  let Y := columnasGram v m
  let H : AristasZ := fun i j z => ∑ a ∈ I, (Y i j a z - Y i j a 0)
  let β := tramosTorres R₀ C₀ T.s
  let δ : GradosH (hPaq (2*r) N I Y) := fun _ _ q => q.1
  have h₀ (i j : Linea) : H i j 0 = 0 := by simp [H]
  have hH (i j : Linea) : DifferentiableOn ℂ (H i j) (Metric.closedBall 0 R) :=
    DifferentiableOn.sum (A:=fun a z => Y i j a z - Y i j a 0)
      fun a ha => (h.regular i j a ha).sub (differentiableOn_const _)
  have ha' (i j : Linea) : Ajuste r N (H i j) (fun z => valorH δ z i j) :=
    ajusteJets (F:=Y i j) (I:=I) (fun a ha =>
      (h.regular i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  have hβ : FondoDos β := torresDos (zero_lt_one.trans_le hs) ha hr₀.le hc₀.le
  have hlim := circulosComunes S (eTorres R₀ C₀ T.s) hr hβ hH h₀
  have hmask := mascaraPorIncidencias (zero_lt_one.trans_le hs) hR hC ha hr₀ hc₀
    hr hH h₀ I (fun a i => v a i) (fun a z => m a z - m a 0)
    (variacionGram S I v m hmar) hv
  have hW : ∀ᶠ z in 𝓝 (0:ℂ), W z = matrizBase S R₀ C₀ T.s + deltaM S H z :=
    trasladaGram S R₀ C₀ T.s I v m hmar hbase
  refine ⟨?_,?_,?_⟩
  · intro F i j
    exact ajusteJets (F:=X F i j) (I:=O) (fun a ha =>
      (hd F i j a ha).analyticAt (Metric.closedBall_mem_nhds _ hr))
  · intro i j
    have ht := limiteAristaZ S β δ ha' (eTorres R₀ C₀ T.s) i j (hlim.1 i j)
    refine ⟨ht.1,conservaRadio ht.2 ?_⟩
    filter_upwards [hmask,hW] with z h₁ h₂
    rw [h₂]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [extiendeCero,dif_pos hi,dif_pos hj]
        exact congrArg (fun A : Matrix S S ℂ => A ⟨i,hi⟩ ⟨j,hj⟩) h₁.2.1
      · rw [extiendeCero,dif_pos hi,dif_neg hj]
        exact fueraDeLineas hR hC T.s H z i j (Or.inr hj)
    · rw [extiendeCero,dif_neg hi]
      exact fueraDeLineas hR hC T.s H z i j (Or.inl hi)
  · refine conservaRadio (limiteCiclosZ S β δ ha' hlim.2) ?_
    filter_upwards [hmask,hW] with z h₁ h₂
    rw [h₂]
    exact h₁.2.2

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}

/-- Ajustes de cualquier rama con su propio motor. -/
theorem hdAjustesRama (Y : DatosRama n s J p b B K r D L R C w) :
    (∀ F i j, Ajuste r (ordenInsercion J n) (sitios Y F i j)
      (sitioZ (ReinasRamas.Balance.motor Y).etiquetas F i j)) ∧
    (∀ i j, Ajuste r (ordenInsercion J n) (aristas Y i j)
      (campoZ (ReinasRamas.Balance.motor Y).etiquetas i j)) ∧
    AlRadio r (ordenInsercion J n) (fun z => -Complex.log (detRama Y z / 2) / 2)
      (olvidaG (ReinasRamas.Balance.motor Y).ciclos) := by
  have ht₀ : 1 ≤ (tablero n s L).s := by
    change 1 ≤ (s:ℝ); exact_mod_cast (show 1 ≤ s from Y.hs)
  have ha : ((soporte n R).card:ℝ) = (tablero n s L).s := by
    change ((soporte n R).card:ℝ) = s; rw [cardinal,Y.H.nr]
  have he : ((soporte n C).card:ℝ) = (tablero n s L).s := by
    change ((soporte n C).card:ℝ) = s; rw [cardinal,Y.H.nc]
  have hm' : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : soporte n L,
      ∑ u ∈ fibrasFila (catalogo n D) L, columna n u i * viva L Y.x u z * columna n u i = 1 :=
    Y.hm.mono fun _ hz => margenColumnas n (margenVivo hz)
  exact hdAjustesGram (tablero n s L) (s:=s) rfl ht₀ Y.hn (pocasLineas n Y.ht) Y.hk
    (separadas n Y.H.separa) ha he (restringe n Y.H.filas) (restringe n Y.H.cols)
    Y.h.radio Y.e.positiva.le Y.e.radio
    (mul_nonneg (zero_le_one.trans Y.hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) Y.h.cota)) Y.e.baja Y.e.alta
    (fibrasFila (catalogo n D) L) (columna n) (viva L Y.x) (fun _ hu => sumaFirmada n Y.H hu) hm'
    (fondoGram n Y.H (origenVivo Y.ho))
    (incidencias Y.hs Y.hk Y.ht (Subset.refl _) (bordeVivo Y.h))
    (univ : Finset Unit) (sitio (n:=n) (catalogo n D) L (viva L Y.x)) (regularSitio (bordeVivo Y.h))
    (cotaSitio Y.hk (bordeVivo Y.h)) (ordenInsercion J n)

/-! ## Lazos holomorfos en un conjunto cualquiera -/

theorem hdConjuntoRegular {T : Tablero} {a : SitiosZ T} {d : AristasZ} {S : Set ℂ}
    (ha : ∀ F i j, DifferentiableOn ℂ (a F i j) S) (hd : ∀ i j, DifferentiableOn ℂ (d i j) S)
    (V : Finset Diagrama) : DifferentiableOn ℂ (conjuntoZ a d V) S := by
  have hp (G : Diagrama) (pos : Fin G.q → Fin T.n × Fin T.n) (lam : Fin G.m → ℤ) (mu : ℤ) (p : Puerto) :
      DifferentiableOn ℂ (parZ G pos lam mu d p) S := by
    unfold parZ
    cases G.tipo p <;> cases p.esNudo <;> cases (G.par p).esNudo <;>
      first | exact differentiableOn_const _ | exact hd _ _ | exact (hd _ _).const_mul _
  unfold conjuntoZ
  refine DifferentiableOn.sum fun G _ => ?_
  unfold contraccionZ
  refine DifferentiableOn.const_mul (DifferentiableOn.sum fun pos _ => DifferentiableOn.sum fun lam _ =>
    DifferentiableOn.sum fun mu _ => ?_) _
  unfold terminoZ
  refine DifferentiableOn.const_mul (DifferentiableOn.mul ?_ ?_) _
  · exact DifferentiableOn.finset_prod fun _ _ => ha _ _ _
  · exact DifferentiableOn.finset_prod fun _ _ => hp G pos lam mu _

theorem hdLazosRegulares {T : Tablero} {a : SitiosZ T} {d : AristasZ} {S : Set ℂ}
    (ha : ∀ F i j, DifferentiableOn ℂ (a F i j) S) (hd : ∀ i j, DifferentiableOn ℂ (d i j) S) (J : ℕ) :
    DifferentiableOn ℂ (lazosZ a d J) S := by
  have hc (l : List ℕ) : DifferentiableOn ℂ (cadenas (VZ a d) l) S := by
    induction l with
    | nil => exact differentiableOn_const _
    | cons j l ih =>
      have h : DifferentiableOn ℂ (VZ a d j) S := hdConjuntoRegular ha hd _
      exact h.mul ih
  have hL (L : List (List ℕ)) :
      DifferentiableOn ℂ (fun z => (L.map fun l => cadenas (VZ a d) l z).sum) S := by
    induction L with
    | nil => exact differentiableOn_const _
    | cons l L ih => exact (hc l).add ih
  unfold lazosZ campoOrden
  refine DifferentiableOn.sum fun j _ => ?_
  unfold filaCampo
  refine DifferentiableOn.add (hdConjuntoRegular ha hd _) (DifferentiableOn.sum fun p _ => ?_)
  exact (hL _).const_mul _

/-! ## Umbral del orden de inserción -/

theorem hdGrado {N N' J J' : ℕ} (h : N ≤ N') (h' : J ≤ J') :
    ReinasOperador.gradoAux N J ≤ ReinasOperador.gradoAux N' J' := by
  unfold ReinasOperador.gradoAux
  omega

theorem hdOrden {J J' s : ℕ} (h : J ≤ J') : ordenInsercion J s ≤ ordenInsercion J' s := by
  refine Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg s))
    (Real.log_nonneg one_le_two))
  have : (J:ℝ) ≤ J' := by exact_mod_cast h
  linarith

theorem hdUmbral {c : ℝ} (hc : 0 < c) (J : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, c*(n:ℝ) ≤ s →
    ordenInsercion J n ≤ ordenInsercion (J+1) s ∧ ordenInsercion (J+1) s ≤ s := by
  have h1 := umbralOrdenInsercion one_pos (le_refl 0) (J+1)
  obtain ⟨m,hm⟩ := eventually_atTop.mp h1
  have h2 := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((m:ℝ)/c)
  have h3 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (-((J:ℝ)+3)*Real.log c)
  filter_upwards [h2,h3,eventually_gt_atTop 0] with n hn hl hn0 s hs
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hs0 : (0:ℝ) < s := (mul_pos hc hn').trans_le hs
  constructor
  · refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two))
    have h4 : Real.log c + Real.log n ≤ Real.log s := by
      rw [← Real.log_mul hc.ne' hn'.ne']
      exact Real.log_le_log (mul_pos hc hn') hs
    simp only [Function.comp_apply] at hl
    push_cast
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ (J:ℝ)+3)
    linarith
  · have hms : m ≤ s := by
      have : (m:ℝ) ≤ s := ((div_le_iff₀ hc).mp hn).trans (by rw [mul_comm]; exact hs)
      exact_mod_cast this
    obtain ⟨_,h5,_⟩ := hm s hms s (by rw [one_mul])
    have h6 : (ordenInsercion (J+1) s:ℝ) ≤ s := by
      nlinarith [sq_nonneg ((ordenInsercion (J+1) s:ℝ)-1/2)]
    exact_mod_cast h6

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.hdAjustesRama
#print axioms ReinasLlegadaSeis.hdUmbral
