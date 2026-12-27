import ReinasEtiquetas.Comun

/-! Realización angular de los campos de Wick en la máscara inicial y
en cada menor equilibrado. El tamaño vivo determina la dimensión del toro. -/
namespace ReinasCatalogo.Gauss
open MeasureTheory ReinasDoble.Borde ReinasFirmada.Fases
open ReinasFisica ReinasFisica.Coordenadas ReinasFisica.Newton ReinasFisica.Fisico
open ReinasExtraccion ReinasNexos.Escala
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

local instance periodo : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {s : ℕ} {M : Fin s → Fin s → ℝ} {T U : Finset (Sit s)}
  {a b : Campo s} {u v : Fin s → ℝ} {C σ ζ c δ : ℝ}

/-- Primera componente de Comun.Germen, independiente de la truncación. -/
def Realiza (M : Fin s → Fin s → ℝ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_h : IsProbabilityMeasure μ),
    Nonempty (Campos M μ)

theorem campos (hf : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1) :
    Realiza M :=
  ⟨Toro s, inferInstance, volume, probabilidad s, ReinasFirmada.Fases.campos hf hc⟩

theorem inicial (he : Equilibrio T C σ M u v) : Realiza M :=
  campos he.2.1 he.2.2.1

/-- El mismo par de campos analíticos determina la matriz viva para
cualquier prescripción de ejes libres, incluso fuera del soporte de T. -/
theorem menor (h : Equilibrado M a b c δ) (hz : ζ ≤ c) (hu : ejesLibres U)
    (hc : (U.card:ℝ) < ζ*s) : Realiza (Vivos.matriz M a b hu) := by
  obtain ⟨hf, hg⟩ := h.balance U hu
    (hc.trans_le (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg s)))
  exact campos hf hg

/-- El radio se escoge antes del tamaño de la máscara. La construcción
de Newton produce una sola pareja de funciones para todos los menores. -/
theorem uniformes (hC : 1 ≤ C) (hs : σ < 1) :
    ∃ c δ, Radios C (1-σ) c δ ∧
    ∀ (s : ℕ) (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ),
      Equilibrio T C σ M u v →
      Realiza M ∧ ∃ a b : Campo s, Equilibrado M a b c δ ∧
        ∀ U : Finset (Sit s), ∀ hu : ejesLibres U, (U.card:ℝ) < c*s →
          Realiza (Vivos.matriz M a b hu) := by
  obtain ⟨c,δ,hr⟩ := radios hC (sub_pos.mpr hs)
  refine ⟨c,δ,hr,?_⟩
  intro s T M u v he
  obtain ⟨a,b,h⟩ := construccion (deClase he hs) hr
  exact ⟨inicial he,a,b,h,fun _ hu hc => menor h le_rfl hu hc⟩

open ReinasEtiquetas ReinasEtiquetas.Integral ReinasInserta ReinasRetorno
open ReinasComponentes.Llegada (parcialesZ)

variable {B d : ℝ}

def Resto (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (ζ c δ b a R L A β : ℝ) : Prop :=
    ∀ u v : Campo s, Equilibrado M u v c δ →
      ∃ (S : E s → ℂ → ℂ) (W : E s → ℂ) (F : E s → Banda b a),
        Comun.Tabla s ⌊β*s⌋₊ b a c L A R S W F ∧
        DivisibleOrigen ⌊β*s⌋₊ (fun z => parcialesZ M z - S 0 z) ∧
        ∀ U ⊆ T, ∀ hu : ejesLibres U, (U.card:ℝ) < ζ*s →
          DivisibleOrigen ⌊β*s⌋₊ (fun z => parcialesZ (Vivos.matriz M u v hu) z - S (borra U) z)

/-- Quedan los datos analíticos de la tabla y el orden de coincidencia
en el origen, con un solo corte en la matriz inicial y en todos sus menores. -/
def Insumos (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (C σ ζ B d : ℝ) : Prop :=
  ∃ c δ L a b R A β : ℝ,
    Radios C (1-σ) c δ ∧ ζ ≤ c ∧ ζ ≤ 1/2 ∧ 2 ≤ c*d ∧ 4*δ ≤ B ∧ L+1 ≤ B ∧
    Enlace.Plan s (2*C) (1-(1-σ)/2) L a b R (Comun.techo L) β B d ∧
    Comun.Datos s ⌊β*s⌋₊ b a c L A R ∧
    Resto T M ζ c δ b a R L A β

theorem insumos (he : Equilibrio T C σ M u v) (h : Insumos T M C σ ζ B d) :
    Llegada.Insumos T M C σ ζ B d := by
  obtain ⟨c,δ,L,a,b,R,A,β,hr,hz,hz',hd,hδ,hL,hp,hD,hh⟩ := h
  refine ⟨c,δ,L,a,b,R,A,β,hr,hz,hz',hd,hδ,hL,hp,hD,?_⟩
  intro f g hfg
  obtain ⟨S,W,F,hS,h0,hU⟩ := hh f g hfg
  refine ⟨S,W,F,hS,⟨inicial he,h0⟩,?_⟩
  intro U hT hu hc
  exact ⟨menor hfg hz hu hc, hU U hT hu hc⟩

theorem equivalente (he : Equilibrio T C σ M u v) :
    Insumos T M C σ ζ B d ↔ Llegada.Insumos T M C σ ζ B d := by
  refine ⟨insumos he,?_⟩
  rintro ⟨c,δ,L,a,b,R,A,β,hr,hz,hz',hd,hδ,hL,hp,hD,hh⟩
  refine ⟨c,δ,L,a,b,R,A,β,hr,hz,hz',hd,hδ,hL,hp,hD,?_⟩
  intro f g hfg
  obtain ⟨S,W,F,hS,h0,hU⟩ := hh f g hfg
  exact ⟨S,W,F,hS,h0.2,fun U hT hu hc => (hU U hT hu hc).2⟩

theorem aplica (he : Equilibrio T C σ M u v) (hs : σ < 1)
    (h : Insumos T M C σ ζ B d) : Menores.HayCarta T M ζ B d :=
  Llegada.aplica he hs (insumos he h)

open Filter

/-- El radio de Newton se puede reducir después de escoger el disco.
Así se conserva la solución equilibrada y se controla la fase gamma. -/
theorem reduce {γ t : ℝ} (hC : 1 ≤ C) (hg : 0 < γ) (hr : Radios C γ c δ)
    (ht : 0 < t) (htc : t ≤ c) : Radios C γ t δ := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hK : 0 ≤ 4 * ReinasNexos.Escala.coste C γ := by
    unfold ReinasNexos.Escala.coste
    positivity
  refine ⟨ht,htc.trans hr.c1,hr.d0,hr.d1,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right htc (by positivity : 0 ≤ C+1)) hK).trans hr.mueve
  · exact (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left htc (by positivity : 0 ≤ 8*C)) (24*δ))
      hK).trans hr.contrae

theorem seleccion (hC : 1 ≤ C) (hs : σ < 1) :
    ∃ b a R c δ : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧ a < R ∧ 1-b ≤ R-1 ∧
      R * (1-(1-σ)/2) < 1 ∧ Radios C (1-σ) c δ ∧ c ≤ 1/2 ∧ 4*c*a^2 ≤ b := by
  have hg := sub_pos.mpr hs
  obtain ⟨t,δ,hr⟩ := radios hC hg
  let x := min (1/4:ℝ) ((1-σ)/8)
  have hx : 0 < x := lt_min (by norm_num) (by positivity)
  have hx' : x ≤ 1/4 := min_le_left _ _
  have hx'' : x ≤ (1-σ)/8 := min_le_right _ _
  let c := min t (min (1/2) ((1-x)/(4*(1+x)^2)))
  have hb : 0 < 1-x := by linarith
  have ht := hr.c0
  have hc : 0 < c := lt_min ht (lt_min (by norm_num) (div_pos hb (by positivity)))
  refine ⟨1-x,1+x,1+2*x,c,δ,hb,by linarith,by linarith,by linarith,by linarith,?_,
    reduce hC hg hr hc (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  · nlinarith only [hx'', hg, mul_pos hx hg]
  · have h : c ≤ (1-x)/(4*(1+x)^2) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 4*(1+x)^2)).mp h]

theorem amplia {K ρ L a b R N β B' d' : ℝ}
    (h : Enlace.Plan s K ρ L a b R N β B d) (hB : 0 < B) (hd : 0 < d)
    (hB' : B ≤ B') (hd' : d ≤ d') :
    Enlace.Plan s K ρ L a b R N β B' d' := by
  refine ⟨h.izq,h.der,h.der',h.disco,h.gap,h.techo,h.fraccion,?_⟩
  intro k hk hk'
  refine (h.coste k hk hk').trans ?_
  exact mul_le_mul hB'
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg s) hd hd')))
    (Real.exp_pos _).le (hB.le.trans hB')

/-- Los precios B y d se aumentan para absorber las restricciones de los
campos de Newton sin cambiar el corte, la ventana ni el radio del disco. -/
theorem planComun {b a R : ℝ} (hb : 0 < b) (hib : b < 1) (ha : 1 < a) (hR : a < R)
    (hi : 1-b ≤ R-1) (hg : R * (1-(1-σ)/2) < 1) (hr : Radios C (1-σ) c δ)
    (hc : c ≤ 1/2) (hf : 4*c*a^2 ≤ b) (L A : ℝ) (hA : 1 ≤ A) :
    ∃ β B d : ℝ, 0 < β ∧ 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ) (ζ : ℝ), ζ ≤ c →
        Resto T M ζ c δ b a R L A β → Insumos T M C σ ζ B d := by
  obtain ⟨β,B,d,hβ,hB,hd,hplan⟩ :=
    Llegada.compatibles (2*C) (1-(1-σ)/2) L hb hib ha hc hf hR hi hg hA
  let B' := max B (max (4*δ) (L+1))
  let d' := max d (2/c)
  have hB' : B ≤ B' := le_max_left _ _
  have hd' : d ≤ d' := le_max_left _ _
  have hx : max (4*δ) (L+1) ≤ B' := le_max_right _ _
  have hy : 2 ≤ c*d' :=
    (div_le_iff₀' hr.c0).mp (le_max_right _ _)
  refine ⟨β,B',d',hβ,hB.trans_le hB',hd.trans_le hd',?_⟩
  filter_upwards [hplan] with s h
  intro T M ζ hz hresto
  exact ⟨c,δ,L,a,b,R,A,β,hr,hz,hz.trans hc,hy,(le_max_left _ _).trans hx,
    (le_max_right _ _).trans hx,amplia h.1 hB hd hB' hd',h.2,hresto⟩

/-- El disco, la ventana y la cota superior del radio sólo dependen de
la clase. Una vez fijados el radio reducido y los precios del resolvente,
el corte y los precios finales preceden al tamaño y a la máscara. -/
theorem prepara (hC : 1 ≤ C) (hs : σ < 1) :
    ∃ b a R c δ : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧ a < R ∧ 1-b ≤ R-1 ∧
      R * (1-(1-σ)/2) < 1 ∧ Radios C (1-σ) c δ ∧ c ≤ 1/2 ∧
    ∀ t : ℝ, 0 < t → t ≤ c → Radios C (1-σ) t δ ∧
    ∀ L C' : ℝ, 1 ≤ C' →
    ∃ β B d : ℝ, 0 < β ∧ 0 < B ∧ 0 < d ∧
      ∀ᶠ s : ℕ in atTop, ∀ (T : Finset (Sit s)) (M : Fin s → Fin s → ℝ)
        (u v : Fin s → ℝ) (ζ : ℝ), ζ ≤ t → Equilibrio T C σ M u v →
        Resto T M ζ t δ b a R L (24*C') β → Menores.HayCarta T M ζ B d := by
  obtain ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,hf⟩ := seleccion hC hs
  refine ⟨b,a,R,c,δ,hb,hib,ha,hR,hi,hg,hr,hc,?_⟩
  intro t ht htc
  have ht' := reduce hC (sub_pos.mpr hs) hr ht htc
  refine ⟨ht',?_⟩
  intro L C' hC'
  have hf' : 4*t*a^2 ≤ b := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htc (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg a)).trans hf
  obtain ⟨β,B,d,hβ,hB,hd,h⟩ :=
    planComun hb hib ha hR hi hg ht' (htc.trans hc) hf' L (24*C') (by linarith)
  refine ⟨β,B,d,hβ,hB,hd,?_⟩
  filter_upwards [h] with s hs'
  intro T M u v ζ hz he hresto
  exact aplica he hs (hs' T M ζ hz hresto)

end
end ReinasCatalogo.Gauss
