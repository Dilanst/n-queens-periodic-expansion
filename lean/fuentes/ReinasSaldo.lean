import ReinasSaldo.Signo
import ReinasSaldo.Torres
import ReinasSaldo.Rayo
import ReinasSaldo.Contactos
import ReinasSaldo.Base

namespace ReinasSaldo.Hoja
open ReinasContraccion
open ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}


open ReinasEmpareja.Local (Sitio Cotas)

def Positivas (C σ ζ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    ∃ q : Finset (Fin (n-t)) → ℝ,
    |q ∅| ≤ pesoOrden n J lam ∧
    V = c + Filas.cuenta q univ ∧ ρ^2 ≤ 4/3 ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*Signo.cupo q ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y : Finset (Fin (n-t)), Y.Nonempty → (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + Filas.cuenta q Y ∧
      Ramas a d n J p U w T L Y.card)

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∀ t W : ℝ, 0 < t → 0 < W → ∃ ζ α₀ : ℝ,
    0 < ζ ∧ ζ ≤ t ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ C ≤ a.C ∧ σ ≤ a.ρ ∧ W+2 ≤ a.W ∧ a.c ≤ b ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Positivas C σ ζ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)


theorem transferencia (h : Pendiente) : ReinasFisica.Hoja.B6 := by
  intro C σ K B hC hσ _ hB
  obtain ⟨t,B₁,d₁,ht,hB₁,hd₁,hf⟩ := Junta.gamma hC hσ
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hf
  obtain ⟨L,hL,hL₁,hr₁,hL₄,hr₄⟩ : ∃ L : ℝ, B ≤ L ∧ d₁ ≤ L ∧ ReinasTerna.Borrado.radio d₁ ≤ L ∧
      4 ≤ L ∧ ReinasTerna.Borrado.radio 4 ≤ L :=
    ⟨B + d₁ + |ReinasTerna.Borrado.radio d₁| + 4 + |ReinasTerna.Borrado.radio 4|, by
      have hD := abs_nonneg (ReinasTerna.Borrado.radio d₁)
      have hQ := abs_nonneg (ReinasTerna.Borrado.radio 4)
      have hu := le_abs_self (ReinasTerna.Borrado.radio d₁)
      have hv := le_abs_self (ReinasTerna.Borrado.radio 4)
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hB,hd₁,hD,hQ,hu,hv]⟩
  have hpos := hB.trans_le hL
  obtain ⟨ζ,u,hζ,hζ',hu,ha⟩ := h C σ hC hσ _ B₁ (lt_min ht (by positivity : 0 < 1/(2*L))) hB₁
  have hz₁ : 2*L*ζ ≤ 1 := (le_div_iff₀' (by positivity : 0 < 2*L)).mp
    (hζ'.trans (min_le_right _ _))
  refine ⟨L,ζ,B₁,d₁,u,hL,hζ,hB₁.le,hd₁,hL₁,hr₁,hL₄,hr₄,hz₁,hu,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hla,hη,hη',hR,hR',hi⟩ := ha α hα hα' b hb hb'
  refine ⟨p,lam,η,R,hla,hη,hη',hR,hR',?_⟩
  intro J hJ
  obtain ⟨r,hr,hj⟩ := hi J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hcut
  obtain ⟨m₀,hm⟩ := hj ρ hρ hρ' hcut
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨a,d,hc,hd,hCa,hσa,hW,hb₀,hn⟩ := hm m hm'
  refine ⟨a,d,hc,hd,?_⟩
  have htor := Torres.fisica a d C σ ζ B₁ d₁ hc hd hd₁ hW hCa hσa hσ
  filter_upwards [hn, (ReinasTransferencias.Llegada.tamano hb hb').eventually
    (eventually_ge_atTop s₀), htor] with n hn' hs hemt
  intro hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  obtain ⟨q,hq,hV,hρ₂,hcaja,hpe⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  have hp := (hs₀ _ hs _ _ _ _ ζ (hζ'.trans (min_le_left _ _)) he).1
  obtain ⟨ha,hf,hg⟩ := Signo.extendida q (Signo.uniforme q)
  refine ⟨hp,Signo.fase q, Signo.cupo q,?_,hρ₂,Signo.noNeg q,hcaja,ha,hf,hg,?_⟩
  · rw [Signo.uno]; exact hV
  intro Y hy
  rw [Signo.uno]
  rcases Y.eq_empty_or_nonempty with hY|hY
  · subst Y
    have ht : a.c * (n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) := by
      have hu : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
        (mul_le_of_le_one_left (by positivity) hb'.le)
      change a.c * (n:ℝ) ≤ ((n-(n-⌈b*(n:ℝ)⌉₊):ℕ):ℝ)
      rw [Nat.sub_sub_self hu]
      exact (mul_le_mul_of_nonneg_right hb₀ (Nat.cast_nonneg n)).trans (Nat.le_ceil _)
    simp only [Filas.cuenta,powerset_empty,sum_singleton,card_empty]
    exact hemt (Precios.original R' G) (q ∅) p J he (Nat.sub_le _ _) ht hp hq
  · exact hpe Y hY hy

end
end ReinasSaldo.Hoja


namespace ReinasSaldo.Fila
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 2500
variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- Las dos lecturas usan el mismo camino físico y el mismo radio. -/
theorem par (h : 2 ≤ ordenInsercion J n) :
    LocalU (motor Y) (fondoW (pares Y)) 1 0 :=
  (Libre.fisica Y).trans (Base.derivada Y h 2).symm

theorem division {F G : ℂ → ℂ} (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0)
    (hf0 : F 0 = 1) (hg0 : G 0 = 0) :
    jet (fun z => G z / F z) 2 = jet G 2 - jet G 1 * jet F 1 := by
  let V := fun z => G z / F z
  have hn : F 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  have hv : AnalyticAt ℂ V 0 := hg.fun_div hf hn
  have he : G =ᶠ[𝓝 0] fun z => V z * F z := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with z hz
    exact (div_mul_cancel₀ _ hz).symm
  have h0 : jet V 0 = 0 := by rw [jetCero]; simp [V,hg0]
  have h1 : jet G 1 = jet V 1 := by
    rw [jetCongr he,jetProducto hv hf]
    norm_num [sum_range_succ,h0,show jet F 0 = 1 from hf0]
  change jet V 2 = _
  rw [h1,jetCongr he,jetProducto hv hf]
  norm_num [sum_range_succ,h0,show jet F 0 = 1 from hf0]

theorem inicio (U : Atomos) (I : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) :
    Libre.numerador U I x 0 = 0 := by
  unfold Libre.numerador
  apply sum_eq_zero
  intro T _
  rcases T.eq_empty_or_nonempty with ht|ht
  · simp [ht,Libre.ocupadas]
  obtain ⟨i,hi⟩ := ht
  have hz : ReinasExtraccion.cambio x T 0 = 0 := by
    unfold ReinasExtraccion.cambio
    exact prod_eq_zero hi (sub_self _)
  rw [hz,zero_mul]

/-- Primera identidad aún por cotejar con el catálogo, sin división de series. -/
theorem triple :
    LocalU (motor Y) (fondoW (pares Y)) 2 0 ↔
    let G := Libre.numerador (catalogo n D) L (viva L Y.x)
    let F := Libre.particion (catalogo n D) L (viva L Y.x)
    ((2*r:ℝ):ℂ)^3 * (jet G 2 - jet G 1 * jet F 1) =
      3 * lee (serieU (motor Y) 3) 3 0 := by
  obtain ⟨hf,hg⟩ := Libre.analiticas (caminoDeRama Y)
  have h := division hf hg (Libre.inicial Y.H (caminoDeRama Y)) (inicio _ _ _)
  change jet (Libre.razon (catalogo n D) L (viva L Y.x)) 2 = _ at h
  rw [Libre.equivalencia]
  simp only [h,show (2:ℕ)+1 = 3 from rfl,
    show ((2:ℕ):ℂ)+1 = 3 by norm_num]

/-- El vecindario de una etiqueta debe incluir el contacto consigo misma. -/
theorem respuesta (a : Finset ℕ) (ha : a ∈ fibrasFila (catalogo n D) L) :
    let U := catalogo n D
    let u := dx (viva L Y.x) 0
    (∑ e ∈ fibrasFila U L, (((a ∩ e).card - 1:ℕ):ℂ) * u e) =
      -(∑ e ∈ vetos U L {a}, u e) := by
  have h := Libre.exceso (u := dx (viva L Y.x) 0) Y.H
    (ReinasFibras.Insercion.uno Y.H ha)
    (fun e he => noVacioCatalogo n D e (mem_filter.mp he).1)
    (fun _ hi => Margenes.derivada Y hi)
  simpa [Libre.ocupadas] using h.symm

/-- Identidad de contracción para las dos sumas, antes de comparar
el resultado con los coeficientes del motor. -/
theorem triangulo {ι : Type} [DecidableEq ι] (X : Finset ι) (V : ι → Finset ι)
    (u v S : ι → ℂ) (h : ∀ i ∈ X, S i = -(∑ j ∈ V i, u j)) :
    (∑ i ∈ X, (3*v i*S i + u i/2 * (∑ j ∈ V i, u j * ∑ k ∈ V i \ V j, u k) -
      u i*S i*(∑ j ∈ V i, u j))) =
    ∑ i ∈ X, (3*v i*S i + (3/2)*u i*S i^2 -
      u i/2 * ∑ j ∈ V i, u j * ∑ k ∈ V i ∩ V j, u k) := by
  refine sum_congr rfl fun i hi => ?_
  have parte (j : ι) :
      (∑ k ∈ V i \ V j, u k) = (∑ k ∈ V i, u k) - ∑ k ∈ V i ∩ V j, u k := by
    have he : V i \ V j = V i \ (V i ∩ V j) := by
      ext k
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [he,sum_sdiff_eq_sub inter_subset_left]
  have sep : (∑ j ∈ V i, u j * ∑ k ∈ V i \ V j, u k) =
      (∑ j ∈ V i, u j) * (∑ k ∈ V i, u k) -
        ∑ j ∈ V i, u j * ∑ k ∈ V i ∩ V j, u k := by
    simp_rw [parte,mul_sub]
    rw [sum_sub_distrib,← sum_mul]
  rw [sep,h i hi]
  ring

def queda :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → (a ≠ 1 ∨ g ≠ 0) → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)

theorem rama : ReinasContraccion.Fila.queda Y ↔ queda Y := by
  dsimp only [ReinasContraccion.Fila.queda,queda]
  constructor
  · rintro ⟨hu,hp,hv⟩
    exact ⟨fun a ha g hg hne hpos _ => hu a ha g hg hne hpos,hp,hv⟩
  · rintro ⟨hu,hp,hv⟩
    refine ⟨?_,hp,hv⟩
    intro a ha g hg hne hpos
    by_cases h : a ≠ 1 ∨ g ≠ 0
    · exact hu a ha g hg hne hpos h
    push_neg at h
    obtain ⟨rfl,rfl⟩ := h
    exact par Y ha

def Resto : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      queda Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, queda (Z.hija d hd)

theorem transferencia : ReinasFisica.Cierre.B5 ↔ Resto := by
  rw [ReinasContraccion.Fila.transferencia]
  simp only [ReinasContraccion.Fila.Resto,Resto,rama]

end
end ReinasSaldo.Fila

namespace ReinasSaldo
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas

theorem tasas (h5 : Fila.Resto) (ha : ReinasSaldo.Hoja.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (Fila.transferencia.mpr h5) (ReinasSaldo.Hoja.transferencia ha)

theorem objetivo (h5 : Fila.Resto) (ha : ReinasSaldo.Hoja.Pendiente) :
    ObjetivoFinal ↔ ReinasFibras.Cierre.Interior :=
  ReinasFisica.Cierre.objetivo (Fila.transferencia.mpr h5) (ReinasSaldo.Hoja.transferencia ha)

end ReinasSaldo

