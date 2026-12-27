import ReinasDiscos.Cubico
import ReinasDiscos.Cociente
import ReinasDiscos.Conjunta
import ReinasDiscos.Fondo
import ReinasDiscos.Ciclos
import ReinasDiscos.WickDisco
import ReinasDiscos.Fibras
import ReinasDiscos.Local

namespace ReinasDiscos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {s a g N G j n : ℕ} {K : ℝ} {D : Diagrama} {T : Tablero} {X : Campos T}
open ReinasUnica.Bloques ReinasOperador
variable {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {J : ℕ} {r : ℝ}

/-- Se compara la suma firmada U+V por pares de filas y el grado uno
    de la marca por una fila. La primitiva en grado positivo no depende
    de la constante elegida para el vacío. -/
def LeePares (M : Motor s K) (b : Serie2) (a : ℕ) : Prop :=
  lee (serieU M (a+1+3*1)) (a+1) 1 + lee (serieV M (a+1+3*1)) (a+1) 1 =
    paresDivididos b (a+1) (a+1+1+3*1)

theorem criterioJunto (M : Motor s K) (b : Serie2) (a : ℕ) (h : fondoW b 0 0 = 1)
    (hv : LocalV M (fondoW b) (marcaWick b) (a+1) 1) :
    LocalU M (fondoW b) a 1 ↔ LeePares M b a := by
  have e := soloPares b a (a+1+1+3*1) h (by omega)
  unfold LocalV at hv
  rw [hv] at e
  have t : lee (aisladoU (fondoW b) (a+1+1+3*1)) a 1 =
      lee (aisladoU (fondoW b) (a+1+3*1)) a 1 :=
    filaInversa h _ (by omega)
  rw [t] at e
  have hn : (a:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  rw [LocalU,leeD,LeePares]
  constructor
  · intro u
    rw [u,← mul_add] at e
    exact mul_left_cancel₀ hn e
  · intro p
    rw [← p,mul_add] at e
    exact add_right_cancel e

theorem nombresBrutos (b : Serie2) :
    contraeNombres (transformada b) false = fondoW b ∧
    contraeNombres (transformada b) true = marcaWick b := by
  constructor
  · exact funext fun a => funext fun g => (sinNewton b a g).symm
  · exact funext fun a => funext fun g => (marcaNewton b a g).symm

/-- Contrato reducido. El vacío se pide en grado cero y desde dos.
    En uno se pide el inventario de pares en la suma y el de filas en la marca. -/
def PendienteFisico (M : Motor s K) (b : Serie2) (N G : ℕ) : Prop :=
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → LocalU M (fondoW b) a g) ∧
  (1 ≤ G → ∀ a < N, LeePares M b a) ∧
  (1 ≤ G → ∀ a ≤ N, lee (serieV M (a+3*1)) a 1 = blancoMarca (transformada b) a) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW b) (marcaWick b) a g)

theorem recorteExacto (M : Motor s K) (b : Serie2) (N G : ℕ) (h : fondoW b 0 0 = 1) :
    PruebaNombres M (transformada b) N G ↔ PendienteFisico M b N G := by
  have hd : transformada b 0 0 = 1 := by
    simpa [transformada,fondoW,brutoInicial] using h
  have hz : transformada b 0 1 = 0 := by simp [transformada]
  obtain ⟨hu,hv⟩ := nombresBrutos b
  have cm := criterioMarca M hd hz
  simp only [hu,hv] at cm
  rw [reduceCatalogo M hd hz, Pendientes,hu,hv,PendienteFisico]
  constructor
  · rintro ⟨u,v,t⟩
    exact ⟨fun a ha g hg _ => u a ha g hg,
      fun hg a ha => (criterioJunto M b a h ((cm _).mpr (v hg _ ha))).mp (u a ha 1 hg),v,t⟩
  · rintro ⟨u,w,v,t⟩
    refine ⟨?_,v,t⟩
    intro a ha g hg
    by_cases hg1 : g = 1
    · subst g
      exact (criterioJunto M b a h ((cm _).mpr (v hg _ ha))).mpr (w hg a ha)
    exact u a ha g hg hg1

theorem cotejoPares (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (N G : ℕ) :
    ReinasUnica.Canon.cotejo M U L R C x r N G ↔
    PendienteFisico M (bruta U L x (accion U x) (cuentaFila R) r) N G := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  rw [desdeNombres M H hx r,← momentosRepartidos H hp hx r]
  exact recorteExacto M _ _ _ ((sinCero H hp hx r 0).trans (brutoInicial 0))

theorem redPorPares {b ρ D : ℝ} {w : Finset ℕ → ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (M : Motor s K) {y : SitiosZ M.T} {d : AristasZ} {c : ℂ → ℂ}
    (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hd : Disco U L x s ρ D) (hc : 32*r*baseDisco ρ D ≤ 1)
    (h : PendienteFisico M (bruta U L x (accion U x) (cuentaFila R) r)
      (ordenInsercion J n) (gradoAux (ordenInsercion J n) J))
    (hy : ∀ F i j, Ajuste r (ordenInsercion J n) (y F i j) (sitioZ M.etiquetas F i j))
    (ha : ∀ i j, Ajuste r (ordenInsercion J n) (d i j) (campoZ M.etiquetas i j))
    (ht : AlRadio r (ordenInsercion J n) c (olvidaG M.ciclos)) :
    Realiza U L w (fun z => potencialZ s J (accion U x) c y d z - sumaCampo L v z)
      r b K J n :=
  realizaPotencial M hs hb hn H ho hv hcal hd hc
    ((cotejoPares M H hd.analitica r _ _).mpr h) hy ha ht

theorem inversaOrigen {Y : Serie2} (hy : Y 0 0 = 1) {l : ℕ} (hl : 0 < l) :
    lee (inversoFin Y l) 0 0 = 1 := by
  have h := invFinCerca hy l 0 0 hl 0 le_rfl
  simpa [leePor,estrella,leeDos,hy,leeUno] using h

theorem dosPruebas (M : Motor s K) (b : Serie2) (hy : fondoW b 0 0 = 1) :
    (LeePares M b 0 ↔ lee (serieU M 4) 1 1 + lee (serieV M 4) 1 1 = 0) ∧
    (LeePares M b 1 ↔ lee (serieU M 5) 2 1 + lee (serieV M 5) 2 1 = b 2 2) := by
  have t₀ : transformada b 0 2 = 0 := by simp [transformada]
  have t₁ : transformada b 1 2 = 0 := by
    simp [transformada, sum_range_succ, Nat.choose]
  have t₂ : transformada b 2 2 = b 2 2 := by
    simp [transformada, sum_range_succ, Nat.choose]
  constructor
  · change (_ = paresDivididos b 1 5) ↔ _
    simp [paresDivididos, sum_range_succ, t₀,t₁]
  · change (_ = paresDivididos b 2 6) ↔ _
    have hi := inversaOrigen hy (by decide : 0 < 6)
    simp [paresDivididos, sum_range_succ,t₀,t₁,t₂,hi]

theorem pruebaCubica (M : Motor s K) {E : Serie2} (he : E 0 0 = 1) (h : E 0 1 = 0)
    {R C : Finset ReinasExtraccion.Linea} {s₀ : ℝ} (hd : Disjoint R C) (hs : 0 < s₀)
    (hr : (R.card:ℝ) = s₀) (hc : (C.card:ℝ) = s₀) :
    LocalV M (contraeNombres E false) (contraeNombres E true) 0 1 ↔
      lee (serieV M 3) 0 1 = (masaCubica R C s₀ : ℂ) := by
  rw [sinSoporte M he h,masaCubicaExacta hd hs hr hc]
  norm_num

open ReinasCoste (Fam)
open Filter Topology
/-- Instancia del potencial en el disco a partir del Gram. El
    cotejo por soportes queda separado del cálculo de la inversa. -/
theorem redGram {s : ℕ} {K r : ℝ} {ι κ : Type} {S R₀ C₀ : Finset ReinasExtraccion.Linea} {R B : ℝ}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) = T.s)
    (hc₀ : (C₀.card:ℝ) = T.s) (hR : R₀ ⊆ S) (hC : C₀ ⊆ S)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (v : ι → ReinasExtraccion.Linea → ℂ) (m : ι → ℂ → ℂ)
    (hv : ∀ a ∈ I, ∑ k : S, signoEjes S R₀ C₀ k * v a k = 0)
    (hmar : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S, ∑ a ∈ I, v a i * m a z * v a i = 1)
    (hbase : gramCorregida S R₀ C₀ T.s I v m 0 = matrizBase S R₀ C₀ T.s)
    (h : Incidencias S I (columnasGram v m) R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    {b ρ D : ℝ} {w y : Finset ℕ → ℂ → ℂ} {v₀ : ℕ → ℂ → ℂ}
    {R₁ C₁ : Finset ℕ} (hs' : 0 < s) (hb' : b*(n:ℝ) ≤ (s:ℝ))
    (hn' : ordenInsercion J n ≤ s) (H : FondoAxial U L R₁ C₁ s)
    (ho : OrigenPlano U L R₁ C₁ s y)
    (hv' : ∀ i ∈ L, AnalyticAt ℂ (v₀ i) 0) (hcal : Calibre U L w y v₀)
    (hd' : Disco U L y s ρ D) (hc' : 32*r*baseDisco ρ D ≤ 1) :
    let N := ordenInsercion J n
    let M := desdeCampos T he hs hn hl hk ha hr₀.le hc₀.le hr hp hh hb hu hk'
      I (columnasGram v m) h O X hd hx N
    let x : SitiosZ M.T := fun F i j z => ∑ a ∈ O, (X F i j a z - X F i j a 0)
    let W := gramCorregida S R₀ C₀ T.s I v m
    let d : AristasZ := fun i j z => extiendeCero S (1 - (W z)⁻¹ + proyeccion S R₀ C₀ T.s) i j
    let c : ℂ → ℂ := fun z => -Complex.log ((W z).det / 2) / 2
    PendienteFisico M (bruta U L y (accion U y) (cuentaFila R₁) r) N (gradoAux N J) →
    Realiza U L w (fun z => potencialZ s J (accion U y) c x d z - sumaCampo L v₀ z) r b K J n := by
  intro N M x W d c hlc
  have hco : CampoConexo M (potencialZ s J (accion U y) c x d) (accion U y) r J N :=
    campoDesdeGram T he hs hn hl hk ha hr₀ hc₀ hR hC hr hp hh hb hu hk'
      I v m hv hmar hbase h O X hd hx N J (accion U y)
  refine realizaUnica M hs' hb' hn' H ho hv' hcal hd' hc'
    ((cotejoPares M H hd'.analitica r _ _).mpr hlc) ?_ ?_
  · simp only [sub_add_cancel,planoZ]
  · simpa only [sub_add_cancel] using hco

/-- El coeficiente local y las cuatro integrales emplean el MISMO
    testigo del perfil, sin igualar dos elecciones opacas. -/
def costeLocal := (limiteLocalC fisicoIntegradoC.choose).choose

def juntaReducida (a : ℝ) (n : ℕ) :=
  mallaFibras perfilIntegradoC nucleoIntegradoC.J n - (n:ℝ)*(localC perfilIntegradoC n + a)

theorem restoReducido (a : ℝ) :
    Tendsto (fun n => juntaPerfil (costeLocal+a) n - juntaReducida a n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(localC perfilIntegradoC n - costeLocal))
      atTop (𝓝 0) := (limiteLocalC fisicoIntegradoC.choose).choose_spec
  have u := (restoJuntaC (costeLocal+a)).add h
  rw [zero_add] at u
  apply u.congr'
  filter_upwards with n
  unfold juntaReducida juntaFibras
  ring

theorem reducidoIff (a b : ℝ) :
    Tendsto (juntaPerfil (costeLocal+a)) atTop (𝓝 b) ↔
      Tendsto (juntaReducida a) atTop (𝓝 b) := by
  constructor
  · intro h
    have u := h.sub (restoReducido a)
    rw [sub_zero] at u
    exact u.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have u := (restoReducido a).add h
    rw [zero_add] at u
    exact u.congr' (Eventually.of_forall (by intro n; ring))

theorem c2Reducido (he : ExteriorCampos) (hi : InteriorCampos)
    {a b : ℝ} (hm : Tendsto (juntaReducida a) atTop (𝓝 b)) :
    ReinasFila.Fisico.ObjetivoFinal :=
  c2PorLimiteConjunto he hi ((reducidoIff a b).mpr hm)

end
end ReinasDiscos
