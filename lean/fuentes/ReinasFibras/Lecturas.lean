import ReinasFibras.Fuentes
namespace ReinasFibras.Insercion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 1800

variable {s : ℕ} {U Y : Atomos} {L R C e : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {z : ℂ} {u : Finset ℕ → ℂ}


open ReinasMarca ReinasDiscos ReinasMetas.Puertos ReinasUnica.Bloques ReinasOperador

variable {K : ℝ} {P : ℂ → ℂ} {b : Serie2}

theorem inversoEnOrigen (h : fondoW b 0 0 = 1) {l : ℕ} (hl : 1 ≤ l) :
    lee (inversoFin (fondoW b) l) 0 0 = 1 := by
  have t := invEstable (N:=1) (G:=0) h (l:=l) (by omega) 0 (by omega) 0 le_rfl
  rw [t]
  change lee (inversoFin (fondoW b) 1) 0 0 = 1
  simp [inversoFin,leeUno]

theorem parUno (b : Serie2) (l : ℕ) : paresDivididos b 1 l = 0 := by
  simp [paresDivididos,transformada,sum_range_succ,Nat.choose]

theorem parDos (h : fondoW b 0 0 = 1) {l : ℕ} (hl : 1 ≤ l) :
    paresDivididos b 2 l = b 2 2 := by
  have hi := inversoEnOrigen h hl
  norm_num [paresDivididos,transformada,sum_range_succ,Nat.choose,hi]

theorem marcaPrimera (h1 : ∀ i, b 1 i = 0) :
    blancoMarca (transformada b) 1 = 0 := by
  simp [blancoMarca,filasConexas,transformada,sum_range_succ,Nat.choose,h1]

theorem marcaSegunda (h : fondoW b 0 0 = 1) (h1 : ∀ i, b 1 i = 0) :
    blancoMarca (transformada b) 2 = -(b 2 1 / 2 + b 2 2) := by
  unfold blancoMarca filasConexas
  rw [(nombresBrutos b).1]
  have he := inversoEnOrigen h (l:=6) (by decide)
  norm_num [transformada,sum_range_succ,Nat.choose,h1,he]
  ring

theorem equivalencia (M : Motor s K) (N G : ℕ) (h : fondoW b 0 0 = 1) :
    PruebaLocal M b N G ↔ PendienteFisico M b N G :=
  recorteExacto M b N G h

theorem viaComun (M : Motor s K) (N G : ℕ) (h : fondoW b 0 0 = 1)
    (hv : lee (serieV M 3) 0 1 = 3/8) :
    PruebaLocal M b N G ↔ PendientePositivo M b N G :=
  (equivalencia M N G h).trans (recortaMarca M b N G hv)

theorem arranque (H : FondoAxial U L R C s) (W : Camino U L R x P) (r : ℝ) :
    fondoW (bruta U L x P (cuentaFila R) r) 0 0 = 1 := by
  have h := leeBruta W r 0 0
  have v : masa U L R x P (indicador 0) 0 = 1 := by
    rw [masa,sum_eq_single_of_mem ∅ (vacia H)]
    · simp [cuentaFila,indicador,ReinasExtraccion.pieza,cambio]
    · intro Y _ hY
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hY
      have hz : cambio x Y 0 = 0 := prod_eq_zero ha (sub_self _)
      rw [ReinasExtraccion.pieza,hz,zero_mul,mul_zero]
  simp only [fondoW,brutoInicial,one_mul,Nat.zero_add,sum_range_one,h,jetCero,v,pow_zero,one_smul]

theorem unaInsercion (M : Motor s K) (h1 : ∀ i, b 1 i = 0) (g : ℕ) :
    LocalU M (fondoW b) 0 g ↔ lee (serieU M (1+3*g)) 1 g = 0 := by
  simp [LocalU,aisladoU,leePor,estrella,leeD,leeDos,fondoW,h1,eq_comm]

theorem primeraLectura (M : Motor s K) (h1 : ∀ i, b 1 i = 0) :
    (LeePares M b 0 ∧ lee (serieV M 4) 1 1 = blancoMarca (transformada b) 1) ↔
      (lee (serieU M 4) 1 1 = 0 ∧ lee (serieV M 4) 1 1 = 0) := by
  change (lee (serieU M 4) 1 1 + lee (serieV M 4) 1 1 = paresDivididos b 1 5 ∧ _) ↔ _
  rw [parUno,marcaPrimera h1]
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨by rw [hv,add_zero] at h;exact h,hv⟩
  · rintro ⟨hu,hv⟩
    exact ⟨by rw [hu,hv,add_zero],hv⟩

theorem segundaLectura (M : Motor s K) (h : fondoW b 0 0 = 1) (h1 : ∀ i, b 1 i = 0) :
    (LeePares M b 1 ∧ lee (serieV M 5) 2 1 = blancoMarca (transformada b) 2) ↔
      (lee (serieU M 5) 2 1 = b 2 1 / 2 + 2*b 2 2 ∧
       lee (serieV M 5) 2 1 = -(b 2 1 / 2 + b 2 2)) := by
  change (lee (serieU M 5) 2 1 + lee (serieV M 5) 2 1 = paresDivididos b 2 6 ∧ _) ↔ _
  rw [parDos h (by decide),marcaSegunda h h1]
  constructor
  · rintro ⟨ha,hv⟩
    refine ⟨?_,hv⟩
    rw [eq_sub_of_add_eq ha,hv]
    ring
  · rintro ⟨hu,hv⟩
    exact ⟨by rw [hu,hv];ring,hv⟩

/-- Coeficientes independientes de la masa a derivar. El signo va en la fuente. -/
def conflictos (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r : ℝ) : Serie2
  | 0, h => indicador h 0
  | 1, _ => 0
  | 2, h => (((2*r)^2) • (-parOrdenado U L R (dx x 0) (indicador h))) / 2
  | k+3, h => (((2*r)^(k+3)) • jet (fuente U L R x P (indicador h)) (k+2)) /
      (((k+2:ℕ):ℂ)+1)

theorem tablaDirecta (H : FondoAxial U L R C s) (W : Camino U L R x P) (r : ℝ) :
    bruta U L x P (cuentaFila R) r = conflictos U L R x P r := by
  funext k h
  match k with
  | 0 =>
    rw [leeBruta W,conflictos,jetCero,pow_zero,one_smul,masa,sum_eq_single_of_mem ∅ (vacia H)]
    · simp [cuentaFila,ReinasExtraccion.pieza,cambio]
    · intro Y _ hY
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hY
      have hz : cambio x Y 0 = 0 := prod_eq_zero ha (sub_self _)
      rw [ReinasExtraccion.pieza,hz,zero_mul,mul_zero]
  | 1 => exact primeraNula H W r h
  | 2 =>
    rw [conflictos,← segundoExacto H W,eq_div_iff (by norm_num : (2:ℂ) ≠ 0),mul_comm]
  | k+3 =>
    have hn : ((k+2:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+2)
    rw [conflictos,eq_div_iff hn,mul_comm]
    exact unOrdenMenos H W r (k+2) h

theorem mismaPrueba (M : Motor s K) (H : FondoAxial U L R C s) (W : Camino U L R x P)
    (r : ℝ) (N G : ℕ) (hv : lee (serieV M 3) 0 1 = 3/8) :
    PruebaLocal M (bruta U L x P (cuentaFila R) r) N G ↔
      PendientePositivo M (conflictos U L R x P r) N G := by
  rw [← tablaDirecta H W r]
  exact viaComun M N G (arranque H W r) hv

open ReinasRefina ReinasMetas.Hojas ReinasFila.Fisico
variable {D : Finset ℕ} {w : Finset ℕ → ℂ → ℂ} {n J p : ℕ} {a B r : ℝ}

theorem caminoDeRama (Y : DatosRama n s J p a B K r D L R C w) :
    Camino (catalogo n D) L R (viva L Y.x) (accion (catalogo n D) (viva L Y.x)) :=
  caminoVivo Y.H (fun e he =>
    (Y.h.regular e he).analyticAt (Metric.closedBall_mem_nhds _ Y.h.radio)) Y.hm

/-- Se aplica a una rama del padre o de cualquier hija ya equilibrada. -/
theorem ramaPorPares (Y : DatosRama n s J p a B K r D L R C w)
    (M : Motor s K) (N G : ℕ) :
    let U := catalogo n D
    let y := viva L Y.x
    PendientePositivo M (bruta U L y (accion U y) (cuentaFila R) r) N G ↔
    PendientePositivo M (conflictos U L R y (accion U y) r) N G := by
  intro U y
  rw [tablaDirecta Y.H (caminoDeRama Y) r]

/-- Una hoja arbitraria puede carecer de la marca inicial. Se conserva
esa prueba y se usa solamente el recorte que siempre vale. -/
theorem hojaPorPares {w₀ : Finset ℕ → ℝ} (A : PlanoTorres s U L w₀)
    (D₀ : Fin s → Fin s → ℝ) (hs : 0 < s) (hD : ∀ i, ∑ j, D₀ i j = 1)
    (M : Motor s K) (N G : ℕ) (r : ℝ) :
    let y := curva A D₀
    let P := fun _ : ℂ => accion (auxiliar A) y 0
    PruebaLocal M (bruta (auxiliar A) L y P (cuentaFila (filasDe A)) r) N G ↔
      PendienteFisico M (conflictos (auxiliar A) L (filasDe A) y P r) N G := by
  intro y P
  have H := fondo A
  have W := caminoTorres A D₀ hs hD
  rw [← tablaDirecta H W r]
  exact equivalencia M N G (arranque H W r)

end
end ReinasFibras.Insercion
