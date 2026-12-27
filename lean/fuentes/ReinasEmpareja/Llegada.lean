import ReinasEmpareja.Mascara
import ReinasEmpareja.Campo
import ReinasEmpareja.Rellenos

namespace ReinasEmpareja.Llegada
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
set_option maxHeartbeats 2800000

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}

def origen (u v : Fin s → ℝ) (M : Fin s → Fin s → ℝ) :=
  Real.log ((∏ i, u i) * ∏ j, v j) + Real.log (perHoja M)

theorem extremo (hz : ParcialLegal π t z) (h : numerados π t z R G)
    {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ}
    (hd : ∀ i j, (if (i,j) ∈ Precios.mascara π t z R G then (1:ℝ) else 0) =
      u i * v j * M i j)
    (hp : 0 < perHoja M) (hf : 0 < (∏ i, u i) * ∏ j, v j) :
    terminan (filasRuta π t) z = Real.exp (origen u v M) *
      activaMenor M (Oblicuas.legal (Precios.original R G)) (Precios.mascara π t z R G) := by
  rw [Rellenos.cuenta hz h,← Campo.lleno,Campo.normaliza _ hd hp hf]
  simp [origen]

/-- ζ corta las prescripciones. η corta las filas seleccionadas.
    Las dos constantes no tienen por qué coincidir. -/
theorem transfiere (a : Escala lam) (d J p : ℕ) (hz : ParcialLegal π t z)
    (h : numerados π t z R G)
    {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ}
    {P : Finset (Local.Sitio (n-t)) → ℝ} {ζ : ℝ}
    (hd : ∀ i j, (if (i,j) ∈ Precios.mascara π t z R G then (1:ℝ) else 0) =
      u i * v j * M i j)
    (hf : 0 < (∏ i, u i) * ∏ j, v j)
    (hc : Local.Cotas (Precios.mascara π t z R G) (Precios.original R G) M P C K α)
    (hα : 0 ≤ α) (hs : 0 < n-t) (hk : 0 ≤ K)
    (he : Mascara.tasa α (2*Real.exp 1*K) ≤ ζ/4)
    (hζ : 0 < ζ) (hn : 2 ≤ ζ*((n-t:ℕ):ℝ))
    (F : Finset (Fin (n-t)) → ℂ → ℂ) :
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let Z := activaMenor M (Oblicuas.legal D)
    let c := origen u v M
    (∀ T ⊆ A, 0 < Larga.prefijo ζ (n-t) Z T) →
    normaSitios A (fun T => Real.log (Larga.prefijo ζ (n-t) Z T)) ≤ ζ*((n-t:ℕ):ℝ)/4 →
    V = c + (F univ 1).re → ρ^2 ≤ 4/3 → 0 ≤ B →
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*B ≤ caja (comun a J)*(n:ℝ)^2 →
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) →
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) →
    GermenComun F →
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p U w T L Y.card) →
    Activacion a d n (n-t) J p η ρ (terminan (filasRuta π t) z) V := by
  intro A D Z c hp hl hv hr hb hu ha ht hg hY
  have hsym : Symmetric D := Precios.simetria _ _
  have hcar := Mascara.completa hc hsym hα hs hk he hζ hn hp hl
  refine ⟨Local.Sitio (n-t),A,Prod.fst,Z,F,c,_,B,extremo hz h hd hc.positiva hf,
    hv,hr,hb,hu,hcar,ha,ht,hg,?_⟩
  intro Y hy
  obtain ⟨U,w,T,L,hm,hl',hR⟩ := hY Y hy
  refine ⟨U,w,T,L,hm.trans ((Campo.normaliza D hd hc.positiva hf Y).trans ?_),hl',hR⟩
  unfold porFilas
  refine congrArg (fun W : Finset (Fin (n-t) × Fin (n-t)) => Real.exp c * Z W) ?_
  ext i
  simp only [mem_filter,A]

end
end ReinasEmpareja.Llegada
