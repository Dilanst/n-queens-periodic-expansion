import ReinasComponentes.Primitivas
import ReinasComponentes.NewtonW
namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}

open ReinasOperador

/-- Las dos pruebas se pueden hacer por coeficiente, sin pasar a
    ninguna suma infinita ni imponer un recorte común a todos los órdenes. -/
def LocalU (M : Motor s K) (Y : Serie2) (a g : ℕ) : Prop :=
  lee (aisladoU Y (a+1+3*g)) a g = lee (dz (serieU M (a+1+3*g))) a g

def LocalV (M : Motor s K) (Y Z : Serie2) (a g : ℕ) : Prop :=
  lee (aisladoV Y Z (a+1+3*g)) a g = lee (serieV M (a+3*g)) a g

theorem bajaU (M : Motor s K) {l : ℕ} (hl : a+1+3*g ≤ l) :
    lee (dz (serieU M l)) a g = lee (dz (serieU M (a+1+3*g))) a g := by
  obtain ⟨hu,_⟩ := soportesUV M.X (ordenes M) M.ciclos
    (registradas M.X (fichasRed M.etiquetas)) M.gradoC
  rw [leeD,leeD]
  apply congrArg (((a:ℂ)+1)*·)
  exact (totalLee s hu (N:=a+1) (G:=g) hl a (by omega) g le_rfl).trans
    (totalLee s hu (N:=a+1) (G:=g) le_rfl a (by omega) g le_rfl).symm

theorem bajaV (M : Motor s K) {l : ℕ} (hl : a+3*g ≤ l) :
    lee (serieV M l) a g = lee (serieV M (a+3*g)) a g := by
  obtain ⟨_,hv⟩ := soportesUV M.X (ordenes M) M.ciclos
    (registradas M.X (fichasRed M.etiquetas)) M.gradoC
  simp only [serieV,leeDilata,ReinasUnica.pos,leeFin,leeDos]
  apply congrArg ((s:ℂ)^g * ·)
  symm
  refine sum_subset (range_mono hl) ?_
  intro j _ hj
  rw [mem_range] at hj
  by_contra hn
  have := (hv (j+1) a g hn).2
  omega

theorem porCoeficiente (M : Motor s K) (h : Y 0 0 = 1) :
    (Cerca N G (aisladoU Y (N+1+3*G)) (dz (serieU M (N+3*G))) ∧
     Cerca (N+1) G (aisladoV Y Z (N+1+3*G)) (serieV M (N+3*G))) ↔
    (∀ a < N, ∀ g ≤ G, LocalU M Y a g) ∧
    (∀ a ≤ N, ∀ g ≤ G, LocalV M Y Z a g) := by
  unfold Cerca LocalU LocalV aisladoU aisladoV
  simp only [Nat.lt_succ_iff]
  apply and_congr
  · refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun g =>
      forall_congr' fun hg => ?_
    rw [filaInversa (a:=a) (g:=g) h _ (by omega : a+1+3*g ≤ N+1+3*G),
      bajaU M (a:=a) (g:=g) (by omega : a+1+3*g ≤ N+3*G)]
  · refine forall_congr' fun a => forall_congr' fun ha => forall_congr' fun g =>
      forall_congr' fun hg => ?_
    rw [filaInversa (a:=a) (g:=g) h _ (by omega : a+1+3*g ≤ N+1+3*G),
      bajaV M (a:=a) (g:=g) (by omega : a+3*g ≤ N+3*G)]

/-- La única entrada física de los dos lados es la misma tabla de momentos
    factoriales de los soportes. El predicado de la marca incluye a = 0. -/
def baseN (b : Serie2) : Serie2 :=
  fun a g => ensamble b (fun h => brutoW h g) (2*g+1) a
def marcaN (b : Serie2) : Serie2 :=
  fun a g => ensamble b (fun h => diferenciaW h g) (2*g) a

def PruebaLocal (M : Motor s K) (b : Serie2) (N G : ℕ) : Prop :=
  (∀ a < N, ∀ g ≤ G, LocalU M (baseN b) a g) ∧
  (∀ a ≤ N, ∀ g ≤ G, LocalV M (baseN b) (marcaN b) a g)

theorem soloDos (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (N G : ℕ) :
    ReinasUnica.Canon.cotejo M U L R C x r N G ↔
    PruebaLocal M (bruta U L x (accion U x) (cuentaFila R) r) N G := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  have ey (b : Serie2) : baseN b = fondoW b :=
    funext fun i => funext fun j => (sinNewton b i j).symm
  have ez (b : Serie2) : marcaN b = marcaWick b :=
    funext fun i => funext fun j => (marcaNewton b i j).symm
  rw [PruebaLocal,ey,ez]
  exact (cotejoAislado M H hx r N G).trans
    (porCoeficiente M ((sinCero H hp hx r 0).trans (brutoInicial 0)))

theorem realizaLocal {b ρ D : ℝ} {w : Finset ℕ → ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (M : Motor s K) (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hd : Disco U L x s ρ D) (hc : 32*r*baseDisco ρ D ≤ 1)
    (h : PruebaLocal M (bruta U L x (accion U x) (cuentaFila R) r)
      (ordenInsercion J n) (gradoAux (ordenInsercion J n) J))
    (h0 : P 0 + sumaCampo L v 0 = logPlano s)
    (hp : CampoConexo M (fun z => P z + sumaCampo L v z) (accion U x) r J
      (ordenInsercion J n)) :
    Realiza U L w P r b K J n :=
  realizaUnica M hs hb hn H ho hv hcal hd hc
    ((soloDos M H hd.analitica r _ _).mpr h) h0 hp
end
end ReinasComponentes
