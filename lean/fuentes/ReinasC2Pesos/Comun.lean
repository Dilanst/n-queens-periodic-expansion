import ReinasC2Pesos.Wick
import ReinasC2Pesos.Formula

/-! Artículo 6. Una sola correspondencia de pesos para toda trayectoria
    de masas. La etiqueta m distingue la marca de la derivada ordinaria.
    El coeficiente de la derecha no depende del motor de diagramas. -/
namespace ReinasC2Pesos.Comun
open Finset ReinasRecorte ReinasCorrespondencia ReinasInserta
open ReinasExtraccion hiding lee leeSuma
open ReinasUnica ReinasComponentes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 3200

variable {s : ℕ} {K : ℝ} {U : Atomos} {L R C : Finset ℕ}
    {x : Finset ℕ → ℂ → ℂ} (M : Motor s K)

open ReinasCoste ReinasC2Pesos.Parejas ReinasC2Pesos.Ventanas

/-- Los vértices, con sus direcciones, se fijan antes de emparejar.
El representante sólo proporciona una enumeración de los puertos. -/
def grupo (m : Bool) (a g : ℕ) (q : Diagrama) : ℂ :=
  if h : ∃ D : Diagrama, D.Valido ∧ D.Conexo ∧ signo m D ∧ forma D = q then
    let D := h.choose
    let e := (Fintype.equivFin ↥D.Puertos).symm
    let i := e.symm (⟨Exists.choose h.choose_spec.2.1.1,Exists.choose_spec h.choose_spec.2.1.1⟩ : ↥D.Puertos)
    ∑ σ ∈ conexas D e i, ∑ S ∈ Puertos.elecciones (modelo D e σ),
      peso M (Puertos.elige (modelo D e σ) S) a g
  else 0

def wick (m : Bool) (a g : ℕ) : ℂ :=
  (s:ℂ)^g * ((∑ q ∈ (todos M m (a+3*g)).image forma, grupo M m a g q) +
    if m then 0 else M.ciclos a g)

theorem leeWick (m : Bool) (a g : ℕ) :
    wick M m a g = Fibras.fuente M m a g := by
  let S := todos M m (a+3*g)
  have eq : (∑ q ∈ S.image forma, grupo M m a g q) = ∑ D ∈ S, peso M D a g := by
    rw [← sum_fiberwise_of_maps_to (s:=S) (t:=S.image forma) (g:=forma)
      (fun _ ht => mem_image_of_mem forma ht) (fun D => peso M D a g)]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨D,hd,hf⟩ := mem_image.mp hq
    obtain ⟨hv,hc,hm,_⟩ := (mem_todos M _ _ D).mp hd
    have h : ∃ E : Diagrama, E.Valido ∧ E.Conexo ∧ signo m E ∧ forma E = q :=
      ⟨D,hv,hc,hm,hf⟩
    rw [grupo,dif_pos h]
    have hf' : forma h.choose = q := h.choose_spec.2.2.2
    let e := (Fintype.equivFin ↥h.choose.Puertos).symm
    let i := e.symm (⟨Exists.choose h.choose_spec.2.1.1,Exists.choose_spec h.choose_spec.2.1.1⟩ : ↥h.choose.Puertos)
    have z := Parejas.porGrado h.choose e i h.choose_spec.1 M m h.choose_spec.2.2.1
      a g (a+3*g) le_rfl
    rw [hf'] at z
    exact z.symm
  dsimp only [S] at eq
  unfold wick Fibras.fuente
  rw [eq,Fibras.agrupa]

/-- Cada componente ordinaria puede distinguir una de las a+1 etiquetas.
    La marcada lleva ya su raíz, sin un segundo factor de elección. -/
def diagramas (m : Bool) (a g : ℕ) : ℂ :=
  if m then wick M true a g else
    ((a:ℂ)+1) * wick M false (a+1) g

/-- La misma unidad se divide a ambos lados. El índice de la inversa
    finita es el del coeficiente y no depende de la ventana exterior. -/
def fisica (b : Serie2) (m : Bool) (a g : ℕ) : ℂ :=
  let Y := Formula.masa b false
  let Z := Formula.masa b true
  lee ((if m then dos Z else dz (dos Y)) * inversoFin Y (a+1+3*g)) a g

def tabla (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (r : ℝ) :=
  bruta U L x (accion U x) (cuentaFila R) r

def Iguales (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (r : ℝ)
    (N G : ℕ) : Prop :=
  ∀ (m : Bool) (a : ℕ), (if m then a ≤ N else a < N) →
    ∀ g ≤ G, diagramas M m a g = fisica (tabla U L R x r) m a g

theorem ordinaria (b : Serie2) (a g : ℕ) :
    LocalU M (fondoW b) a g ↔ diagramas M false a g = fisica b false a g := by
  have hd : lee (serieU M (a+1+3*g)) (a+1) g = Fibras.fuente M false (a+1) g :=
    Fibras.exacta M false _ _ _ le_rfl
  simp only [LocalU,leeD,hd,diagramas,leeWick,fisica,Bool.false_eq_true,if_false,
    Formula.masaU,aisladoU]
  exact eq_comm

theorem marcada (b : Serie2) (a g : ℕ) :
    LocalV M (fondoW b) (marcaWick b) a g ↔
      diagramas M true a g = fisica b true a g := by
  have hd : lee (serieV M (a+3*g)) a g = Fibras.fuente M true a g :=
    Fibras.exacta M true _ _ _ le_rfl
  simp only [LocalV,hd,diagramas,leeWick,fisica,if_true,Formula.masaU,Formula.masaV,aisladoV]
  exact eq_comm

/-- Equivalencia sin hipótesis de comparación, ni de validez
    asintótica, ni de signos. La realización física es el lado derecho. -/
theorem correspondencia (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (N G : ℕ) :
    ReinasUnica.Canon.cotejo M U L R C x r N G ↔ Iguales M U L R x r N G := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  have h0 : fondoW (tabla U L R x r) 0 0 = 1 :=
    (sinCero H hp hx r 0).trans (brutoInicial 0)
  have h := cotejoAislado M H hx r N G
  dsimp only at h
  refine h.trans ((porCoeficiente M h0).trans ?_)
  constructor
  · rintro ⟨hu,hv⟩ m a ha g hg
    cases m
    · exact (ordinaria M _ a g).mp (hu a ha g hg)
    · exact (marcada M _ a g).mp (hv a ha g hg)
  · intro hh
    exact ⟨fun a ha g hg => (ordinaria M _ a g).mpr (hh false a ha g hg),
           fun a ha g hg => (marcada M _ a g).mpr (hh true a ha g hg)⟩

/-- Dos motores que realizan los mismos datos no pueden diferir en
    ninguna suma ponderada leída, aunque usen etiquetas distintas. -/
theorem unicidad {s' : ℕ} {K' : ℝ} (M' : Motor s' K') {r : ℝ} {N G : ℕ}
    (h : Iguales M U L R x r N G) (h' : Iguales M' U L R x r N G)
    (m : Bool) (a : ℕ) (ha : if m then a ≤ N else a < N) (g : ℕ) (hg : g ≤ G) :
    diagramas M m a g = diagramas M' m a g :=
  (h m a ha g hg).trans (h' m a ha g hg).symm

end
end ReinasC2Pesos.Comun
