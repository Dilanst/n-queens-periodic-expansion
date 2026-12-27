import ReinasC2Pesos
import ReinasC2Absorcion.Producto
import ReinasC2Absorcion.Grado
import ReinasC2Absorcion.Ciclos

/-! Artículo 6. Las pruebas de soporte y de los datos locales bastan.
La conservación no se incluye como hipótesis. -/
namespace ReinasC2Absorcion.Red
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos ReinasC2Paso.Ensamble
open ReinasC2Pesos.Ventanas (todos mem_todos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K}

def dentro (S : Finset Linea) (T : Tablero) (D : Diagrama)
    (y : Fin D.q → Fin T.n × Fin T.n) (l : Fin D.m → ℤ) (m : ℤ) :=
  ∀ p : ↥(enlaces D), D.lineaP T y l m p ∈ S ∧ D.lineaP T y l m (D.par p) ∈ S

/-- Las dos tablas de entrada son de un tramo y de un solo sitio cuadrático.
La coincidencia local es la del paquete de campo en cuatro perfiles.
El recorte de soporte sólo se usa para términos de peso nulo. -/
structure Datos (M : Motor s K) where
  S : Finset Linea
  B : MatPaq
  H : MatPaq
  β : TramosB B
  δ : GradosH H
  E : MatPaq
  N : ℕ
  sim : Simetrico β δ E
  localiza : Coincide M.etiquetas S β δ E N
  recorte : ∀ (D : Diagrama) (y : Fin D.q → Fin M.T.n × Fin M.T.n)
    (l : Fin D.m → ℤ) (m : ℤ), D.Valido → l ∈ nudosEn M.T D →
    m ∈ D.lineasMarca M.T → ¬ dentro S M.T D y l m →
    ∀ a g, valorTermino M.etiquetas D y l m a g = 0
  puro : ∀ a g, M.ciclos a g = ciclosTraza S β δ N a g

variable (A : Datos M) (D : Diagrama)
  (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ)

def punto (a g : ℕ) :=
  if h : dentro A.S M.T D y l m then
    let i := fun p : ↥(enlaces D) => (⟨_,(h p).1⟩ : ↥A.S)
    let j := fun p : ↥(enlaces D) => (⟨_,(h p).2⟩ : ↥A.S)
    (nudos M.T D * prefactor M.T D y l m) *
      ∑ t : ↥(enlaces D) → Perfil,
        let z := molde (D:=D) 0 t
        lee ((polSitios M.etiquetas D y * u^(marcaIdentidad z).card) *
          Producto.todas A.S A.β A.δ A.E A.N t i j) a (g+(libres z).card)
  else (0:ℂ)

theorem puntual (hv : D.Valido) (hl : l ∈ nudosEn M.T D) (hm : m ∈ D.lineasMarca M.T)
    (a g : ℕ) : punto A D y l m a g = valorTermino M.etiquetas D y l m a g := by
  unfold punto
  split
  next h =>
    let i := fun p : ↥(enlaces D) => (⟨_,(h p).1⟩ : ↥A.S)
    let j := fun p : ↥(enlaces D) => (⟨_,(h p).2⟩ : ↥A.S)
    have ha : Asignados (T:=M.T) D y l m A.S i j := fun _ => ⟨rfl,rfl⟩
    rw [contraeFinita M.etiquetas D y l m A.S A.β A.δ A.E A.N i j
      A.sim A.localiza ha hv a g]
    simp only [Producto.producto,contraccion,i,j]
  next h => exact (A.recorte D y l m hv hl hm h a g).symm

def abierta (a g : ℕ) :=
  simetriaRed D * ∑ y : Fin D.q → Fin M.T.n × Fin M.T.n,
    ∑ l ∈ nudosEn M.T D, ∑ m ∈ D.lineasMarca M.T, punto A D y l m a g

theorem conserva (hv : D.Valido) (a g : ℕ) :
    abierta A D a g = ReinasC2Pesos.Ventanas.peso M D a g := by
  rw [abierta,ReinasC2Pesos.Ventanas.peso,ordenes,pesoRed]
  apply congrArg (simetriaRed D * ·)
  exact sum_congr rfl fun y _ => sum_congr rfl fun l hl =>
    sum_congr rfl fun m hm => puntual A D y l m hv hl hm a g

theorem apertura (hv : D.Valido) (z : ℂ) (hz : z ≠ 0) (a g : ℕ) :
    z^g * abierta A D a g = Grado.abierta M D z a g := by
  rw [conserva A D hv,Grado.conservacion M D hv z hz]

def amplitud (marca : Bool) (L a g : ℕ) := (s:ℂ)^g *
  ((∑ D ∈ todos M marca L, abierta A D a g) +
    if marca then 0 else Ciclos.extrae (Ciclos.aperturas A.S A.β A.δ A.N) a g)

/-- A cualquier recorte finito, sin límite ni reordenación infinita. -/
theorem leeRed (marca : Bool) (L a g : ℕ) :
    amplitud A marca L a g =
      lee (if marca then serieV M L else serieU M L) a g := by
  have h : (∑ D ∈ todos M marca L, abierta A D a g) =
      ∑ D ∈ todos M marca L, ReinasC2Pesos.Ventanas.peso M D a g :=
    sum_congr rfl fun d hd => conserva A d ((mem_todos M marca L d).mp hd).1 a g
  rw [amplitud,h,ReinasC2Pesos.Ventanas.lectura,A.puro,
    Ciclos.coeficiente]

theorem wick (marca : Bool) (L a g : ℕ) (hl : a+3*g ≤ L) :
    amplitud A marca L a g = ReinasC2Pesos.Comun.wick M marca a g := by
  rw [leeRed,ReinasC2Pesos.Comun.leeWick]
  exact ReinasC2Pesos.Fibras.exacta M marca L a g hl

open ReinasC2Pesos.Parejas
open ReinasC2Pesos.Ventanas (signo)

/-- Identidad por forma. No requiere compensación entre diagramas de
formas distintas. En la derecha se conservan las elecciones de la columna. -/
theorem porForma {d : ℕ} (e : Fin d ≃ ↥D.Puertos) (i : Fin d) (hv : D.Valido)
    (marca : Bool) (hm : signo marca D) (a g L : ℕ) (hl : a+3*g ≤ L) :
    (∑ F ∈ (todos M marca L).filter (fun q => ReinasC2Pesos.Parejas.forma q = ReinasC2Pesos.Parejas.forma D), abierta A F a g) =
      ∑ σ ∈ conexas D e i, ∑ W ∈ ReinasC2Pesos.Puertos.elecciones (modelo D e σ),
        ReinasC2Pesos.Ventanas.peso M
          (ReinasC2Pesos.Puertos.elige (modelo D e σ) W) a g := by
  refine Eq.trans ?_ (ReinasC2Pesos.Parejas.porGrado D e i hv M marca hm a g L hl)
  exact sum_congr rfl fun F hF =>
    conserva A F ((mem_todos M marca L F).mp (mem_filter.mp hF).1).1 a g

def coeficiente (marca : Bool) (a g : ℕ) :=
  if marca then amplitud A true (a+3*g) a g
  else ((a:ℂ)+1) * amplitud A false (a+1+3*g) (a+1) g

theorem interior (marca : Bool) (a g : ℕ) :
    coeficiente A marca a g = ReinasC2Pesos.Comun.diagramas M marca a g := by
  rw [coeficiente, ReinasC2Pesos.Comun.diagramas, wick A true _ a g le_rfl,
    wick A false _ (a+1) g le_rfl]

end
end ReinasC2Absorcion.Red
