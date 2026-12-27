import ReinasC2Pesos.Bajas
import ReinasC2Pesos.ControlTorres

/-! Artículo 6, c₂. Sólo se transportan enunciados por equivalencia.
Las pruebas de los radios, del control del logaritmo y de los límites
se importan de los módulos anteriores. -/

namespace ReinasC2Pesos
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasConjunto ReinasOperador ReinasFibras.Insercion ReinasUnica.Bloques
open ReinasCoste (sumasFinitas)
open ReinasFirmada (TieneTubo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 3400

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


def rama : Prop :=
  Bajas.restante Y (ordenInsercion J n) (gradoAux (ordenInsercion J n) J)

theorem viaRama : rama Y ↔ Ramas.rama Y :=
  (Bajas.basta Y le_rfl).trans
    (Comun.correspondencia (Balance.motor Y) Y.H (Ramas.regular Y) r _ _).symm

def filas : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      rama Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, rama (Z.hija d hd)


theorem inserciones : filas ↔ ReinasC2Restos.Inserciones := by
  rw [← Ramas.equivale]
  simp only [filas,Ramas.filas,viaRama]

/-- La trayectoria de torres usa también los pares que se anulan en z=1. -/
def hoja (M : Motor s K) (D : Fin s → Fin s → ℝ) (ρ : ℝ) (N G : ℕ) :=
  Comun.Iguales M (Torres.base s) (Torres.lineas s) (Torres.filas s) (Torres.camino D) ρ N G

theorem viaHoja (M : Motor s K) {D : Fin s → Fin s → ℝ}
    (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (ρ : ℝ) (N G : ℕ) :
    hoja M D ρ N G ↔ ReinasC2Restos.Recorte.Primitivas M D ρ N G :=
  (Comun.correspondencia M (Torres.fondo s) (Torres.analitica D) ρ N G).symm.trans
    (Torres.equivalencia M hs hf ρ N G)

end
end ReinasC2Pesos

namespace ReinasC2Pesos.Terminal
open Finset Filter Topology Metric ReinasRecorte ReinasInserta ReinasExtraccion
open ReinasComponentes.Llegada ReinasCorrespondencia ReinasComponentes
open ReinasUnica ReinasMarca ReinasUnica.Bloques
open ReinasOperador (gradoAux)
open ReinasC2Fisica.Cara
open ReinasDiscos.Ancla (Clase)
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Corta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 2600

variable {lam : ℝ} {s n d : ℕ}


def Germen (a : Escala lam) (J N : ℕ) (D : Fin s → Fin s → ℝ) (v : ℝ) : Prop :=
  ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 a.R) ∧
    P 1 = ((v-logUnif s:ℝ):ℂ) ∧ (∀ z ∈ closedBall (0:ℂ) a.R, ‖P z‖ ≤ a.W) ∧
    ∃ (M : Motor s a.K) (x : SitiosZ M.T) (b : AristasZ) (c : ℂ → ℂ),
     (∀ F i j, Ajuste a.r N (x F i j) (sitioZ M.etiquetas F i j)) ∧
     (∀ i j, Ajuste a.r N (b i j) (campoZ M.etiquetas i j)) ∧
     AlRadio a.r N c (olvidaG M.ciclos) ∧
     (P =ᶠ[𝓝 0] fun z => potencialZ s J (fun _ => 0) c x b z - logPlano s) ∧
     hoja M D a.r N (gradoAux N J)


theorem germenIff (a : Escala lam) (J N : ℕ) {D : Fin s → Fin s → ℝ}
    (hs : 0 < s) (hf : ∀ i, ∑ j, D i j = 1) (v : ℝ) :
    Germen a J N D v ↔ ReinasC2Restos.Terminal.Germen a J N D v := by
  simp only [Germen,ReinasC2Restos.Terminal.Germen,viaHoja _ hs hf]

open ReinasC2Restos.Terminal (Carta)
def Datos (a : Escala lam) (J n m : ℕ) (U : Atomos) (L : Finset ℕ) (V : ℝ) : Prop :=
  Carta a m U L (fun _ _ => True) →
  Carta a m U L (fun D q => Germen a J (ordenInsercion J n) D (V-q))


theorem datosIff (a : Escala lam) (J n m : ℕ) (U : Atomos) (L : Finset ℕ) (V : ℝ) :
    Datos a J n m U L V ↔ ReinasC2Restos.Terminal.Datos a J n m U L V := by
  refine imp_congr Iff.rfl ?_
  constructor
  · rintro ⟨H,D,f,g,q,hD,hf,hg,hu,hq,hp⟩
    exact ⟨H,D,f,g,q,hD,hf,hg,hu,hq,(germenIff a _ _ hD.tam hf _).mp hp⟩
  · rintro ⟨H,D,f,g,q,hD,hf,hg,hu,hq,hp⟩
    exact ⟨H,D,f,g,q,hD,hf,hg,hu,hq,(germenIff a _ _ hD.tam hf _).mpr hp⟩

end
end ReinasC2Pesos.Terminal

namespace ReinasC2Pesos.Terminal
open ReinasC2Fisica.Cara
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000


open ReinasRamas.Llegada (Ramas Corta)
variable {n s : ℕ} {lam : ℝ}

def campos (a : Escala lam) (J p : ℕ) (R G : Fin s → Fin n)
    (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (P : Finset ℕ → ℝ) : Prop :=
  let U := ReinasC2Fisica.Cara.atomos R G A Y
  let w : Finset ℕ → ℝ := fun _ => 1
  ∀ D T, Alcance U w (lineas R G) (Y.image R) D T →
    (T = ∅ → Datos a J n (s-Y.card) U D (P D)) ∧
    (T ≠ ∅ → ∃ i ∈ Y, R i ∈ T ∧ ∃ W F,
      CampoLocal n J p a.c (base a) (comun a J) U D (R i).val W F ∧
      ∀ j, (i,j) ∈ A → cuatro (R i) (G j) ⊆ D →
        pesoMascara D W F (cuatro (R i) (G j)) 1 =
          ((Real.exp (P (D \ cuatro (R i) (G j)) - P D) : ℝ) : ℂ))

theorem camposIff (a : Escala lam) (J p : ℕ) (R G : Fin s → Fin n)
    (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (P : Finset ℕ → ℝ) :
    campos a J p R G A Y P ↔ ReinasC2Restos.Terminal.campos a J p R G A Y P := by
  simp only [campos,ReinasC2Restos.Terminal.campos,datosIff]
end
end ReinasC2Pesos.Terminal

namespace ReinasC2Pesos.Trayectoria
open ReinasC2Fisica
open ReinasC2Cierre.Mascaras
open Finset Metric ReinasFisica ReinasNexos ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto tramoD vivas atomos celda cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasMascara (cuatro cardCuatro)
open ReinasC2Filas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

open ReinasInserta ReinasExtraccion
/-- Potencial del artículo 6, evaluado sólo en los ceros del margen físico. -/
def Construccion {n : ℕ} {lam : ℝ} (C σ α : ℝ) (a : ReinasFibras.Hoja.Escala lam)
    (J p : ℕ) (η : ℝ) (π : OrdenFila n) (t : ℕ) (q : Posicion n) (V : ℝ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ 4 + 24*W ≤ caja (ReinasFibras.Hoja.comun a J) ∧
    ∀ (R G : Fin (n-t) → Fin n), numerados π t q R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      let F := fisico R G (Precios.mascara π t q R G) M
      let r := 32*K C σ*(α*C)
      ∃ Q : (Fin (n-t) → ℂ) × Estado n (n-t) → ℂ,
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < r → F (y,x) = 0 →
        AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (b : ℂ), ‖b‖ = 4 → ∀ x, ‖x‖ < r →
        F (rayo Y b,x) = 0 → ‖Q (rayo Y b,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < r → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < r → F (bandera Y,x) = 0 →
        ∃ T : Finset ℕ → ℝ, T (Cara.lineas R G) = c + (Q (bandera Y,x)).re ∧
          Terminal.campos a J p R G (Precios.mascara π t q R G) Y T)

theorem construccionIff {n : ℕ} {lam : ℝ} (C σ α : ℝ) (a : ReinasFibras.Hoja.Escala lam)
    (J p : ℕ) (η : ℝ) (π : OrdenFila n) (t : ℕ) (q : Posicion n) (V : ℝ) :
    Construccion C σ α a J p η π t q V ↔
      ReinasC2Restos.Trayectoria.Construccion C σ α a J p η π t q V := by
  simp only [Construccion,ReinasC2Restos.Trayectoria.Construccion,Terminal.camposIff]
end
end ReinasC2Pesos.Trayectoria

namespace ReinasC2Pesos
open ReinasC2Fisica
open ReinasC2Radios.Cubo
open ReinasUnion
open ReinasSaldo ReinasContraccion ReinasFisica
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
set_option maxHeartbeats 5600000

def Llegada : Prop :=

  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧ R^2 ≤ 4/3 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      a.C = 2*C ∧ a.ρ = 1-(1-max σ 0)/2 ∧ 2*a.c ≤ b ∧
      ReinasDiscos.Ancla.techo a.C a.E a.ρ + 1 + a.W ≤ tope a J ∧
      2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Trayectoria.Construccion C σ α a J p η π (parada b n) z (P J m b ρ π (parada b n) z)



theorem llegadaIff : Llegada ↔ ReinasC2Restos.Llegada := by
  simp only [Llegada,ReinasC2Restos.Llegada,Trayectoria.construccionIff]

open Topology ReinasC2Articulo ReinasPuente ReinasPaso ReinasAnaliticas ReinasMomentos

/-- Cierre condicional con una única ley de pesos, en las dos trayectorias. -/
theorem segundo (hi : filas) (ha : Llegada) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos ReinasFila.Fisico.predictorCanonico (ReinasC2Cierre.Primera.valorUno+u)
        (ReinasC2Cierre.Trazas.valorDos+v) :=
  ReinasC2Restos.segundo (inserciones.mp hi) (llegadaIff.mp ha)

end
end ReinasC2Pesos
