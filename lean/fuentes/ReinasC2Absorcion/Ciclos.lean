import ReinasCierreDos.Productos

/-! Artículo 6. Ciclos de sitios cuadráticos sin terminales.
El primer jet cuenta la inserción y el segundo el grado de campo.
No se invierte la matriz de tramos ni se exige brecha espectral. -/

namespace ReinasC2Absorcion.Ciclos
open Finset ReinasCorrespondencia ReinasExtraccion ReinasMarca
open ReinasUnica ReinasRecorte ReinasInserta ReinasOperador
open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 3200

def extrae (F : ℂ → ℂ → ℂ) (a g : ℕ) : ℂ :=
  jet (fun z => jet (F z) g) a

/-- Extraer los dos grados después de agrupar equivale a conservar
las dos etiquetas en cada apertura hasta el final. -/
theorem porFibra (P : Paquete) (d : P.indice → ℕ × ℕ) (a g : ℕ) :
    extrae (fun z t => ∑ u ∈ P.claves.image d,
      porGrados P d u.1 u.2 * (z^u.1 * t^u.2)) a g =
    porGrados P d a g := by
  let Q : Paquete := ⟨P.indice, P.claves.filter (fun i => (d i).2 = g), P.peso⟩
  have h : (fun z : ℂ => jet (fun t => ∑ u ∈ P.claves.image d,
        porGrados P d u.1 u.2 * (z^u.1 * t^u.2)) g) =
      ReinasComponentes.genera Q (fun i => (d i).1) := by
    funext z
    let A : Paquete := ⟨P.indice,P.claves,fun i => P.peso i * z^(d i).1⟩
    have ht : (fun t : ℂ => ∑ u ∈ P.claves.image d,
        porGrados P d u.1 u.2 * (z^u.1 * t^u.2)) =
        ReinasComponentes.genera A (fun i => (d i).2) := by
      funext t
      refine (porGradosEvalua P d (fun u => z^u.1 * t^u.2)).trans ?_
      simp only [ReinasComponentes.genera,A,mul_assoc]
    rw [ht]
    exact ReinasComponentes.jetGenera A (fun i => (d i).2) g
  rw [extrae,h,ReinasComponentes.jetGenera]
  simp only [Q,porGrados,filter_filter,Prod.mk.injEq]
  congr 1
  ext i
  simp [Prod.ext_iff,and_comm]

variable (S : Finset ReinasExtraccion.Linea) {B₀ H : MatPaq} (β : TramosB B₀) (δ : GradosH H)

/-- Apertura sin traza. El sitio k+1 tiene dos bocas. La etiqueta
de una boca puede repetirse en otra. Se incluyen vueltas y dígonos. -/
def aperturas (N : ℕ) (z t : ℂ) : ℂ :=
  ∑ k ∈ range N, (∑ C : CicloPuro k, (-1:ℂ)^(k+1) *
    (∑ u : PuertoDoble k → S, pesoEtiquetado C (0,false) (matrizDe S (valorB β t))
      (matrizDe S (valorH δ z)) u)) /
    (2^(k+1) * ((k+1).factorial:ℂ))

/-- El cociente por las 2l elecciones de boca en longitud l=k+1
se conserva incluso con etiquetas coincidentes. -/
theorem divisor (N : ℕ) (z t : ℂ) :
    aperturas S β δ N z t =
    ∑ k ∈ range N, ((-1:ℂ)^(k+1)/(2*((k:ℂ)+1))) *
      Matrix.trace ((matrizDe S (valorB β t) * matrizDe S (valorH δ z))^(k+1)) :=
  (ciclosPorEmparejamientos S β δ N z t).symm.trans (serieCiclosExacta S β δ N z t)

/-- Identidad en cada coeficiente para cualquier corte de Taylor. -/
theorem coeficiente (N a g : ℕ) :
    ciclosTraza S β δ N a g = extrae (aperturas S β δ N) a g := by
  calc
    _ = _ := (porFibra (serieTrazas S B₀ H N) (gradosTraza S β δ N) a g).symm
    _ = _ := congrArg (fun F => extrae F a g)
      (funext fun z => funext fun t => ciclosPorEmparejamientos S β δ N z t)

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- Se toman los tramos de torres, las columnas físicas vivas del Gram
y el mismo radio de extracción en toda la rama. -/
def sumaFisica : Serie2 :=
  extrae (aperturas (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))) (ordenInsercion J n))

theorem fisico (a g : ℕ) : (Balance.motor Y).ciclos a g = sumaFisica Y a g :=
  coeficiente (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (Cadenas.indiceH (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
      (columnasGram (columna n) (viva L Y.x))) (ordenInsercion J n) a g

theorem escalado (a g : ℕ) :
    ReinasUnica.lee (ReinasCierreDos.Productos.ciclo Y) a g = (s:ℂ)^g * sumaFisica Y a g := by
  rw [ReinasCierreDos.Productos.ciclo,leeDilata,leeDos,fisico]

end
end ReinasC2Absorcion.Ciclos
