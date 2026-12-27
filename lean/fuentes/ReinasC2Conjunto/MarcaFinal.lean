import ReinasC2Conjunto.MarcaSuma
import ReinasC2Conjunto.MarcaPerfil
import ReinasC2Conjunto.Puertos

/-! Identificación del peso conexo sin sitios en todo grado. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasCoste ReinasC2Radios
open ReinasC2Conjunto.Puertos (alCatalogo aWick envia recibe ida vuelta directa inversa)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 4200

variable {m g : ℕ} (x : Lista m)

def imagen (σ : Fin (tam x) → Fin (tam x)) : Diagrama :=
  dibuja x (alCatalogo (puertosEquiv x) σ)

def regresa (D : Diagrama) := aWick (puertosEquiv x) D.par

theorem envio (hx : x ∈ listas m (2*(g+1)+1))
    {σ : Fin (tam x) → Fin (tam x)} (hs : σ ∈ ligados x univ) :
    imagen x σ ∈ seleccion (g+2) x := by
  rw [ligados,todosPuertos] at hs
  obtain ⟨hp,hc⟩ := mem_filter.mp hs
  unfold imagen
  refine listo (τ:=alCatalogo (puertosEquiv x) σ) x hx (envia (puertosEquiv x) hp) ?_
  exact (ReinasC2Conjunto.Puertos.conexo (D:=imagen x σ) (B:=Wick.mismo (clase x))
    (puertosEquiv x) (num x none)
    (compatibilidad x) hp (ida (puertosEquiv x) σ)).mp hc

theorem regreso {D : Diagrama} (hd : D ∈ seleccion g x) :
    regresa x D ∈ ligados x univ := by
  obtain ⟨hp,hc⟩ := deVuelta x hd
  have hw := recibe (puertosEquiv x) hp
  rw [ligados,todosPuertos]
  exact mem_filter.mpr ⟨hw,(ReinasC2Conjunto.Puertos.conexo (D:=dibuja x D.par)
    (B:=Wick.mismo (clase x)) (puertosEquiv x) (num x none) (compatibilidad x) hw (vuelta (puertosEquiv x) hp)).mpr hc⟩

theorem porPerfil (hx : x ∈ listas m (2*(g+1)+1)) :
    masa x univ = ∑ D ∈ seleccion (g+2) x, ReinasC2Comparacion.Catalogo.resto D / 4 := by
  unfold masa
  refine sum_bij' (fun σ _ => imagen x σ) (fun D _ => regresa x D)
    (fun σ h => envio x hx h) (fun D h => regreso x h) ?_ ?_ ?_
  · intro σ _
    exact directa (puertosEquiv x) σ
  · intro D hd
    change dibuja x (alCatalogo (puertosEquiv x) (aWick (puertosEquiv x) D.par)) = D
    rw [inversa (puertosEquiv x) (deVuelta x hd).1,recuperacion x hd]
  · intro σ hs
    have hd := envio x hx hs
    unfold imagen at hd
    rw [ligados,todosPuertos] at hs
    rw [todosPuertos]
    exact valorNumerado (σ:=σ) x hd (mem_filter.mp hs).1 (ida (puertosEquiv x) σ)

theorem inscripcion : Catalogada conexa := by
  intro g
  rw [familias g]
  unfold suma
  refine sum_congr rfl fun m _ => ?_
  unfold bloque pesoTotal conexa
  refine congrArg (· / (m.factorial:ℝ)) (sum_congr rfl fun x hx => ?_)
  exact congrArg (precio x * ·) (porPerfil x hx)

theorem sinSitios (G : ℕ) : ReinasC2Campo.Marca.Componentes G := grafos inscripcion G

theorem saldoEntero : ReinasC2Comparacion.entero = -45360 :=
  ReinasC2Comparacion.dos.mp (sinSitios 2)

theorem grafo (G : ℕ) : ReinasC2Comparacion.grafo G :=
  (ReinasC2Comparacion.grafoIff G).mpr (sinSitios G)

end
end ReinasC2Conjunto.Marca
