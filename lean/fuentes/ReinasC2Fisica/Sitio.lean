import ReinasC2Fisica.Ventana
import ReinasTerna.Puerto

namespace ReinasC2Fisica.Sitio
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasC2Respuesta ReinasC2Catalogo ReinasC2Filas
open ReinasFirmada (TieneTubo)
open Raiz
open ReinasC2Cierre.Inserciones (cincoCostes sumaCinco)
open ReinasC2Paso.Ensamble (Perfil Admitida izq der)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


open ReinasC2Paso.Ensamble (Coinciden Vivas pesoDiagrama nudosEn)
variable (d : Diagrama)


/-- El test de todos los puertos se obtiene con la misma orientación que
en la suma de diagramas. Se invierte el par sólo si el menor está enfrente. -/
theorem ambos (hv : d.Valido) (T : Tablero) (y : Fin d.q → Fin T.n × Fin T.n)
    (l : Fin d.m → ℤ) (m : ℤ) (he : Coinciden T d y l m)
    (v : Puerto) (hp : v ∈ d.Puertos) (ht : d.tipo v = .identidad) :
    d.lineaP T y l m v = d.lineaP T y l m (d.par v) := by
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  by_cases h : v.orden < (d.par v).orden
  · exact he v (mem_filter.mpr ⟨hp,h⟩) ht
  have ho : (d.par v).orden < (d.par (d.par v)).orden := by
    rw [hpp]
    have : v.orden ≠ (d.par v).orden := fun eq => hne (orden_inj eq).symm
    omega
  have a := he (d.par v) (mem_filter.mpr ⟨hp',ho⟩) (htt.trans ht)
  rw [hpp] at a
  exact a.symm

theorem posFisica (hv : d.Valido) (T : Tablero) (y : Fin d.q → Fin T.n × Fin T.n)
    (l : Fin d.m → ℤ) (m : ℤ) (he : Coinciden T d y l m) : ct_S d y := by
  intro F i j hu
  obtain ⟨hi,hj,hF,hF',ht,ht',hpar⟩ := hu
  have e₁ := ambos d hv T y l m he (.sitio i F) ((sitio_mem d i F).mpr ⟨hi,hF⟩) ht
  rw [ct_linea_sitio d T y l m] at e₁
  rcases hpar with hd|⟨κ,t,t',h₁,h₂⟩
  · rw [hd,ct_linea_sitio d T y l m] at e₁
    exact (Prod.ext_iff.mp e₁).2
  have e₂ := ambos d hv T y l m he (.sitio j F) ((sitio_mem d j F).mpr ⟨hj,hF'⟩) ht'
  rw [ct_linea_sitio d T y l m,h₂] at e₂
  rw [h₁] at e₁
  have e₃ : d.lineaP T y l m (.nudo κ t) = d.lineaP T y l m (.nudo κ t') := rfl
  exact (Prod.ext_iff.mp (e₁.trans (e₃.trans e₂.symm))).2

theorem constante (hv : d.Valido) (g k : ℕ) (hg : (g:ℤ) = d.coste) (hq : d.q ≤ 2)
    (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)
    (he : Coinciden (Balance.motor Y).T d y l m) (hn : Redes.lectura Y d y l m k g ≠ 0) :
    ∀ i j, y i = y j := by
  by_cases h₂ : d.q = 2
  · by_cases hl : ∀ i j, d.Mismo i j
    · have hs := posFisica d hv _ _ _ _ he
      exact fun i j => ReinasTerna.Puerto.coincide hs (hl i j)
    exfalso
    apply hn
    rw [Redes.lectura]
    split
    · rw [← zero_add (0:ℂ)]
      refine congrArg₂ (· + ·) (sum_eq_zero fun z hz => ?_) (sum_eq_zero fun z hz => ?_)
      · obtain ⟨hp,ho⟩ := mem_filter.mp hz
        exact (hl (Ventana.dosEnTecho d z hv g hp ho h₂ hg).2).elim
      have hs := Ventana.secundarioDebajo d z hv g (mem_filter.mp hz).2
      omega
    rfl
  intro i j
  exact congrArg y (Fin.ext (by omega))

def importe (k g : ℕ) (y : Fin d.q → Fin n × Fin n) :=
  let T := (Balance.motor Y).T
  ∑ a ∈ nudosEn T d, ∑ j ∈ d.lineasMarca T with Coinciden T d y a j,
    Redes.lectura Y d y a j k g

/-- En el coste superior con al menos un sitio, la suma física tiene sólo
una coordenada de casilla, incluso si la red original tiene dos. -/
theorem unaCasilla (hv : d.Valido) (g k : ℕ) (hg : (g:ℤ) = d.coste)
    (hp : 0 < d.q) (hq : d.q ≤ 2) :
    Redes.diagrama Y d k g = pesoDiagrama Y d *
      ∑ x : Fin n × Fin n with Vivas d (fun _ => x) D L, importe Y d k g (fun _ => x) := by
  let a : Fin d.q := ⟨0,hp⟩
  let B := univ.filter fun y : Fin d.q → Fin n × Fin n => Vivas d y D L
  let A := univ.filter fun x : Fin n × Fin n => Vivas d (fun _ => x) D L
  let f : Fin n × Fin n → Fin d.q → Fin n × Fin n := fun x _ => x
  have hfi : Function.Injective f := fun _ _ eq => congrFun eq a
  change pesoDiagrama Y d * (∑ y ∈ B, importe Y d k g y) =
    pesoDiagrama Y d * (∑ x ∈ A, importe Y d k g (f x))
  apply congrArg (pesoDiagrama Y d * ·)
  rw [← sum_image hfi.injOn]
  symm
  apply sum_subset
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  intro y hy hn
  refine sum_eq_zero fun l _ => sum_eq_zero fun m hm => ?_
  by_contra h
  have eq := constante Y d hv g k hg hq y l m (mem_filter.mp hm).2 h
  have hh : f (y a) = y := funext (eq a)
  exact hn (mem_image.mpr ⟨y a,mem_filter.mpr ⟨mem_univ _,show Vivas d (f (y a)) D L by
    rw [hh]; exact (mem_filter.mp hy).2⟩,hh⟩)

end
end ReinasC2Fisica.Sitio
