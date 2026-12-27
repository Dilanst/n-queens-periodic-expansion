import ReinasC2Conjunto

/-! Respuesta al orden de sitio uno, simultánea en todos los grados g.
La cuenta h es el número de filas axiales cubiertas. El puerto de
contacto está incluido en la serie con marca. -/
namespace ReinasC2Respuesta.Fuente
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open ReinasC2Conjunto.Pares
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


def sin (h : ℕ) : Aux := PowerSeries.mk (brutoW h)
def dif (h : ℕ) : Aux := PowerSeries.mk (diferenciaW h)
def fact (h : ℕ) : Aux := PowerSeries.mk (fun g => (coefIns h g : ℂ))
def normal (h : ℕ) : Aux := sin h * (sin 0)⁻¹
def delta (h : ℕ) : Aux := dif h * (sin 0)⁻¹
def escala : Aux := 1 + delta 0

theorem factUno {h : ℕ} (hh : h ≤ 1) : fact h = 1 := by
  apply PowerSeries.ext
  intro k
  rw [fact,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  obtain ⟨h0,h1,h2,_⟩ := ReinasOperador.coeficienteIns
  cases k with
  | zero => simp [h0]
  | succ k =>
    rcases Nat.eq_zero_or_pos h with he | he
    · simp [he,h1]
    · have : h = 0+1 := by omega
      rw [this,h2]
      simp [h1]

theorem factDos (g : ℕ) : PowerSeries.coeff ℂ g (fact 2) = 1 := by
  obtain ⟨h0,h1,h2,_⟩ := ReinasOperador.coeficienteIns
  rw [fact,PowerSeries.coeff_mk]
  induction g with
  | zero => simp [h0]
  | succ g ih =>
    have hp : coefIns 1 (g+1) = 0 := by
      rw [h2 0 g]; simp [h1]
    rw [h2 1 g,hp]
    simpa using ih

theorem regular : PowerSeries.constantCoeff ℂ (sin 0) ≠ 0 := by
  rw [sin,PowerSeries.constantCoeff_mk,brutoInicial]
  exact one_ne_zero

theorem normalCero : normal 0 = 1 := PowerSeries.mul_inv_cancel _ regular

theorem identidad (h : ℕ) : sin h + dif h = fact h * (sin 0 + dif 0) := by
  have he (j k : ℕ) : PowerSeries.coeff ℂ k (sin j + dif j) =
      (ReinasOperador.marca ReinasMarca.momento j k : ℂ) := by
    rw [map_add,sin,dif,PowerSeries.coeff_mk,PowerSeries.coeff_mk,diferenciaW]
    ring
  apply PowerSeries.ext
  intro g
  rw [he,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ReinasOperador.marcaFormal ReinasMarca.momento ReinasMarca.recurrencia]
  simp only [he,fact,PowerSeries.coeff_mk,Complex.ofReal_sum,Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => ?_
  cases g-i <;> simp [ReinasOperador.marca]

theorem compensada (h : ℕ) : normal h + delta h = fact h * escala := by
  unfold normal delta escala
  rw [← add_mul,identidad,mul_assoc,add_mul,PowerSeries.mul_inv_cancel _ regular]
  rfl

theorem baseFuente (F : Interior.Fuente) :
    origen (Interior.conectada Y F) = PowerSeries.mk (F ∅) * (sin 0)⁻¹ := by
  have h (A : Interior.Fuente) : origen (dos (Interior.bruta Y A)) = PowerSeries.mk (A ∅) := by
    apply PowerSeries.ext
    intro g
    rw [← toma,leeDos,Interior.empieza,PowerSeries.coeff_mk]
  have q := congrArg origen (Interior.factoriza Y F)
  rw [map_mul,h,show origen (dos (ReinasEnlace.General.fondo Y)) = sin 0 from
    h (Interior.axial R)] at q
  rw [← q,mul_assoc,PowerSeries.mul_inv_cancel _ regular,mul_one]

theorem reservaComun (F : Interior.Fuente) {T : Atomos} (hT : cabe (catalogo n D) L T) :
    origen (Interior.fijada Y T F) = PowerSeries.mk (F T) * (sin 0)⁻¹ := by
  rw [Interior.fijada,baseFuente]
  have he : Interior.reserva (catalogo n D) L T F ∅ = F T := by
    funext g
    simp [Interior.reserva,hT]
  rw [he]

theorem sola (F : Interior.Fuente) (e : At) (he : e ∈ activos n D L) :
    origen (anclada Y F e) = PowerSeries.mk (F {e}) * (sin 0)⁻¹ := by
  rw [ancladaActiva Y F e he]
  exact reservaComun Y F (ReinasFibras.Insercion.enJuegos.mp (ReinasFibras.Insercion.uno Y.H he))

theorem dosActivas (F : Interior.Fuente) (e z : At) :
    origen (dosSitios Y F e z) =
      if z ∈ disponibles (catalogo n D) L {e} then PowerSeries.mk (F {z,e}) * (sin 0)⁻¹ else 0 := by
  unfold dosSitios
  split
  · rename_i h
    exact reservaComun Y F (mem_filter.mp h).2.2
  · exact map_zero _

def cuenta (R : Finset ℕ) (e : At) := (e ∩ R).card

def juntos (n : ℕ) (D L : Finset ℕ) (e z : At) :=
  z ∈ disponibles (catalogo n D) L {e}

theorem filasDos {e z : At} (h : juntos n D L e z) (R : Finset ℕ) :
    cuentaFila R {z,e} = cuenta R e + cuenta R z := by
  have hn : z ∉ ({e} : Atomos) := (mem_filter.mp h).2.1
  rw [cuentaFila,sum_insert hn,sum_singleton,add_comm]
  rfl

def brutoPar (T : ℕ → Aux) (n : ℕ) (D L R : Finset ℕ) (e z : At) : Aux :=
  if juntos n D L e z then T (cuenta R e + cuenta R z) else 0

theorem anclaU (e : At) (he : e ∈ activos n D L) :
    origen (anclada Y (Interior.axial R) e) = normal (cuenta R e) := by
  rw [sola Y _ e he,Interior.axial,cuentaFila,sum_singleton]
  rfl

theorem anclaV (e : At) (he : e ∈ activos n D L) :
    origen (anclada Y (Interior.marca R) e) = delta (cuenta R e) := by
  rw [sola Y _ e he,Interior.marca,cuentaFila,sum_singleton]
  rfl

theorem dobleU (e z : At) :
    origen (dosSitios Y (Interior.axial R) e z) = brutoPar normal n D L R e z := by
  rw [dosActivas,brutoPar]
  by_cases h : juntos n D L e z
  · have ht := filasDos h R
    unfold juntos at h ⊢
    simp only [if_pos h,Interior.axial,ht]; rfl
  · unfold juntos at h ⊢
    simp only [if_neg h]

theorem dobleV (e z : At) :
    origen (dosSitios Y (Interior.marca R) e z) = brutoPar delta n D L R e z := by
  rw [dosActivas,brutoPar]
  by_cases h : juntos n D L e z
  · have ht := filasDos h R
    unfold juntos at h ⊢
    simp only [if_pos h,Interior.marca,ht]; rfl
  · unfold juntos at h ⊢
    simp only [if_neg h]

def covU (n : ℕ) (D L R : Finset ℕ) (e z : At) : Aux :=
  brutoPar normal n D L R e z - normal (cuenta R e) * normal (cuenta R z)

def covV (n : ℕ) (D L R : Finset ℕ) (e z : At) : Aux :=
  escala * (brutoPar fact n D L R e z - 1 +
    (normal (cuenta R e)-1)*(normal (cuenta R z)-1) - covU n D L R e z)

theorem evalU (e z : At) (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    origen (ordinaria Y e z) = covU n D L R e z := by
  rw [ReinasC2Conjunto.Pares.ordinaria,conjunta,map_sub,map_mul,anclaU Y e he,anclaU Y z hz,dobleU]
  rfl

theorem evalV (e z : At) (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    origen (marcada Y e z) = covV n D L R e z := by
  have h₀ : origen (dos (selloN Y)) = delta 0 := by
    rw [← Interior.marcada,baseFuente]; rfl
  have h₁ (i : ℕ) (hi : i ≤ 1) : delta i = escala - normal i := by
    have h := compensada i
    rw [factUno hi,one_mul] at h
    exact eq_sub_of_add_eq' h
  have h₂ : brutoPar delta n D L R e z =
      brutoPar fact n D L R e z * escala - brutoPar normal n D L R e z := by
    unfold brutoPar
    split
    · exact eq_sub_of_add_eq' (compensada _)
    · ring
  rw [ReinasC2Conjunto.Pares.doble]
  simp only [map_sub,map_mul,map_ofNat,dobleU,dobleV,anclaU Y e he,anclaV Y e he,
    anclaU Y z hz,anclaV Y z hz,h₀,h₂,h₁ (cuenta R e) (Y.H.ejes e he).2,
    h₁ (cuenta R z) (Y.H.ejes z hz).2,covV,covU]
  unfold escala
  ring

end
end ReinasC2Respuesta.Fuente
