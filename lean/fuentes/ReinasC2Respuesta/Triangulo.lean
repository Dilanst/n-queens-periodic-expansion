import ReinasC2Respuesta.RedDos
import ReinasC2Respuesta.Choques

/-! Un solo orden para cada par de grados a cualquier profundidad de la inserción.
Los dos denominadores se suman sólo fuera de la diagonal. -/
namespace ReinasC2Respuesta.Triangulo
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



def suma (a : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ k ∈ range a, ∑ i ∈ range (a-k), f k i

theorem cambia (a : ℕ) (f : ℕ → ℕ → ℂ) :
    suma a f = suma a (fun k i => f i k) := by
  have h (v : ℕ → ℕ → ℂ) : suma a v =
      ∑ k ∈ range a, ∑ i ∈ range a, if i+k < a then v k i else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [← sum_filter]
    have he : (range a).filter (fun i => i+k < a) = range (a-k) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [he]
  rw [h,h,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [Nat.add_comm k i]

def mitad (a : ℕ) (d : ℕ → ℂ) (f : ℕ → ℕ → ℂ) :=
  ∑ k ∈ range a, ∑ i ∈ (range (a-k)).filter (· ≤ k),
    f k i * (d k + if i = k then 0 else d i)

theorem reduce (a : ℕ) (d : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ i k, f i k = f k i) :
    suma a (fun k i => f k i * d k) = mitad a d f := by
  let g := fun k i => if k < i then f k i * d k else 0
  let h := fun k i => if i ≤ k then f k i * d k else 0
  have hm : suma a (fun k i => f k i * d k) = suma a h + suma a g := by
    simp only [suma,← sum_add_distrib,h,g]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    rcases le_or_gt i k with hi|hi
    · simp [hi,not_lt.mpr hi]
    · simp [hi,not_le.mpr hi]
  rw [hm,cambia a g]
  simp only [suma,mitad,sum_filter,← sum_add_distrib,h,g]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i k with hi|hi|hi
  · simp [hi,hi.le,hi.ne,hf i k,mul_add]
  · subst i; simp
  · simp [not_le.mpr hi,not_lt.mpr hi.le]

def dato (G : At → At → Dos) (H : Red.Doble) (a g k i : ℕ) :=
  Red.proyecta Y k i (fun e z => lee (G e z) (a-k-1-i) g - H e z (a-k-1-i) g)

theorem sim (G : At → At → Dos) (H : Red.Doble)
    (hg : ∀ e ∈ activos n D L, ∀ z ∈ activos n D L, G e z = G z e)
    (hh : Red.Simetrica H) (a g k i : ℕ) :
    dato Y G H a g k i = dato Y G H a g i k := by
  unfold dato Red.proyecta
  rw [sum_comm,show a-k-1-i = a-i-1-k by omega]
  refine sum_congr rfl fun z hz => sum_congr rfl fun e he => ?_
  dsimp only
  rw [hg e he z hz,hh e z,mul_left_comm]

def lectura (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g k i : ℕ) : ℂ :=
  if a-k-1-i = 0 then Choques.precio Y F k i g -
    Red.proyecta Y k i (fun e z => H e z 0 g)
  else dato Y G H a g k i

def resto (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g : ℕ) : ℂ :=
  mitad a (fun k => (((a-k-1:ℕ):ℂ)+1)⁻¹) (lectura Y G F H a g)

theorem frontera (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g : ℕ)
    (hg : ∀ e ∈ activos n D L, ∀ z ∈ activos n D L, G e z = G z e)
    (hh : Red.Simetrica H)
    (hf : ∀ k i, Red.proyecta Y k i (fun e z => lee (G e z) 0 g) =
      Compresion.valor Y F k i g) :
    Red.diferencia Y G H a g = resto Y G F H a g := by
  have he : lectura Y G F H a g = dato Y G H a g := by
    funext k i
    unfold lectura
    split
    · rename_i h
      rw [← Choques.reduce,← hf,dato,h]
      simp only [Red.proyecta,mul_sub,sum_sub_distrib]
    · rfl
  rw [resto,he,← reduce _ _ _ (sim Y G H hg hh a g)]
  simp only [Red.diferencia,suma,dato,div_eq_mul_inv,sum_mul]

theorem comunU (a g : ℕ) (ha : a < ordenInsercion J n) :
    lado Y (ReinasC2Conjunto.Pares.ordinaria Y) (redU Y a g) a g =
      resto Y (ReinasC2Conjunto.Pares.ordinaria Y) Fuente.normal (Red.abanico Y a g) a g := by
  rw [Red.ladoU Y a g ha]
  exact frontera Y _ _ _ a g
    (fun e he z hz => (ReinasC2Conjunto.Pares.simetria Y e z he hz).1)
    (Red.simU Y a g) (fun k i => Compresion.fuenteU Y k i g)

theorem comunV (a g : ℕ) (ha : a < ordenInsercion J n) :
    lado Y (ReinasC2Conjunto.Pares.marcada Y) (redV Y a g) a g =
      resto Y (ReinasC2Conjunto.Pares.marcada Y) Compresion.marcaNormal (Red.testigo Y a g) a g := by
  rw [Red.ladoV Y a g ha]
  exact frontera Y _ _ _ a g
    (fun e he z hz => (ReinasC2Conjunto.Pares.simetria Y e z he hz).2)
    (Red.simV Y a g) (fun k i => Compresion.fuenteV Y k i g)

end
end ReinasC2Respuesta.Triangulo
