import ReinasEtiquetas.Precio
import ReinasEtiquetas.Comun

/-! Los dos multiconjuntos que bastan para verificar la constante universal.
Cada elemento conserva el denominador y el signo de su diagrama. -/
namespace ReinasEtiquetas.Inventario
open ReinasCoste ReinasFisica Finset ReinasExtraccion ReinasCorrespondencia
open ReinasRecorte ReinasEmpareja ReinasEmpareja.DosSitios ReinasComponentes
open ReinasNexos ReinasInserta ReinasDiscos ReinasFibras.Insercion ReinasMetas.Exterior
open ReinasRefina ReinasRamas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2800

def pesos {ι : Type} (I : Finset ι) (w : ι → ℂ) : Multiset ℂ :=
  (I.filter (fun x => w x ≠ 0)).val.map w

theorem suma {ι : Type} (I : Finset ι) (w : ι → ℂ) :
    (pesos I w).sum = ∑ i ∈ I, w i := by
  exact Finset.sum_filter_ne_zero (f := w) I

def uno := pesos
  ((UnSitio.lista Ordinarios.referencia).sigma (α:=fun _ => Puerto) UnSitio.permitidos)
  (fun x => Ejes.importe x.1 x.2)

def dos := pesos (Ordinarios.lista Ordinarios.referencia) Siete.peso

theorem sumaUno : uno.sum = Ejes.constante := by
  rw [uno,suma,sum_sigma]
  rfl

theorem sumaDos : dos.sum = Ordinarios.constante := by
  rw [dos,suma]
  rfl

theorem balance : Fila.coef = (uno + dos).sum := by
  rw [Multiset.sum_add,sumaUno,sumaDos,Fila.coef]


def modeloUno : Multiset ℂ :=
  Multiset.replicate 18 (-3/16 : ℂ) +
  Multiset.replicate 18 (1/16 : ℂ) +
  Multiset.replicate 18 (1/4 : ℂ) +
  Multiset.replicate 24 (-1/12 : ℂ) +
  Multiset.replicate 1 (-1/4 : ℂ)

def modeloDos : Multiset ℂ :=
  Multiset.replicate 72 (-3/32 : ℂ) +
  Multiset.replicate 36 (3/32 : ℂ) +
  Multiset.replicate 24 (1/24 : ℂ) +
  Multiset.replicate 72 (-1/144 : ℂ) +
  Multiset.replicate 144 (1/144 : ℂ) +
  Multiset.replicate 12 (-1/32 : ℂ) +
  Multiset.replicate 72 (-1/64 : ℂ) +
  Multiset.replicate 216 (-1/192 : ℂ) +
  Multiset.replicate 72 (1/192 : ℂ) +
  Multiset.replicate 216 (1/64 : ℂ) +
  Multiset.replicate 14 (-1/8 : ℂ) +
  Multiset.replicate 2 (-3/8 : ℂ) +
  Multiset.replicate 6 (3/8 : ℂ)

theorem cuentas : modeloUno.sum = 0 ∧ modeloDos.sum = -1 := by
  simp only [modeloUno,modeloDos,Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul]
  norm_num

theorem certificar (hu : uno = modeloUno) (hd : dos = modeloDos) : Fila.coef = -1 := by
  rw [balance,Multiset.sum_add,hu,hd,cuentas.1,cuentas.2,zero_add]

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

include Y in
theorem porAtomo (hu : uno = modeloUno) (hd : dos = modeloDos)
    {a e : Finset ℕ} (ha : a ∈ fibrasFila (catalogo n D) L)
    (he : e ∈ fibrasFila (catalogo n D) L) :
    UnSitio.contacto n s L R C a (a ∩ e) +
    (if (a ∩ e).card = 4 then Ordinarios.constante else 0) =
    Peso.localPar R C (a ∩ e) := by
  rw [Fila.dosAtomos Y ha he,certificar hu hd,neg_neg,one_mul]

theorem paso (hu : uno = modeloUno) (hd : dos = modeloDos) (hn : 2 ≤ ordenInsercion J n) :
    ReinasFisica.Cierre.contactosDos Y ↔ Fila.marca Y :=
  Fila.soloMarca Y hn (certificar hu hd)

end
end ReinasEtiquetas.Inventario
