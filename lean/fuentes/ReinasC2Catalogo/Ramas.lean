import ReinasC2Respuesta
import ReinasC2Catalogo.Enlace

namespace ReinasC2Catalogo.Sitios
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open Raiz
open ReinasC2Respuesta
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-! Proyección antes de extraer el coeficiente. Los dos átomos elegidos
pueden coincidir. Los índices de posición, en cambio, son diferentes. -/

def uno (k : ℕ) (F : At → Aux) : Aux :=
  ∑ e ∈ activos n D L, PowerSeries.C ℂ (amplitud Y k e) * F e

def dos (k i : ℕ) (F : At → At → Aux) : Aux :=
  uno Y k (fun e => uno Y i (F e))

theorem lectura (k i g : ℕ) (F : At → At → Aux) :
    PowerSeries.coeff ℂ g (dos Y k i F) =
    Red.proyecta Y k i (fun e z => PowerSeries.coeff ℂ g (F e z)) := by
  simp only [dos,uno,Red.proyecta,map_sum,PowerSeries.coeff_C_mul,mul_sum]

theorem sumaUno {ι : Type} (k : ℕ) (T : Finset ι) (F : ι → At → Aux) :
    uno Y k (fun e => ∑ j ∈ T, F j e) = ∑ j ∈ T, uno Y k (F j) := by
  simp only [uno,mul_sum]
  exact sum_comm

theorem sumaDos {ι : Type} (k i : ℕ) (T : Finset ι) (F : ι → At → At → Aux) :
    dos Y k i (fun e z => ∑ j ∈ T, F j e z) = ∑ j ∈ T, dos Y k i (F j) := by
  unfold dos
  rw [← sumaUno Y k T (fun j e => uno Y i (F j e))]
  exact congrArg (uno Y k) (funext fun e => sumaUno Y i T (fun j => F j e))

theorem agrega (k i : ℕ) (F G : At → At → Aux) :
    dos Y k i (fun e z => F e z + G e z) = dos Y k i F + dos Y k i G := by
  simp only [dos,uno,mul_add,sum_add_distrib]

theorem por (k i : ℕ) (F : At → At → Aux) (a : Aux) :
    dos Y k i (fun e z => F e z * a) = dos Y k i F * a := by
  simp only [dos,uno,sum_mul,mul_assoc]

theorem producto (k i : ℕ) (F G : At → Aux) :
    dos Y k i (fun e z => F e * G z) = uno Y k F * uno Y i G := by
  simp only [dos,uno,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
  ring

theorem gira (k i : ℕ) (F : At → At → Aux) :
    dos Y k i (fun e z => F z e) = dos Y i k F := by
  simp only [dos,uno,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n)

def peso (k : ℕ) (a : Fin d.q) : ℂ :=
  let e := cuatro (y a).1 (y a).2
  if e ∈ activos n D L then amplitud Y k e else 0

theorem unico (k : ℕ) (a : Fin d.q) :
    uno Y k (fun e => Red.O (Red.indica d y e a)) = PowerSeries.C ℂ (peso Y d y k a) := by
  let x := cuatro (y a).1 (y a).2
  have h (e : At) : Red.O (Red.indica d y e a) = if e = x then 1 else 0 := by
    by_cases he : e = x <;> simp [Red.indica,show cuatro (y a).1 (y a).2 = x from rfl,he]
  simp only [uno,h,mul_ite,mul_one,mul_zero,sum_ite_eq']
  change _ = PowerSeries.C ℂ (if x ∈ activos n D L then amplitud Y k x else 0)
  split <;> simp

theorem simple (k : ℕ) :
    uno Y k (Red.simple d y) = PowerSeries.C ℂ (∑ a, peso Y d y k a) := by
  unfold Red.simple
  rw [sumaUno Y k univ (fun a e => Red.O (Red.indica d y e a))]
  simp only [unico,map_sum]

def pares (k i : ℕ) : ℂ :=
  ∑ a, peso Y d y k a * ∑ j ∈ univ.erase a, peso Y d y i j

theorem doble (k i : ℕ) :
    dos Y k i (Red.doble d y) = PowerSeries.C ℂ (pares Y d y k i) := by
  unfold Red.doble
  rw [sumaDos Y k i univ (fun a e z => Red.O (Red.indica d y e a) *
      ∑ j ∈ univ.erase a, Red.O (Red.indica d y z j)),pares,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [producto Y k i (fun e => Red.O (Red.indica d y e a))
      (fun z => ∑ j ∈ univ.erase a, Red.O (Red.indica d y z j)),
      sumaUno Y i _ (fun j z => Red.O (Red.indica d y z j))]
  simp only [unico,map_sum,map_mul]

theorem separa (k i : ℕ) :
    pares Y d y k i =
    (∑ a, peso Y d y k a) * (∑ a, peso Y d y i a) -
      ∑ a, peso Y d y k a * peso Y d y i a := by
  rw [eq_sub_iff_add_eq,pares,← sum_add_distrib,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add,sum_erase_add _ _ (mem_univ a)]

end
end ReinasC2Catalogo.Sitios

namespace ReinasC2Catalogo.Directos
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open Raiz
open ReinasC2Respuesta
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

open Sitios

/-- El perfil sin modificación de enlaces no depende de la asignación. -/
def recta (d : Diagrama) : ↥(enlaces d) → Perfil := fun _ => (true,true)

def libresD (d : Diagrama) := (libres (molde (D:=d) 0 (recta d))).card
def marcaD (d : Diagrama) := (marcaIdentidad (molde (D:=d) 0 (recta d))).card

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

def factor (h : Admitida Y d y l m) (v : ↥(enlaces d)) : ℂ :=
  dTorres (soporte n R) (soporte n C) s (izq Y d y l m h v) (der Y d y l m h v)

theorem monomio (h : Admitida Y d y l m) (v : ↥(enlaces d)) :
    Red.enlace0 Y d y l m h (recta d) v =
      PowerSeries.C ℂ (factor Y d y l m h v) * PowerSeries.X := by
  simp only [Red.enlace0,Red.directo,recta,if_true,Ensamble.campoT,map_mul]
  rfl

theorem orden (h : Admitida Y d y l m) :
    (∏ v, Red.enlace0 Y d y l m h (recta d) v) =
    PowerSeries.C ℂ (∏ v, factor Y d y l m h v) *
      PowerSeries.X ^ (enlaces d).card := by
  simp only [monomio,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,map_prod]

theorem directo (h : Admitida Y d y l m) (hq : d.q = 2) (k i : ℕ) :
    dos Y k i (Red.reducido Y d y l m h (recta d)) =
      PowerSeries.C ℂ (pares Y d y k i * ∏ v, factor Y d y l m h v) *
        PowerSeries.X ^ (marcaD d + (enlaces d).card) := by
  let a := (PowerSeries.X : Aux) ^ (marcaD d)
  have hv : Red.reducido Y d y l m h (recta d) =
      fun e z => Red.doble d y e z * a *
        (PowerSeries.C ℂ (∏ v, factor Y d y l m h v) * PowerSeries.X ^ (enlaces d).card) := by
    funext e z
    simp only [Red.reducido,if_pos hq,orden,marcaD,a,Red.O,u,PowerSeries.constantCoeff_C]
  rw [hv,por Y k i (fun e z => Red.doble d y e z * a)
        (PowerSeries.C ℂ (∏ v, factor Y d y l m h v) * PowerSeries.X ^ (enlaces d).card),
      por Y k i (Red.doble d y) a,Sitios.doble]
  simp only [a,map_mul,pow_add]
  ring

/-- El grado libre se cobra en la misma ecuación que la marca.
Se evita una resta en naturales cuando la contribución no es admisible. -/
def altura (d : Diagrama) (g : ℕ) : Prop :=
  g + libresD d = marcaD d + (enlaces d).card

def dosSitios (k i g : ℕ) : ℂ :=
  if altura d g then
    if h : Admitida Y d y l m then
      pares Y d y k i * ∏ v, factor Y d y l m h v
    else 0
  else 0

theorem exacta (hq : d.q = 2) (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => Red.nudo Y d y l m e z g) =
    dosSitios Y d y l m k i g := by
  by_cases h : Admitida Y d y l m
  · have e : (fun e z => Red.nudo Y d y l m e z g) =
        fun e z => PowerSeries.coeff ℂ (g + libresD d) (Red.reducido Y d y l m h (recta d) e z) := by
      funext e z
      rw [Red.unico Y d y l m hq]
      dsimp only
      rw [dif_pos h]
      rfl
    rw [e,← Sitios.lectura Y k i (g + libresD d) (Red.reducido Y d y l m h (recta d)),
        directo Y d y l m h hq,PowerSeries.coeff_C_mul_X_pow,dosSitios,dif_pos h]
    by_cases hx : g + libresD d = marcaD d + (enlaces d).card <;> simp [altura,hx]
  simp [Red.proyecta,Red.nudo,dosSitios,h]

theorem soloGrado (hq : d.q = 2) (k i g g' : ℕ)
    (h₁ : Red.proyecta Y k i (fun e z => Red.nudo Y d y l m e z g) ≠ 0)
    (h₂ : Red.proyecta Y k i (fun e z => Red.nudo Y d y l m e z g') ≠ 0) :
    g = g' := by
  rw [exacta Y d y l m hq,dosSitios] at h₁ h₂
  have a : altura d g := by by_contra hn; exact h₁ (if_neg hn)
  have a' : altura d g' := by by_contra hn; exact h₂ (if_neg hn)
  unfold altura at a a'
  omega

end
end ReinasC2Catalogo.Directos

namespace ReinasC2Catalogo.Ramas
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open Raiz
open ReinasC2Respuesta
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

open Sitios
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

variable (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)

def baseV (S : Finset ↥(enlaces d)) :=
  ∏ j ∈ S, Red.enlace0 Y d y l m h t j

def punta (k : ℕ) (v : ↥(enlaces d)) :=
  Enlace.cortoP Y k (t v) (izq Y d y l m h v) (der Y d y l m h v)

def interno (k i : ℕ) (v : ↥(enlaces d)) :=
  Enlace.largoP Y k i (t v) (izq Y d y l m h v) (der Y d y l m h v)

def simple (k : ℕ) :=
  ∑ v, punta Y d y l m h t k v * baseV Y d y l m h t (univ.erase v)

def igual (k i : ℕ) :=
  ∑ v, interno Y d y l m h t k i v * baseV Y d y l m h t (univ.erase v)

def diferentes (k i : ℕ) :=
  ∑ v, punta Y d y l m h t k v * ∑ j ∈ univ.erase v,
    punta Y d y l m h t i j * baseV Y d y l m h t ((univ.erase v).erase j)

theorem corta (k : ℕ) (v : ↥(enlaces d)) :
    uno Y k (fun e => Red.enlace1 Y d y l m h t e v) = punta Y d y l m h t k v :=
  Enlace.cortaEntrada Y k (t v) (izq Y d y l m h v) (der Y d y l m h v)

theorem larga (k i : ℕ) (v : ↥(enlaces d)) :
    dos Y k i (fun e z => Red.enlace2 Y d y l m h t e z v) = interno Y d y l m h t k i v :=
  Enlace.largaEntrada Y k i (t v) (izq Y d y l m h v) (der Y d y l m h v)

theorem fijo (k : ℕ) (F : At → Aux) (z : Aux) :
    uno Y k (fun e => F e * z) = uno Y k F * z := by
  simp only [uno,sum_mul,mul_assoc]

theorem unoExacto (k : ℕ) : uno Y k (Red.unoEnlace Y d y l m h t) =
    simple Y d y l m h t k := by
  change uno Y k (fun e => ∑ v, Red.enlace1 Y d y l m h t e v *
      baseV Y d y l m h t (univ.erase v)) = _
  unfold simple
  rw [Sitios.sumaUno Y k univ (fun v e =>
    Red.enlace1 Y d y l m h t e v * baseV Y d y l m h t (univ.erase v))]
  exact sum_congr rfl fun v _ => by rw [Ramas.fijo Y k (fun e => Red.enlace1 Y d y l m h t e v),Ramas.corta]

theorem dosExacto (k i : ℕ) :
    dos Y k i (Red.dosEnlaces Y d y l m h t) =
      igual Y d y l m h t k i + diferentes Y d y l m h t k i := by
  let U := Red.enlace1 Y d y l m h t
  let B := baseV Y d y l m h t
  let F := fun v e z => Red.enlace2 Y d y l m h t e z v * B (univ.erase v)
  let G := fun v z => ∑ j ∈ univ.erase v, U z j * B ((univ.erase v).erase j)
  change dos Y k i (fun e z => ∑ v, (F v e z + U e v * G v z)) = _
  rw [Sitios.sumaDos Y k i univ (fun v e z => F v e z + U e v * G v z),igual,diferentes,
    ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Sitios.agrega Y k i (F v) (fun e z => U e v * G v z),
    Sitios.producto Y k i (fun e => U e v) (G v)]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (Sitios.por Y k i (fun e z => Red.enlace2 Y d y l m h t e z v)
      (B (univ.erase v))).trans (congrArg (· * B (univ.erase v)) (larga Y d y l m h t k i v))
  refine congrArg₂ (· * ·) (corta Y d y l m h t k v) ?_
  refine (Sitios.sumaUno Y i (univ.erase v) (fun j z =>
    U z j * B ((univ.erase v).erase j))).trans (sum_congr rfl fun j _ => ?_)
  exact (fijo Y i (fun e => U e j) _).trans
    (congrArg (· * B ((univ.erase v).erase j)) (corta Y d y l m h t i j))

theorem puntaNula (k : ℕ) {v : ↥(enlaces d)} (hv : v ∉ Red.otros d t) :
    punta Y d y l m h t k v = 0 := by
  have ht : t v = (true,true) := by simpa [Red.otros] using hv
  simp [punta,ht,Enlace.sinCorto]

theorem simpleCero (k : ℕ) (hc : (Red.otros d t).card ≠ 1) :
    simple Y d y l m h t k = 0 := by
  refine sum_eq_zero fun v _ => ?_
  by_cases hv : v ∈ Red.otros d t
  · have hp := card_pos.mpr (show (Red.otros d t).Nonempty from ⟨v,hv⟩)
    have hz := Red.productoNulo Y d y l m h t (univ.erase v) (by
      rw [compl_erase,compl_univ]; change 1 < _; omega)
    rw [baseV,hz,mul_zero]
  rw [puntaNula Y d y l m h t k hv,zero_mul]

theorem igualCero (k i : ℕ) (hc : 1 < (Red.otros d t).card) :
    igual Y d y l m h t k i = 0 := by
  refine sum_eq_zero fun v _ => ?_
  have hz := Red.productoNulo Y d y l m h t (univ.erase v) (by
    rw [compl_erase,compl_univ]; exact hc)
  rw [baseV,hz,mul_zero]

theorem diferentesCero (k i : ℕ) (hc : (Red.otros d t).card ≠ 2) :
    diferentes Y d y l m h t k i = 0 := by
  refine sum_eq_zero fun v _ => ?_
  by_cases hv : v ∈ Red.otros d t
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => ?_)
    by_cases hj' : j ∈ Red.otros d t
    · have hn := (mem_erase.mp hj).1
      have hp : 2 ≤ (Red.otros d t).card := by
        have hh : insert j ({v} : Finset ↥(enlaces d)) ⊆ Red.otros d t :=
          insert_subset hj' (singleton_subset_iff.mpr hv)
        have hx := card_le_card hh
        rw [card_pair hn] at hx
        exact hx
      have hz := Red.productoNulo Y d y l m h t ((univ.erase v).erase j) (by
        rw [compl_erase,compl_erase,compl_univ]
        have hx := card_insert_le j ({v} : Finset ↥(enlaces d))
        rw [card_singleton] at hx
        exact lt_of_le_of_lt hx (by omega))
      rw [baseV,hz,mul_zero]
    rw [puntaNula Y d y l m h t i hj',zero_mul]
  rw [puntaNula Y d y l m h t k hv,zero_mul]

def marca := (Red.O u) ^ (marcaIdentidad (molde (D:=d) 0 t)).card

def sitio (k : ℕ) := PowerSeries.C ℂ (∑ a, Sitios.peso Y d y k a)

/-- Con un sitio sólo cabe una excepción. Con cero sitios, dos excepciones
requieren dos enlaces distintos. Los perfiles restantes usan un único enlace. -/
def contrae (k i : ℕ) : Aux :=
  if d.q = 1 then
    if (Red.otros d t).card = 1 then
      sitio Y d y k * marca d t * simple Y d y l m h t i +
      sitio Y d y i * marca d t * simple Y d y l m h t k
    else 0
  else if d.q = 0 then
    (if (Red.otros d t).card ≤ 1 then igual Y d y l m h t k i
      else diferentes Y d y l m h t k i) * marca d t
  else 0

theorem mixto (k i : ℕ) :
    dos Y k i (fun e z => Red.simple d y e * marca d t * Red.unoEnlace Y d y l m h t z) =
    sitio Y d y k * marca d t * simple Y d y l m h t i := by
  rw [Sitios.producto Y k i (fun e => Red.simple d y e * marca d t)
        (Red.unoEnlace Y d y l m h t),
    fijo Y k (Red.simple d y),Sitios.simple,unoExacto]
  rfl

theorem proyecta (k i : ℕ) (hq : d.q ≠ 2) :
    dos Y k i (Red.reducido Y d y l m h t) = contrae Y d y l m h t k i := by
  by_cases hq' : d.q = 1
  · let F : At → At → Aux :=
      fun e z => Red.simple d y e * marca d t * Red.unoEnlace Y d y l m h t z
    have eq : Red.reducido Y d y l m h t = fun e z => F e z + F z e := by
      funext e z
      simp only [Red.reducido,if_neg hq,if_pos hq',F,marca]
    rw [eq,Sitios.agrega Y k i F (fun e z => F z e),Sitios.gira Y k i F,contrae,if_pos hq']
    unfold F
    rw [mixto,mixto]
    split
    · rfl
    next hc => rw [simpleCero Y d y l m h t k hc,simpleCero Y d y l m h t i hc,
      mul_zero,mul_zero,add_zero]
  by_cases hz : d.q = 0
  · have eq : Red.reducido Y d y l m h t =
        fun e z => Red.dosEnlaces Y d y l m h t e z * marca d t := by
      funext e z
      simp only [Red.reducido,if_neg hq,if_neg hq',if_pos hz,marca]
      exact mul_comm _ _
    rw [eq,Sitios.por Y k i (Red.dosEnlaces Y d y l m h t),dosExacto,contrae,if_neg hq',if_pos hz]
    split
    next hc => rw [diferentesCero Y d y l m h t k i (by omega),add_zero]
    next hc => rw [igualCero Y d y l m h t k i (by omega),zero_add]
  simp [Red.reducido,hq,hq',hz,Sitios.dos,Sitios.uno,contrae]

def lecturaNudo (k i g : ℕ) : ℂ :=
  if d.q = 2 then Directos.dosSitios Y d y l m k i g else
  if ha : Admitida Y d y l m then
    ∑ t : ↥(enlaces d) → Perfil with d.q + (Red.otros d t).card ≤ 2,
      PowerSeries.coeff ℂ (g+(libres (molde (D:=d) 0 t)).card)
        (contrae Y d y l m ha t k i)
  else 0

theorem proyectaSuma {ι : Type} (k i : ℕ) (T : Finset ι) (F : ι → At → At → ℂ) :
    Red.proyecta Y k i (fun e z => ∑ j ∈ T, F j e z) =
      ∑ j ∈ T, Red.proyecta Y k i (F j) := by
  simp only [Red.proyecta,mul_sum]
  rw [sum_comm (s:=T)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem completo (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => Red.nudo Y d y l m e z g) =
    lecturaNudo Y d y l m k i g := by
  by_cases hq : d.q = 2
  · rw [lecturaNudo,if_pos hq,Directos.exacta Y d y l m hq]
  by_cases ha : Admitida Y d y l m
  · let A := fun t e z => PowerSeries.coeff ℂ (g+(libres (molde (D:=d) 0 t)).card)
        (Red.reducido Y d y l m ha t e z)
    let S := univ.filter (fun t : ↥(enlaces d) → Perfil => d.q + (Red.otros d t).card ≤ 2)
    have he : (fun e z => Red.nudo Y d y l m e z g) =
        fun e z => ∑ t ∈ S, A t e z := by
      funext e z
      rw [Red.recorta,dif_pos ha]
    rw [he,proyectaSuma Y k i S A,lecturaNudo,if_neg hq,dif_pos ha]
    refine sum_congr rfl fun t _ => ?_
    let z := g+(libres (molde (D:=d) 0 t)).card
    exact (Sitios.lectura Y k i z (Red.reducido Y d y l m ha t)).symm.trans
      (congrArg (PowerSeries.coeff ℂ z) (proyecta Y d y l m ha t k i hq))
  simp [Red.proyecta,Red.nudo,ha,lecturaNudo,hq]

theorem escala (k i : ℕ) (c : ℂ) (f : At → At → ℂ) :
    Red.proyecta Y k i (fun e z => c * f e z) =
      c * Red.proyecta Y k i f := by
  simp only [Red.proyecta,mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
  ring

def red (k i g : ℕ) : ℂ :=
  let T := (Balance.motor Y).T
  pesoDiagrama Y d * ∑ y : Fin d.q → Fin n × Fin n with Vivas d y D L,
    ∑ a ∈ nudosEn T d, ∑ j ∈ d.lineasMarca T with Coinciden T d y a j,
      lecturaNudo Y d y a j k i g

theorem redExacta (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => Red.grafo Y d e z g) = red Y d k i g := by
  let T := (Balance.motor Y).T
  let I := fun y a => (d.lineasMarca T).filter (fun j => Coinciden T d y a j)
  let F := fun y a j e z => Red.nudo Y d y a j e z g
  let G := fun y a e z => ∑ j ∈ I y a, F y a j e z
  let H := fun y e z => ∑ a ∈ nudosEn T d, G y a e z
  let V := univ.filter (fun y : Fin d.q → Fin n × Fin n => Vivas d y D L)
  unfold red
  dsimp only
  refine (escala Y k i (pesoDiagrama Y d) (fun e z => ∑ y ∈ V, H y e z)).trans ?_
  refine congrArg (pesoDiagrama Y d * ·) ((proyectaSuma Y k i V H).trans ?_)
  refine sum_congr rfl fun w _ => (proyectaSuma Y k i (nudosEn T d) (G w)).trans ?_
  refine sum_congr rfl fun a _ => (proyectaSuma Y k i (I w a) (F w a)).trans ?_
  exact sum_congr rfl fun j _ => completo Y d w a j k i g

def suma (A : ℕ → Finset Diagrama) (N k i g : ℕ) : ℂ :=
  (s:ℂ)^g * ∑ j ∈ range N, ∑ d ∈ A j with d.q ≤ 2, red Y d k i g

set_option maxHeartbeats 250000

theorem grupoBruto (T : Finset Diagrama) (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => ∑ r ∈ T, Red.grafo Y r e z g) =
    ∑ r ∈ T, red Y r k i g :=
  (proyectaSuma Y k i T (fun r e z => Red.grafo Y r e z g)).trans
    (sum_congr rfl fun a _ => redExacta Y a k i g)

theorem despliega (A : Finset Diagrama) (g : ℕ) :
    (fun e z => Red.parte Y A e z g) =
    (fun e z => ∑ r ∈ A with r.q ≤ 2, Red.grafo Y r e z g) := by
  funext e z
  rfl

theorem unGrupo (A : Finset Diagrama) (k i g : ℕ) :
    Red.proyecta Y k i (fun e z => Red.parte Y A e z g) =
    ∑ d ∈ A with d.q ≤ 2, red Y d k i g :=
  (congrArg (Red.proyecta Y k i) (despliega Y A g)).trans
    (grupoBruto Y (A.filter fun d => d.q ≤ 2) k i g)

theorem catalogo (A : ℕ → Finset Diagrama) (N k i g : ℕ) :
    Red.proyecta Y k i (fun e z => (s:ℂ)^g * ∑ j ∈ range N, Red.parte Y (A j) e z g) =
    suma Y A N k i g :=
  (escala Y k i ((s:ℂ)^g) (fun e z => ∑ j ∈ range N, Red.parte Y (A j) e z g)).trans
    (congrArg (fun x : ℂ => (s:ℂ)^g * x)
      ((proyectaSuma Y k i (range N) (fun j e z => Red.parte Y (A j) e z g)).trans
        (sum_congr rfl fun j _ => unGrupo Y (A j) k i g)))

def ordinaria (g : ℕ) :=
  suma Y (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose) (1+1+3*g+1) 0 0 g

def marcada (g : ℕ) :=
  suma Y (fun j => (sumasFinitas (j+1) (Balance.motor Y).T).2.choose) (1+1+3*g) 0 0 g

theorem ordinariaExacta (g : ℕ) : Cotejo.plana Y g = ordinaria Y g :=
  catalogo Y (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose) (1+1+3*g+1) 0 0 g

theorem marcadaExacta (g : ℕ) : Primeras.conMarca Y g = marcada Y g :=
  catalogo Y (fun j => (sumasFinitas (j+1) (Balance.motor Y).T).2.choose) (1+1+3*g) 0 0 g

def serie : Aux := PowerSeries.mk fun g => if 2 ≤ g then ordinaria Y g else Cotejo.valor Y g

def inicial (G : ℕ) : Prop :=
  (∀ g ≤ G, 2 ≤ g → Cotejo.valor Y g = ordinaria Y g) ∧
  (∀ g ≤ G, 2 ≤ g →
    marcada Y g + PowerSeries.coeff ℂ g (Fuente.escala * serie Y) =
    PowerSeries.coeff ℂ g (Fuente.escala * (PowerSeries.C ℂ (Cotejo.dobles Y 0 0) -
     PowerSeries.C ℂ (Cotejo.repetidas Y 0 0 - Cotejo.dobles Y 0 0) * (Fuente.fact 2 - 1))))

theorem identifica (G : ℕ) : Cotejo.primera Y G ↔ inicial Y G := by
  simp only [Cotejo.primera,inicial,Cotejo.conserva,serie,ordinariaExacta,marcadaExacta]

end
end ReinasC2Catalogo.Ramas
