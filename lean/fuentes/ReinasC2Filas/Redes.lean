import ReinasC2Articulo

/-! Artículo 6, A1b. Se asigna el grado antes de sumar las aperturas.
Una vez fijados los perfiles quedan a lo sumo dos grados consecutivos.
La potencia de la marca y el descuento de los nudos libres se leen
en el mismo molde que en la expansión de la biblioteca. -/
namespace ReinasC2Filas.Redes
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasCierreDos.Productos (molde u)
open ReinasC2Paso.Ensamble (Perfil Vivas Admitida izq der Coinciden nudosEn pesoDiagrama)
open ReinasC2Respuesta ReinasC2Catalogo
open ReinasC2Respuesta.Red (Ind)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def mon (x : ℂ) (g : ℕ) : Aux := PowerSeries.C ℂ x * PowerSeries.X^g

theorem monPor (x y : ℂ) (g a : ℕ) :
    mon x g * mon y a = mon (x*y) (g+a) := by
  simp only [mon,map_mul,pow_add]
  ring

theorem monMas (x y : ℂ) (g : ℕ) : mon x g + mon y g = mon (x+y) g := by
  rw [mon,mon,mon,map_add,add_mul]

theorem monSuma {ι : Type} (T : Finset ι) (f : ι → ℂ) (g : ℕ) :
    (∑ i ∈ T, mon (f i) g) = mon (∑ i ∈ T, f i) g := by
  simp only [mon,map_sum,sum_mul]

theorem monProd {ι : Type} (T : Finset ι) (f : ι → ℂ) (g : ι → ℕ) :
    (∏ i ∈ T, mon (f i) (g i)) = mon (∏ i ∈ T, f i) (∑ i ∈ T, g i) := by
  simp only [mon,prod_mul_distrib,map_prod,prod_pow_eq_pow_sum]

theorem extrae (x : ℂ) (g a : ℕ) :
    PowerSeries.coeff ℂ g (mon x a) = if g = a then x else 0 := by
  rw [mon,PowerSeries.coeff_C_mul_X_pow]

/-- El perfil vacío de campo no suma grado en los extremos. En el perfil
directo la potencia inicial es la del propio enlace de torres. -/
def grado (t : Perfil) : ℕ := if t = (false,false) then 0 else 1

def corta (k : ℕ) (t : Perfil) (v z : Ind n L) : ℂ :=
  match t with
  | (false,false) => Enlace.bloque Y k v z
  | (false,true) => Enlace.vacante Y k v * Enlace.axial n L R C z / (2*(s:ℂ))
  | (true,false) => Enlace.vacante Y k z * Enlace.axial n L R C v / (2*(s:ℂ))
  | (true,true) => 0

def larga (k i : ℕ) (t : Perfil) (v z : Ind n L) : ℂ :=
  match t with
  | (false,false) => -Enlace.par Y k i v z
  | (false,true) => (Enlace.par Y k i * Red.campo n s L R C) v z
  | (true,false) => (Red.campo n s L R C * Enlace.par Y k i) v z
  | (true,true) => 0

def adicional (k i : ℕ) (t : Perfil) (v z : Ind n L) : ℂ :=
  match t with
  | (false,false) => Enlace.vacante Y k v * Enlace.vacante Y i z / (s:ℂ) +
                     Enlace.vacante Y i v * Enlace.vacante Y k z / (s:ℂ)
  | (true,true) => -(Cotejo.repetidas Y k i *
       (Enlace.axial n L R C v * Enlace.axial n L R C z / (2*(s:ℂ)^2)))
  | _ => 0

theorem cortaExacta (k : ℕ) (t : Perfil) (v z : Ind n L) :
    Enlace.cortoP Y k t v z = mon (corta Y k t v z) (grado t) := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b
  · rw [Enlace.sinExtremos]
    simp [mon,grado,corta]
  · simpa [corta,mon,grado] using Enlace.mixtoD Y k v z
  · simpa [corta,mon,grado] using Enlace.mixtoI Y k v z
  · simp [corta,mon,grado,Enlace.sinCorto]

theorem largaExacta (k i : ℕ) (t : Perfil) (v z : Ind n L) :
    Enlace.largoP Y k i t v z =
      mon (larga Y k i t v z) (grado t) +
      mon (adicional Y k i t v z) (grado t+1) := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b
  · rw [Enlace.largoLibre,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
    simp only [Enlace.levanta,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.add_apply,Enlace.centro]
    simp [mon,grado,larga,adicional,mul_comm]
  · rw [Enlace.largoD,Matrix.smul_apply,smul_eq_mul]
    simp [mon,grado,larga,adicional,mul_comm,Enlace.levanta]
  · rw [Enlace.largoI,Matrix.smul_apply,smul_eq_mul]
    simp [mon,grado,larga,adicional,mul_comm,Enlace.levanta]
  · rw [Enlace.largoAxial,Choques.vacantes]
    simp [mon,grado,larga,adicional,Cotejo.repetidas]

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)
variable (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)

def cuenta (S : Finset ↥(enlaces d)) : ℕ := ∑ v ∈ S, grado (t v)

def recto (v : ↥(enlaces d)) : ℂ :=
  if t v = (true,true) then Directos.factor Y d y l m h v else 0

def fondo (S : Finset ↥(enlaces d)) : ℂ := ∏ v ∈ S, recto Y d y l m h t v

theorem directo (v : ↥(enlaces d)) :
    Red.enlace0 Y d y l m h t v = mon (recto Y d y l m h t v) (grado (t v)) := by
  by_cases hv : t v = (true,true)
  · have he : Red.enlace0 Y d y l m h t v =
        Red.enlace0 Y d y l m h (Directos.recta d) v := by
      rw [Red.enlace0,Red.enlace0,hv]
      rfl
    rw [he,Directos.monomio]
    simp [mon,grado,recto,hv]
  simp [Red.enlace0,Red.directo,hv,mon,recto]

theorem baseExacta (S : Finset ↥(enlaces d)) :
    Ramas.baseV Y d y l m h t S = mon (fondo Y d y l m h t S) (cuenta d t S) := by
  simp only [Ramas.baseV,directo,monProd,fondo,cuenta]

def breve (k : ℕ) (v : ↥(enlaces d)) := corta Y k (t v)
  (izq Y d y l m h v) (der Y d y l m h v)

def doble (k i : ℕ) (v : ↥(enlaces d)) := larga Y k i (t v)
  (izq Y d y l m h v) (der Y d y l m h v)

def extra (k i : ℕ) (v : ↥(enlaces d)) := adicional Y k i (t v)
  (izq Y d y l m h v) (der Y d y l m h v)

def inserta (S : Finset ↥(enlaces d)) (f : ↥(enlaces d) → ℂ) :=
  ∑ v ∈ S, f v * fondo Y d y l m h t (S.erase v)

theorem borra (S : Finset ↥(enlaces d)) (v : ↥(enlaces d)) (hv : v ∈ S) :
    grado (t v) + cuenta d t (S.erase v) = cuenta d t S := by
  exact add_sum_erase S (fun j => grado (t j)) hv

theorem una (S : Finset ↥(enlaces d)) (k : ℕ) :
    (∑ v ∈ S, Ramas.punta Y d y l m h t k v * Ramas.baseV Y d y l m h t (S.erase v)) =
      mon (inserta Y d y l m h t S (breve Y d y l m h t k)) (cuenta d t S) := by
  rw [inserta,← monSuma]
  refine sum_congr rfl fun v hv => ?_
  rw [Ramas.punta,cortaExacta,baseExacta,monPor,borra d t S v hv]
  rfl

theorem dosMismo (k i : ℕ) :
    Ramas.igual Y d y l m h t k i =
      mon (inserta Y d y l m h t univ (doble Y d y l m h t k i)) (cuenta d t univ) +
      mon (inserta Y d y l m h t univ (extra Y d y l m h t k i)) (cuenta d t univ+1) := by
  rw [Ramas.igual,inserta,inserta,← monSuma,← monSuma,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [Ramas.interno, largaExacta, baseExacta, add_mul,monPor,monPor,
    show grado (t v)+1+cuenta d t (univ.erase v) = cuenta d t univ+1 by
      have := borra d t univ v hv
      omega,borra d t univ v hv]
  rfl

def cruzados (k i : ℕ) :=
  ∑ v, breve Y d y l m h t k v *
    inserta Y d y l m h t (univ.erase v) (breve Y d y l m h t i)

theorem dosDistintos (k i : ℕ) :
    Ramas.diferentes Y d y l m h t k i =
      mon (cruzados Y d y l m h t k i) (cuenta d t univ) := by
  rw [Ramas.diferentes,cruzados,← monSuma]
  refine sum_congr rfl fun v hv => ?_
  rw [una,Ramas.punta,cortaExacta,monPor,borra d t univ v hv]
  rfl


def marca (t : ↥(enlaces d) → Perfil) := (marcaIdentidad (molde (D:=d) 0 t)).card
def libresT (t : ↥(enlaces d) → Perfil) := (libres (molde (D:=d) 0 t)).card
def altura := cuenta d t univ + marca d t

theorem marcaExacta : Ramas.marca d t = mon 1 (marca d t) := by
  simp [Ramas.marca,marca,Red.O,u,mon]

def mixto (k i : ℕ) :=
  (∑ a, Sitios.peso Y d y k a) * inserta Y d y l m h t univ (breve Y d y l m h t i)

def peso (k i : ℕ) : ℂ :=
  if d.q = 1 then
    if (Red.otros d t).card = 1 then
      mixto Y d y l m h t k i + mixto Y d y l m h t i k
    else 0
  else if d.q = 0 then
    if (Red.otros d t).card ≤ 1 then
      inserta Y d y l m h t univ (doble Y d y l m h t k i)
    else cruzados Y d y l m h t k i
  else 0

def pesoMas (k i : ℕ) : ℂ :=
  if d.q = 0 ∧ (Red.otros d t).card ≤ 1 then
    inserta Y d y l m h t univ (extra Y d y l m h t k i)
  else 0

theorem mixtaExacta (k i : ℕ) :
    Ramas.sitio Y d y k * Ramas.marca d t * Ramas.simple Y d y l m h t i =
      mon (mixto Y d y l m h t k i) (altura d t) := by
  have e : Ramas.sitio Y d y k = mon (∑ a, Sitios.peso Y d y k a) 0 := by
    simp [Ramas.sitio,mon]
  rw [e,marcaExacta,Ramas.simple,una,monPor,monPor,zero_add,mul_one,
    Nat.add_comm (marca d t)]
  rfl

theorem monCero (g : ℕ) : mon 0 g = 0 := by simp [mon]

/-- Los dos grados se asignan antes de desplazar por los nudos libres. -/
theorem contraeExacto (k i : ℕ) :
    Ramas.contrae Y d y l m h t k i =
      mon (peso Y d y l m h t k i) (altura d t) +
      mon (pesoMas Y d y l m h t k i) (altura d t+1) := by
  by_cases hq : d.q = 1
  · by_cases ho : (Red.otros d t).card = 1
    · simp only [Ramas.contrae,if_pos hq,if_pos ho,mixtaExacta,monMas,peso,pesoMas,
        show d.q ≠ 0 by omega,false_and,if_false,monCero,add_zero]
    simp [Ramas.contrae,hq,ho,peso,pesoMas,monCero]
  by_cases hz : d.q = 0
  · by_cases ho : (Red.otros d t).card ≤ 1
    · rw [Ramas.contrae,if_neg hq,if_pos hz,if_pos ho,dosMismo,marcaExacta,
        add_mul,monPor,monPor,mul_one,mul_one,peso,if_neg hq,if_pos hz,if_pos ho,
        pesoMas,if_pos ⟨hz,ho⟩,altura]
      rw [show cuenta d t univ+1+marca d t = cuenta d t univ+marca d t+1 by omega]
    simp [Ramas.contrae,hq,hz,ho,dosDistintos,peso,pesoMas,marcaExacta,monPor,altura,monCero]
  simp [Ramas.contrae,hq,hz,peso,pesoMas,monCero]

/-- Sólo la doble elección sobre el mismo enlace puede pagar una
potencia extra, y nunca si uno de los perfiles es mixto. -/
theorem mixtoSinExtra (k i : ℕ) (v : ↥(enlaces d)) (hv : (t v).1 ≠ (t v).2) :
    pesoMas Y d y l m h t k i = 0 := by
  rw [pesoMas]
  split
  · refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = v
    · subst j
      have hx : extra Y d y l m h t k i v = 0 := by
        unfold extra
        generalize he : t v = x at *
        rcases x with ⟨a,b⟩
        cases a <;> cases b <;> simp_all only [ne_eq,not_true_eq_false,adicional]
      rw [hx,zero_mul]
    have hne : t v ≠ (true,true) := by intro hx; rw [hx] at hv; exact hv rfl
    have hf : fondo Y d y l m h t (univ.erase j) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ v⟩) (by rw [recto,if_neg hne])
    rw [hf,mul_zero]
  · rfl

theorem leeContrae (k i g : ℕ) :
    PowerSeries.coeff ℂ (g+libresT d t) (Ramas.contrae Y d y l m h t k i) =
      (if g+libresT d t = altura d t then peso Y d y l m h t k i else 0) +
      (if g+libresT d t = altura d t+1 then pesoMas Y d y l m h t k i else 0) := by
  rw [contraeExacto,map_add,extrae,extrae]

theorem unico (he : (Red.otros d t).card = 0) : t = Directos.recta d := by
  funext v
  by_contra hv
  have e : v ∈ Red.otros d t := mem_filter.mpr ⟨mem_univ _,hv⟩
  rw [card_eq_zero.mp he] at e
  simp at e

/-- A la altura inicial se necesita un cambio de perfil. En particular,
el vacío directo sólo contribuye a la altura siguiente. -/
theorem sinCambio (k i : ℕ) (he : (Red.otros d t).card = 0) :
    peso Y d y l m h t k i = 0 := by
  have ht (v : ↥(enlaces d)) : t v = (true,true) := congrFun (unico d t he) v
  have hz (v : ↥(enlaces d)) : doble Y d y l m h t k i v = 0 := by
    rw [doble,ht]
    rfl
  simp [peso,he,inserta,hz]

def perfiles : Finset (↥(enlaces d) → Perfil) :=
  univ.filter fun z => d.q + (Red.otros d z).card ≤ 2

def inicial (g : ℕ) : Prop :=
  g + libresT d t = altura d t ∧ 0 < (Red.otros d t).card

def siguiente (g : ℕ) : Prop :=
  g + libresT d t = altura d t + 1 ∧ d.q = 0 ∧
    (Red.otros d t).card ≤ 1 ∧ ∀ v, (t v).1 = (t v).2

theorem seleccion (k i g : ℕ) :
    PowerSeries.coeff ℂ (g+libresT d t) (Ramas.contrae Y d y l m h t k i) =
      (if inicial d t g then peso Y d y l m h t k i else 0) +
      (if siguiente d t g then pesoMas Y d y l m h t k i else 0) := by
  rw [leeContrae,inicial,siguiente]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hp : 0 < (Red.otros d t).card
    · simp [hp]
    simp [hp,sinCambio Y d y l m h t k i (by omega)]
  by_cases hm : ∀ v, (t v).1 = (t v).2
  · by_cases hq : d.q = 0 <;> by_cases he : (Red.otros d t).card ≤ 1 <;>
      simp [pesoMas,hm,hq,he]
  push_neg at hm
  obtain ⟨v,hv⟩ := hm
  simp [mixtoSinExtra Y d y l m h t k i v hv]

/-- Al fijar los perfiles sólo quedan los factores de los enlaces
no alterados y el peso de cada enlace alterado. -/
def producto (S : Finset ↥(enlaces d)) (f : ↥(enlaces d) → ℂ) : ℂ :=
  ∏ v ∈ S, if t v = (true,true) then Directos.factor Y d y l m h v else f v

theorem productoBorra (S : Finset ↥(enlaces d)) (v : ↥(enlaces d)) (hv : v ∈ S)
    (hu : t v ≠ (true,true)) (f : ↥(enlaces d) → ℂ) :
    f v * producto Y d y l m h t (S.erase v) f = producto Y d y l m h t S f := by
  have he := mul_prod_erase S
    (fun j => if t j = (true,true) then Directos.factor Y d y l m h j else f j) hv
  simpa only [producto,if_neg hu] using he

def cambios (S : Finset ↥(enlaces d)) := S.filter fun j => t j ≠ (true,true)

theorem insertaUno (S : Finset ↥(enlaces d)) (f : ↥(enlaces d) → ℂ)
    (h1 : (cambios d t S).card = 1) :
    inserta Y d y l m h t S f = producto Y d y l m h t S f := by
  obtain ⟨v,hv⟩ := card_eq_one.mp h1
  have hve : v ∈ S ∧ t v ≠ (true,true) := mem_filter.mp
    (show v ∈ cambios d t S by rw [hv]; exact mem_singleton_self _)
  rw [inserta,sum_eq_single_of_mem v hve.1]
  · rw [← productoBorra Y d y l m h t S v hve.1 hve.2 f]
    refine congrArg (f v * ·) ?_
    unfold fondo producto
    refine prod_congr rfl fun j hj => ?_
    have hj' : t j = (true,true) := by
      by_contra hn
      have e : j ∈ cambios d t S := mem_filter.mpr ⟨(mem_erase.mp hj).2,hn⟩
      rw [hv,mem_singleton] at e
      exact (mem_erase.mp hj).1 e
    simp only [recto,if_pos hj']
  · intro j _ hj
    have he : fondo Y d y l m h t (S.erase j) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,hve.1⟩) (by rw [recto,if_neg hve.2])
    rw [he,mul_zero]

/-- Para la primera inserción los dos índices coinciden. Cada orden de
elección de dos enlaces distintos deja el mismo producto. -/
theorem cruzadosDos (k : ℕ) (h2 : (Red.otros d t).card = 2) :
    cruzados Y d y l m h t k k =
      2 * producto Y d y l m h t univ (breve Y d y l m h t k) := by
  have he : cruzados Y d y l m h t k k =
      ∑ _v ∈ Red.otros d t, producto Y d y l m h t univ (breve Y d y l m h t k) := by
    rw [cruzados,Red.otros,sum_filter]
    refine sum_congr rfl fun v hv => ?_
    by_cases hu : t v = (true,true)
    · simp [breve,hu,corta]
    have hmem : v ∈ Red.otros d t := mem_filter.mpr ⟨hv,hu⟩
    have her : cambios d t (univ.erase v) = (Red.otros d t).erase v := by
      ext j
      simp [cambios,Red.otros]
    have h1 : (cambios d t (univ.erase v)).card = 1 := by
      rw [her,card_erase_of_mem hmem,h2]
    rw [if_pos hu,insertaUno Y d y l m h t _ _ h1,productoBorra Y d y l m h t univ v hv hu]
  rw [he,sum_const,h2,nsmul_eq_mul,Nat.cast_ofNat]

theorem unoProd {ι : Type} (S : Finset ι) (f : ι → ℂ) (h1 : S.card = 1) :
    (∑ j ∈ S, f j) = ∏ j ∈ S, f j := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp h1
  simp

theorem paresDos (k : ℕ) (hq : d.q = 2) :
    Sitios.pares Y d y k k = 2 * ∏ a, Sitios.peso Y d y k a := by
  have hc : (univ : Finset (Fin d.q)).card = 2 := by rw [card_univ,Fintype.card_fin,hq]
  have he : Sitios.pares Y d y k k = ∑ _v : Fin d.q, ∏ a, Sitios.peso Y d y k a := by
    unfold Sitios.pares
    refine sum_congr rfl fun v hv => ?_
    have hu : ((univ : Finset (Fin d.q)).erase v).card = 1 := by
      rw [card_erase_of_mem hv,hc]
    rw [unoProd _ _ hu,mul_prod_erase univ (Sitios.peso Y d y k) hv]
  rw [he,sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

/-- Misma multiplicidad para dos sitios, sitio y enlace, o dos enlaces
distintos. El factor largo ya contiene sus dos orientaciones. -/
def principal (k : ℕ) :=
  if d.q = 0 ∧ (Red.otros d t).card = 1 then
    producto Y d y l m h t univ (doble Y d y l m h t k k)
  else
    (2 * ∏ a, Sitios.peso Y d y k a) * producto Y d y l m h t univ (breve Y d y l m h t k)

def secundario (k : ℕ) :=
  if (Red.otros d t).card = 0 then
    -Cotejo.repetidas Y k k * ∑ v, Axial.componente Y d y l m h v
  else producto Y d y l m h t univ (extra Y d y l m h t k k)

theorem principalExacto (k g : ℕ) (he : t ∈ perfiles d) (hi : inicial d t g) :
    peso Y d y l m h t k k = principal Y d y l m h t k := by
  have hc : d.q + (Red.otros d t).card ≤ 2 := (mem_filter.mp he).2
  have hp := hi.2
  have hs : (univ : Finset (Fin d.q)).card = d.q := by rw [card_univ,Fintype.card_fin]
  by_cases hq : d.q = 1
  · have hu : (Red.otros d t).card = 1 := by omega
    have hn : ¬ (d.q = 0 ∧ (Red.otros d t).card = 1) := by omega
    rw [peso,if_pos hq,if_pos hu,principal,if_neg hn,mixto,
      insertaUno Y d y l m h t univ _ hu,unoProd _ _ (hs.trans hq),mul_assoc,two_mul]
  have hz : d.q = 0 := by omega
  rw [peso,if_neg hq,if_pos hz,principal]
  by_cases hu : (Red.otros d t).card = 1
  · rw [if_pos (le_of_eq hu),if_pos ⟨hz,hu⟩,insertaUno Y d y l m h t univ _ hu]
  have hx : (Red.otros d t).card = 2 := by omega
  have hn : ¬ (d.q = 0 ∧ (Red.otros d t).card = 1) := fun h' => hu h'.2
  have hp0 : (∏ a, Sitios.peso Y d y k a) = 1 := by
    rw [card_eq_zero.mp (hs.trans hz),prod_empty]
  rw [if_neg (show ¬ (Red.otros d t).card ≤ 1 by omega),if_neg hn,
    cruzadosDos Y d y l m h t k hx,hp0,mul_one]

theorem alturaRecta :
    altura d (Directos.recta d) = Directos.marcaD d + (enlaces d).card := by
  rw [altura,Nat.add_comm]
  simp [marca,Directos.marcaD,cuenta,grado,Directos.recta]

theorem secundarioExacto (k g : ℕ) (hs : siguiente d t g) :
    pesoMas Y d y l m h t k k = secundario Y d y l m h t k := by
  obtain ⟨hg,hq,he,_⟩ := hs
  rw [secundario]
  split
  next hu =>
    have eq := unico d t hu
    subst t
    have ha : g + libresT d (Directos.recta d) = Axial.numeroVacio d + Directos.marcaD d := by
      rw [alturaRecta] at hg
      unfold Axial.numeroVacio
      omega
    have hf := leeContrae Y d y l m h (Directos.recta d) k k g
    have hn : g + libresT d (Directos.recta d) ≠ altura d (Directos.recta d) := by omega
    rw [if_pos hg,if_neg hn,zero_add,
      Axial.directa Y d y l m h k k hq,PowerSeries.coeff_C_mul_X_pow,if_pos ha,
      Choques.vacantes] at hf
    exact hf.symm
  next hu =>
    rw [pesoMas,if_pos ⟨hq,he⟩]
    exact insertaUno Y d y l m h t univ _ (show (Red.otros d t).card = 1 by omega)

def entrada (g : ℕ) : Prop :=
  g + libresT d t = altura d t ∧ (d.q = 2 ∨ 0 < (Red.otros d t).card)

theorem soloPerfil (hq : d.q = 2) : perfiles d = {Directos.recta d} := by
  ext z
  rw [perfiles,mem_filter,mem_singleton]
  constructor
  · rintro ⟨_,he⟩
    exact unico d z (by omega)
  · intro hz
    subst z
    simp [Red.otros,Directos.recta,hq]

/-- En cada suma quedan sólo escalares de la matriz de incidencias,
del campo de torres y de las vacantes. El filtro se decide sin pesos. -/
def lectura (k g : ℕ) : ℂ :=
  if ha : Admitida Y d y l m then
    (∑ z ∈ perfiles d with entrada d z g, principal Y d y l m ha z k) +
    (∑ z ∈ perfiles d with siguiente d z g, secundario Y d y l m ha z k)
  else 0

theorem dosSitios (k g : ℕ) (hq : d.q = 2) :
    Directos.dosSitios Y d y l m k k g = lectura Y d y l m k g := by
  have he : entrada d (Directos.recta d) g ↔ Directos.altura d g := by
    rw [entrada,alturaRecta,Directos.altura]
    exact ⟨fun h' => h'.1,fun h' => ⟨h',Or.inl hq⟩⟩
  have hs : ¬ siguiente d (Directos.recta d) g := by simp [siguiente,hq]
  rw [lectura,Directos.dosSitios]
  by_cases ha : Admitida Y d y l m
  · rw [dif_pos ha,dif_pos ha,soloPerfil d hq,
      sum_filter (fun z => entrada d z g),sum_filter (fun z => siguiente d z g),
      sum_singleton,sum_singleton,if_neg hs,add_zero,paresDos Y d y k hq]
    simp only [he]
    simp only [principal,show d.q ≠ 0 by omega,false_and,if_false,producto,
      Directos.recta,eq_self_iff_true,if_true]
  simp [ha]

theorem nudo (k g : ℕ) :
    Ramas.lecturaNudo Y d y l m k k g = lectura Y d y l m k g := by
  rw [Ramas.lecturaNudo]
  by_cases hq : d.q = 2
  · rw [if_pos hq,dosSitios Y d y l m k g hq]
  rw [if_neg hq,lectura]
  by_cases ha : Admitida Y d y l m
  · rw [dif_pos ha,dif_pos ha,sum_filter (fun z => entrada d z g),
      sum_filter (fun z => siguiente d z g),← sum_add_distrib]
    refine sum_congr (show perfiles d = perfiles d from rfl) fun z hz => ?_
    apply (seleccion Y d y l m ha z k k g).trans
    refine congrArg₂ (· + ·) ?_ ?_
    · have hi : entrada d z g ↔ inicial d z g := by simp [entrada,inicial,hq]
      simp only [hi]
      by_cases hp : inicial d z g
      · rw [if_pos hp,if_pos hp,principalExacto Y d y l m ha z k g hz hp]
      rw [if_neg hp,if_neg hp]
    by_cases hs : siguiente d z g
    · rw [if_pos hs,if_pos hs,secundarioExacto Y d y l m ha z k g hs]
    rw [if_neg hs,if_neg hs]
  rw [dif_neg ha,dif_neg ha]

def diagrama (k g : ℕ) : ℂ :=
  let T := (Balance.motor Y).T
  pesoDiagrama Y d * ∑ y : Fin d.q → Fin n × Fin n with Vivas d y D L,
    ∑ a ∈ nudosEn T d, ∑ j ∈ d.lineasMarca T with Coinciden T d y a j,
      lectura Y d y a j k g

theorem diagramaExacto (k g : ℕ) :
    Ramas.red Y d k k g = diagrama Y d k g := by
  simp only [Ramas.red,diagrama,nudo]

def suma (A : ℕ → Finset Diagrama) (N k g : ℕ) : ℂ :=
  (s:ℂ)^g * ∑ j ∈ range N, ∑ d ∈ A j with d.q ≤ 2, diagrama Y d k g

theorem sumaExacta (A : ℕ → Finset Diagrama) (N k g : ℕ) :
    Ramas.suma Y A N k k g = suma Y A N k g := by
  simp only [Ramas.suma,suma,diagramaExacto]

def ordinaria (g : ℕ) :=
  suma Y (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose) (1+1+3*g+1) 0 g

def marcada (g : ℕ) :=
  suma Y (fun j => (sumasFinitas (j+1) (Balance.motor Y).T).2.choose) (1+1+3*g) 0 g

theorem ordinariaExacta (g : ℕ) : Ramas.ordinaria Y g = ordinaria Y g :=
  sumaExacta Y _ _ _ _

theorem marcadaExacta (g : ℕ) : Ramas.marcada Y g = marcada Y g :=
  sumaExacta Y _ _ _ _

open ReinasC2Articulo

def primera (G : ℕ) : Prop :=
  (∀ g ≤ G, 2 ≤ g →
    Insercion.ordinaria (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g = ordinaria Y g) ∧
  (∀ g ≤ G, 2 ≤ g →
    Insercion.marcada (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g = marcada Y g)

theorem primeraIff (G : ℕ) : Insercion.primera Y G ↔ primera Y G := by
  simp only [Insercion.primera,primera,ordinariaExacta,marcadaExacta]

end
end ReinasC2Filas.Redes
