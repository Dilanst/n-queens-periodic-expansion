import ReinasC2Filas

/-! Artículo 6. En la rama padre del tubo, la interpolación física
es afín. Se evalúan sus dos inserciones antes de sumar la red podada. -/
namespace ReinasC2Cierre.Inserciones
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
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

section Padre

variable (Z : MotoresFila n s j J p b B K r L)

def variacion (n s : ℕ) (L : Finset ℕ) (e : At) :=
  ReinasRefina.via n s L e 1 - ReinasRefina.via n s L e 0

theorem pendiente (n s : ℕ) (L : Finset ℕ) (e : At) :
    dslope (ReinasRefina.via n s L e) 0 = fun _ => variacion n s L e := by
  let c := ReinasRefina.via n s L e 0
  have he : ReinasRefina.via n s L e = (fun z => c + z * variacion n s L e) := by
    funext z
    simp only [variacion,c,ReinasRefina.via,recorrido]
    ring
  funext z
  by_cases hz : z = 0
  · subst z
    have h : HasDerivAt (ReinasRefina.via n s L e) (variacion n s L e) 0 := by
      rw [he]
      simpa only [one_mul] using
        (((hasDerivAt_id' (0:ℂ)).mul_const (variacion n s L e)).const_add c)
    exact (dslope_same _ _).trans h.deriv
  apply mul_left_cancel₀ hz
  rw [zPendiente,he]
  ring

theorem amplitudPadre (h : TieneTubo Z A) (k : ℕ) (e : At) (he : e ∈ activos n L L) :
    amplitud Z.padre k e =
      if k = 0 then ((2*r:ℝ):ℂ) * variacion n s L e else 0 := by
  rw [amplitud,activa he,h.1,escalon,jetSig,pendiente]
  cases k
  · simp [jetCero]
  · simp [jetConstante]

theorem proyectaCero (h : TieneTubo Z A) (k i : ℕ) (hk : k ≠ 0 ∨ i ≠ 0)
    (U : At → At → ℂ) : Red.proyecta Z.padre k i U = 0 := by
  refine sum_eq_zero fun e he => sum_eq_zero fun z hz => ?_
  rw [amplitudPadre Z h k e he,amplitudPadre Z h i z hz]
  rcases hk with hk|hi
  · simp [hk]
  simp [hi]

theorem lecturaCero (h : TieneTubo Z A)
    (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g k i : ℕ)
    (hk : k ≠ 0 ∨ i ≠ 0) :
    Triangulo.lectura Z.padre G F H a g k i = 0 := by
  unfold Triangulo.lectura
  split
  · simp only [Choques.precio,Choques.sobra,Compresion.peso,proyectaCero Z h k i hk,
      zero_mul,sub_zero]
  exact proyectaCero Z h k i hk _

/-- Queda la doble respuesta del término interior, con los pesos físicos
y sin los extremos triangulares de la extracción. -/
def contraste (n s : ℕ) (L : Finset ℕ)
    (G : At → At → Dos) (H : Red.Doble) (a g : ℕ) : ℂ :=
  ∑ e ∈ activos n L L, ∑ z ∈ activos n L L,
    variacion n s L e * (variacion n s L z * (lee (G e z) (a-1) g - H e z (a-1) g))

theorem lecturaPadre (h : TieneTubo Z A)
    (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g : ℕ) (ha : 2 ≤ a) :
    Triangulo.lectura Z.padre G F H a g 0 0 =
      ((2*r:ℝ):ℂ)^2 * contraste n s L G H a g := by
  rw [Triangulo.lectura,if_neg (by omega : a-0-1-0 ≠ 0)]
  simp only [Triangulo.dato,Red.proyecta,contraste,Nat.sub_zero,mul_sum]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  rw [amplitudPadre Z h 0 e he,amplitudPadre Z h 0 z hz,if_pos rfl,if_pos rfl]
  ring

theorem restoPadre (h : TieneTubo Z A)
    (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g : ℕ) (ha : 2 ≤ a) :
    Triangulo.resto Z.padre G F H a g =
      ((2*r:ℝ):ℂ)^2 * contraste n s L G H a g / (a:ℂ) := by
  have ha' : 0 ∈ range a := mem_range.mpr (by omega)
  have hi : 0 ∈ (range (a-0)).filter (· ≤ (0:ℕ)) := mem_filter.mpr ⟨by simpa using ha',le_rfl⟩
  rw [Triangulo.resto,Triangulo.mitad,sum_eq_single_of_mem 0 ha']
  · rw [sum_eq_single_of_mem 0 hi]
    · have hc : ((a-0-1:ℕ):ℂ) + 1 = (a:ℂ) := by
        rw [← Nat.cast_succ,show (a-0-1:ℕ).succ = a by omega]
      simp only [lecturaPadre Z h G F H a g ha,hc,if_true,add_zero,div_eq_mul_inv]
    intro i _ hne
    rw [lecturaCero Z h G F H a g 0 i (Or.inr hne),zero_mul]
  intro k _ hne
  exact sum_eq_zero fun i _ => by
    rw [lecturaCero Z h G F H a g k i (Or.inl hne),zero_mul]

theorem restoPadreIff (h : TieneTubo Z A)
    (G : At → At → Dos) (F : ℕ → Aux) (H : Red.Doble) (a g : ℕ) (ha : 2 ≤ a) :
    Triangulo.resto Z.padre G F H a g = 0 ↔ contraste n s L G H a g = 0 := by
  have hr : ((2*r:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Z.padre.e.positiva).ne'
  have hc : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [restoPadre Z h G F H a g ha]
  rw [div_eq_zero_iff,or_iff_left hc,mul_eq_zero,or_iff_right (pow_ne_zero 2 hr)]

end Padre


section Ciclos

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Un extremo libre permite una unidad de exceso. Al cerrar una
traza esa unidad desaparece por la anulación de dos campos sucesivos. -/
def Banda (M : Matrix ι ι Dos) (exceso : ℤ) : Prop :=
  ∀ i j, ∀ a g : ℕ, (a:ℤ) + exceso < 2*(g:ℤ) → lee (M i j) a g = 0

variable {U V : Matrix ι ι Dos} {c d : ℤ}

omit [DecidableEq ι] in
theorem porBanda (hu : Banda U c) (hv : Banda V d) : Banda (U*V) (c+d) := by
  intro i j a g hg
  rw [Matrix.mul_apply,leeFin]
  refine sum_eq_zero fun z _ => ?_
  rw [leePor]
  refine sum_eq_zero fun b hb => ?_
  have hb' := mem_range.mp hb
  unfold estrella
  refine sum_eq_zero fun l hl => ?_
  have hl' := mem_range.mp hl
  by_cases hc : (b:ℤ)+c < 2*(l:ℤ)
  · rw [hu i z b l hc,zero_mul]
  rw [hv z j (a-b) (g-l) (by omega),mul_zero]

theorem potencias (hu : Banda U (-1)) (hv : Banda V 1) (hn : V*V = 0) (k : ℕ) :
    Banda ((U+V)^k) 1 ∧ Banda ((U+V)^k * V) 1 := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    refine ⟨?_,hv⟩
    intro i j a g hg
    rw [Matrix.one_apply]
    split
    · rw [leeUno,if_neg (by omega)]
    exact leeCero a g
  | succ k ih =>
    have h1 : Banda ((U+V)^k * U) 0 := porBanda ih.1 hu
    rw [pow_succ,mul_add,add_mul,Matrix.mul_assoc _ V V,hn,mul_zero,add_zero]
    refine ⟨?_,porBanda h1 hv⟩
    intro i j a g hg
    rw [Matrix.add_apply,leeSuma,h1 i j a g (by omega),ih.2 i j a g hg,add_zero]

omit [DecidableEq ι] in
theorem trazaBanda (hu : Banda U 0) (a g : ℕ) (hg : a < 2*g) :
    lee (Matrix.trace U) a g = 0 := by
  rw [Matrix.trace,leeFin]
  exact sum_eq_zero fun i _ => hu i i a g (by omega)

theorem trazaPotencia (hu : Banda U (-1)) (hv : Banda V 1) (hn : V*V = 0)
    (k a g : ℕ) (hg : a < 2*g) :
    lee (Matrix.trace ((U+V)^(k+1))) a g = 0 := by
  have h1 : Banda ((U+V)^k * U) 0 := porBanda (potencias hu hv hn k).1 hu
  rw [pow_succ,mul_add,Matrix.trace_add,leeSuma,trazaBanda h1 a g hg,zero_add]
  cases k with
  | zero =>
    have ht : Matrix.trace V = 0 := by
      apply isNilpotent_iff_eq_zero.mp
      exact Matrix.isNilpotent_trace_of_isNilpotent (show IsNilpotent V from
        ⟨2,by rw [pow_two,hn]⟩)
    rw [pow_zero,one_mul,ht,leeCero]
  | succ k =>
    have h2 : Banda (U*((U+V)^k * V)) 0 := porBanda hu (potencias hu hv hn k).2
    have h3 : Matrix.trace (V * ((U+V)^k * V)) = 0 := by
      rw [Matrix.trace_mul_comm V,Matrix.mul_assoc,hn,mul_zero,Matrix.trace_zero]
    rw [pow_succ',Matrix.mul_assoc,add_mul,Matrix.trace_add,h3,add_zero,trazaBanda h2 a g hg]

end Ciclos



section Matriz

open ReinasC2Respuesta.Red (Ind)

def coefGram (k : ℕ) : Matrix (Ind n L) (Ind n L) ℂ :=
  ∑ e ∈ activos n D L, escalon (2*r) (viva L Y.x e) k • Red.arista n L e

theorem absorbeCoef (k : ℕ) :
    Red.campo n s L R C * coefGram Y k * Red.campo n s L R C = 0 := by
  have ht : ((k:ℂ)+1) • coefGram Y k = Enlace.bloque Y k := by
    simp only [coefGram,Enlace.bloque,amplitud,smul_sum,smul_smul]
  have he := Enlace.absorbe Y k
  rw [← ht,Matrix.mul_smul,Matrix.smul_mul] at he
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)

theorem abreGram :
    Raiz.gram Y = ∑ k ∈ range (ordenInsercion J n),
      ((PowerSeries.X:Dos)^(k+1)) • fija.mapMatrix (coefGram Y k) := by
  apply Matrix.ext
  intro i j
  simp only [Raiz.gram,matriz,Raiz.gramPorAt,masaAt,sum_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,coefGram,RingHom.mapMatrix_apply,Matrix.map_apply,
    map_sum,map_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => ?_
  have he : contacto n e i j = fija (Red.arista n L e i j) := by
    unfold contacto Red.arista Red.relacion
    split <;> simp
  rw [he]
  ring

def campo (n s : ℕ) (L R C : Finset ℕ) : Matrix (Ind n L) (Ind n L) Dos :=
  u • fija.mapMatrix (Red.campo n s L R C)

theorem fondoCampo (n s : ℕ) (L R C : Finset ℕ) :
    fondoMat n s L R C = 1 - campo n s L R C := by
  apply Matrix.ext
  intro i j
  simp [fondoMat,matriz,Ensamble.baseT,Ensamble.identidadT,Ensamble.campoT,campo,
    Matrix.one_apply,Red.campo,Subtype.val_inj,mul_comm]

theorem campoNulo :
    campo n s L R C * Raiz.gram Y * campo n s L R C = 0 := by
  rw [abreGram,Finset.mul_sum,Finset.sum_mul]
  refine sum_eq_zero fun k _ => ?_
  simp only [campo,Matrix.smul_mul,Matrix.mul_smul,← map_mul,absorbeCoef,
    map_zero,smul_zero]

theorem gradoGram : Banda (Raiz.gram Y) (-1) := by
  intro i j a g hg
  simp only [Raiz.gram,matriz,Ensamble.gram,leeFin,leeFija]
  refine sum_eq_zero fun k _ => sum_eq_zero fun e _ => ?_
  have hv : (PowerSeries.X:Dos)^(k+1) = letra (k+1) 0 := by simp [letra]
  rw [hv,leeLetra,if_neg (by rw [Prod.mk.injEq]; omega),mul_zero]

theorem gradoCampo (n s : ℕ) (L R C : Finset ℕ) : Banda (campo n s L R C) 2 := by
  intro i j a g hg
  change lee (u * fija (Red.campo n s L R C i j)) a g = 0
  have hv : u = letra 0 1 := by simp [letra]
  rw [mul_comm,leeFija,hv,leeLetra,if_neg (by rw [Prod.mk.injEq]; omega),mul_zero]

theorem cotaPotencia (k a g : ℕ) (hg : a < 2*g) :
    lee (Matrix.trace ((bucle Y)^(k+1))) a g = 0 := by
  let W := campo n s L R C * Raiz.gram Y
  have hv : Banda W 1 := porBanda (gradoCampo n s L R C) (gradoGram Y)
  have hu : Banda (-Raiz.gram Y) (-1) := by
    intro i j a' g' hg'
    have he := gradoGram Y i j a' g' hg'
    simp only [Matrix.neg_apply,lee,map_neg] at he ⊢
    rw [he,neg_zero]
  have hn : W*W = 0 := by
    unfold W
    rw [← Matrix.mul_assoc,campoNulo,Matrix.zero_mul]
  have hx : bucle Y = -Raiz.gram Y + W := by
    rw [show bucle Y = -(fondoMat n s L R C * Raiz.gram Y) by
      rw [bucle,giro,neg_one_smul]; rfl,fondoCampo,sub_mul,one_mul]
    rw [neg_sub,sub_eq_add_neg,add_comm]
  rw [hx]
  exact trazaPotencia hu hv hn k a g hg

/-- En la traza, cada par elemental de campo necesita por lo menos dos
sitios cuadráticos. Se suman las direcciones antes de usar el margen. -/
theorem ciclosNulos (a g : ℕ) (hg : a < 2*g) :
    (Balance.motor Y).ciclos a g = 0 := by
  rw [← leeDos (Balance.motor Y).ciclos a g,ReinasCierreDos.Productos.traza,circulos,leeFin]
  exact sum_eq_zero fun k _ => by rw [leeFija,cotaPotencia Y k a g hg,mul_zero]

end Matriz



section Poda

open ReinasC2Comparacion.Respuestas (ramaAfin transporta trazaNula toma fijaCorona)

theorem ultimo (hN : 0 < ordenInsercion J n) (a g : ℕ) :
    (∑ e ∈ activos n D L, amplitud Y a e * Raiz.lectura (corona Y) 0 e 0 g) = 0 := by
  rw [← Pares.todos]
  obtain ⟨_,_,_,_,Z,hx⟩ := ramaAfin Y a
  apply transporta Y Z 0 0 a g _ _ hx _ (trazaNula Z hN g)
  intro e
  simp only [Raiz.lectura,toma,fijaCorona Y Z]

theorem sumaCorona (a g : ℕ) (ha : a < ordenInsercion J n) :
    (∑ k ∈ range a, ∑ e ∈ activos n D L,
      amplitud Y k e * Raiz.lectura (corona Y) 0 e (a-k) g) =
    ((a:ℂ)+1) * (Balance.motor Y).ciclos (a+1) g := by
  have he := leeAbierta Y (abreCorona Y) a g 0 ha
  rw [← ReinasCierreDos.Productos.traza,leeDos] at he
  simp only [Nat.add_zero] at he
  rw [he]
  have h : evalua Y a g (Raiz.lectura (corona Y) 0) =
      ∑ e ∈ activos n D L, ∑ k ∈ range (a+1),
      amplitud Y k e * Raiz.lectura (corona Y) 0 e (a-k) g := rfl
  rw [h,sum_comm (s := activos n D L),sum_range_succ,Nat.sub_self,
    ultimo Y (by omega),add_zero]

def redSinCiclos (a g : ℕ) : Respuesta :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ∑ j ∈ range (a+1+3*g+1),
    ∑ d ∈ (sumasFinitas j T).1.choose, Raiz.diagrama Y d

def sinCiclos (a g : ℕ) : Red.Doble :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ∑ j ∈ range (a+1+3*g+1),
    ∑ d ∈ (sumasFinitas j T).1.choose, Red.poda Y d

theorem simetria (a g : ℕ) : Red.Simetrica (sinCiclos Y a g) := by
  intro e z
  simp only [sinCiclos,Pi.smul_apply,sum_apply,← Red.lecturaPoda,Red.estructuraSim Y _ e z]

theorem comprueba (a g : ℕ) : Red.comprueba Y (redSinCiclos Y a g) (sinCiclos Y a g) := by
  unfold redSinCiclos sinCiclos
  apply Red.escalarRes
  apply Red.sumaRes
  intro j _
  apply Red.sumaRes
  intro d _
  rw [← Red.lecturaPoda]
  exact Red.diagramaDoble Y d

theorem separa (a g : ℕ) (ha : a < ordenInsercion J n) :
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (Red.podadoU Y a g) a g =
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (sinCiclos Y a g) a g -
      (s:ℂ)^g * (((a:ℂ)+1) * (Balance.motor Y).ciclos (a+1) g) := by
  rw [← Red.identidadU,← Triangulo.comunU Y a g ha,
    ← Triangulo.frontera Y _ _ _ a g (fun e he z hz => (Pares.simetria Y e z he hz).1)
      (simetria Y a g) (fun k i => Compresion.fuenteU Y k i g),
    ← Red.coteja Y (comprueba Y a g) _ a g ha,← sumaCorona Y a g ha]
  simp only [Pares.lado,redU,redSinCiclos,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun e _ => ?_
  ring

theorem quitaCiclos (a g : ℕ) (ha : a < ordenInsercion J n) (hg : a+1 < 2*g) :
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (Red.podadoU Y a g) a g =
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (sinCiclos Y a g) a g := by
  rw [separa Y a g ha,ciclosNulos Y (a+1) g hg,mul_zero,mul_zero,sub_zero]

end Poda



section Ventana

open ReinasC2Paso.Ensamble (Perfil)

variable (d : Diagrama) (t : ↥(enlaces d) → Perfil)

def pierde (v : ↥(enlaces d)) : Finset Puerto :=
  (if (t v).1 then ∅ else {v.val}) ∪ (if (t v).2 then ∅ else {d.par v.val})

def retirados := univ.biUnion (pierde d t)

theorem cuentaExtremos :
    Redes.cuenta d t univ + (retirados d t).card ≤ d.k + (Red.otros d t).card := by
  calc
    _ ≤ ∑ v, (Redes.grado (t v) + (pierde d t v).card) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (card_biUnion_le) _
    _ ≤ ∑ v, (1 + if t v ≠ (true,true) then 1 else 0) := by
      refine sum_le_sum fun v _ => ?_
      unfold pierde
      refine (Nat.add_le_add_left (card_union_le _ _) _).trans ?_
      unfold Redes.grado
      generalize t v = x
      rcases x with ⟨a,b⟩
      cases a <;> cases b <;> simp
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp [Red.otros,show (enlaces d).card = d.k from rfl]

theorem pagoEnlace :
    d.k ≤ Redes.cuenta d t univ + (Red.otros d t).card := by
  have hk : d.k = ∑ _v : ↥(enlaces d), (1:ℕ) := by
    simp [show (enlaces d).card = d.k from rfl]
  have he : (Red.otros d t).card =
      ∑ v, if t v ≠ (true,true) then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [Red.otros]
  rw [hk,he,Redes.cuenta,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : t v = (true,true)
  · simp [Redes.grado,hv]
  rw [if_pos hv]
  omega

theorem retirado (hv : d.Valido) (p : Puerto) (hp : p ∈ d.Puertos)
    (ht : d.tipo p = .campo) (he : ¬ enCampo (molde (D:=d) 0 t) p) :
    p ∈ retirados d t := by
  obtain ⟨hp',hpar,hne,ht'⟩ := v_par hv hp
  have ho : p.orden ≠ (d.par p).orden := fun h => hne (orden_inj h).symm
  rw [enCampo] at he
  by_cases hl : p.orden < (d.par p).orden
  · have hm : p ∈ enlaces d := mem_filter.mpr ⟨hp,ht,hl⟩
    refine mem_biUnion.mpr ⟨⟨p,hm⟩,mem_univ _,mem_union_left _ ?_⟩
    have hf : (t ⟨p,hm⟩).1 ≠ true := by
      intro h
      exact he ⟨ht,by simp [hl,molde,hm,longitud,tramos,h]⟩
    rw [if_neg hf]
    exact mem_singleton_self _
  · have hm : d.par p ∈ enlaces d := mem_filter.mpr
      ⟨hp',ht'.trans ht,by rw [hpar]; omega⟩
    refine mem_biUnion.mpr ⟨⟨d.par p,hm⟩,mem_univ _,mem_union_right _ ?_⟩
    have hf : (t ⟨d.par p,hm⟩).2 ≠ true := by
      intro h
      exact he ⟨ht,by simp [hl,molde,hm,longitud,tramos,h]⟩
    rw [if_neg hf]
    exact mem_singleton.mpr hpar.symm

theorem cuentaMarca (hv : d.Valido) :
    Redes.marca d t + ((retirados d t).erase Puerto.marca).card ≤
      d.xb + (retirados d t).card := by
  have he := card_le_card (erase_subset Puerto.marca (retirados d t))
  unfold Redes.marca marcaIdentidad
  split
  next hm =>
    rw [card_singleton]
    cases ht : d.tipo .marca with
    | identidad =>
      have hx : d.xb = 1 := by rw [Diagrama.xb,if_pos ⟨(marca_mem d).mp hm.1,ht⟩]
      omega
    | campo =>
      have hp : Puerto.marca ∈ retirados d t :=
        retirado d t hv .marca hm.1 ht (fun h => hm.2 (mem_filter.mpr ⟨hm.1,h⟩))
      have hc := card_pos.mpr (show (retirados d t).Nonempty from ⟨_,hp⟩)
      rw [card_erase_of_mem hp]
      omega
  rw [card_empty]
  omega

def indiceNudo : Puerto → ℕ
  | .nudo j _ => j
  | _ => 0

theorem cuentaNudos (hv : d.Valido) :
    d.f ≤ Redes.libresT d t + ((retirados d t).erase Puerto.marca).card := by
  let U := ((retirados d t).erase Puerto.marca).image indiceNudo
  let F := libres (molde (D:=d) 0 t)
  refine le_trans ?_ ((card_union_le F U).trans (Nat.add_le_add_left card_image_le _))
  apply card_le_card
  intro j hj
  obtain ⟨hj,hf⟩ := mem_filter.mp hj
  by_cases h : j ∈ F
  · exact mem_union_left _ h
  have hu : ¬ ∀ a < d.puertos j, enCampo (molde (D:=d) 0 t) (.nudo j a) ∨
      (d.tipo (.nudo j a) = .identidad ∧ d.par (.nudo j a) = .marca) :=
    fun h' => h (mem_filter.mpr ⟨hj,h'⟩)
  push_neg at hu
  obtain ⟨a,ha,hn,he⟩ := hu
  have hp := (nudo_mem d j a).mpr ⟨mem_range.mp hj,ha⟩
  have ht : d.tipo (.nudo j a) = .campo := by
    cases h' : d.tipo (.nudo j a) with
    | campo => rfl
    | identidad =>
      obtain ⟨hm,hpar,_,hk⟩ := v_par hv hp
      have hi := (v_ident hv hp h').2
      cases hx : d.par (.nudo j a) with
      | marca => exact (he h' hx).elim
      | nudo k u => exact (hi ⟨rfl,by simp [hx,Puerto.esNudo]⟩).elim
      | sitio i f =>
        rw [hx] at hm hpar hk
        obtain ⟨hi,hf'⟩ := (sitio_mem d i f).mp hm
        exact (hf ⟨i,f,a,hi,hf',hk.trans h',hpar⟩).elim
  exact mem_union_right _ (mem_image.mpr
    ⟨.nudo j a,mem_erase.mpr ⟨by simp,retirado d t hv _ hp ht hn⟩,rfl⟩)

/-- La primera inserción mueve el coste a lo sumo dos unidades. La
pérdida de una marca y la fijación de un nudo consumen puertos distintos. -/
theorem cincoCostes (hv : d.Valido) (g : ℕ) (he : t ∈ Redes.perfiles d)
    (ho : Redes.entrada d t g ∨ Redes.siguiente d t g) :
    (g:ℤ) - 2 ≤ d.coste ∧ d.coste ≤ (g:ℤ) + 2 := by
  have hr := rd_rango_le d
  have hl : Redes.libresT d t ≤ d.f :=
    ReinasEmpareja.Vacio.libresLe (molde (D:=d) 0 t) hv
  have hx : d.xb ≤ Redes.marca d t :=
    ReinasEmpareja.Marca.conservaIdentidad (molde (D:=d) 0 t)
  have ht : d.q + (Red.otros d t).card ≤ 2 := (mem_filter.mp he).2
  have h1 := cuentaExtremos d t
  have h2 := pagoEnlace d t
  have h3 := cuentaMarca d t hv
  have h4 := cuentaNudos d t hv
  unfold Diagrama.coste
  rcases ho with ⟨hg,_⟩|⟨hg,hq,hu,_⟩ <;> unfold Redes.altura at hg <;> omega

theorem fueraLectura (hv : d.Valido) (g : ℕ)
    (hg : ¬ ((g:ℤ) - 2 ≤ d.coste ∧ d.coste ≤ (g:ℤ) + 2))
    (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ) :
    Redes.lectura Y d y l m 0 g = 0 := by
  rw [Redes.lectura]
  split
  · rw [← zero_add (0:ℂ)]
    refine congrArg₂ (· + ·) (sum_eq_zero fun z hz => ?_) (sum_eq_zero fun z hz => ?_)
    · obtain ⟨he,ho⟩ := mem_filter.mp hz
      exact (hg (cincoCostes d z hv g he (Or.inl ho))).elim
    obtain ⟨he,ho⟩ := mem_filter.mp hz
    exact (hg (cincoCostes d z hv g he (Or.inr ho))).elim
  rfl

theorem fueraDiagrama (hv : d.Valido) (g : ℕ)
    (hg : ¬ ((g:ℤ) - 2 ≤ d.coste ∧ d.coste ≤ (g:ℤ) + 2)) :
    Redes.diagrama Y d 0 g = 0 := by
  simp only [Redes.diagrama,fueraLectura Y d hv g hg,sum_const_zero,mul_zero]

def sumaCinco (A : ℕ → Finset Diagrama) (i g : ℕ) :=
  (s:ℂ)^g * ∑ j ∈ Icc (g-2-i) (g+2-i), ∑ d ∈ A j with d.q ≤ 2, Redes.diagrama Y d 0 g

theorem sumaRecortada (A : ℕ → Finset Diagrama) (i g N : ℕ)
    (hN : g+2 < N+i) (hi : i ≤ 1)
    (hA : ∀ j, ∀ d ∈ A j, d.Valido ∧ d.coste = ((j+i:ℕ):ℤ)) :
    Redes.suma Y A N 0 g = sumaCinco Y A i g := by
  rw [Redes.suma,sumaCinco]
  apply congrArg ((s:ℂ)^g * ·)
  symm
  apply sum_subset
  · intro j hj
    obtain ⟨_,hj⟩ := mem_Icc.mp hj
    exact mem_range.mpr (by omega)
  intro j _ hj
  refine sum_eq_zero fun z hz => ?_
  obtain ⟨hv,hc⟩ := hA j z (mem_filter.mp hz).1
  apply fueraDiagrama Y z hv g
  rw [mem_Icc] at hj
  omega

def ordinaria (g : ℕ) :=
  sumaCinco Y (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose) 0 g

def marcada (g : ℕ) :=
  sumaCinco Y (fun j => (sumasFinitas (j+1) (Balance.motor Y).T).2.choose) 1 g

theorem ordinariaExacta (g : ℕ) : Redes.ordinaria Y g = ordinaria Y g := by
  unfold Redes.ordinaria ordinaria
  refine sumaRecortada Y _ _ _ _ (by omega) (by omega) ?_
  intro j z hz
  obtain ⟨hv,_,_,hc⟩ := ((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 z).mp hz
  exact ⟨hv,hc⟩

theorem marcadaExacta (g : ℕ) : Redes.marcada Y g = marcada Y g := by
  unfold Redes.marcada marcada
  refine sumaRecortada Y _ _ _ _ (by omega) (by omega) ?_
  intro j z hz
  obtain ⟨hv,_,_,hc⟩ := ((sumasFinitas (j+1) (Balance.motor Y).T).2.choose_spec.1 z).mp hz
  exact ⟨hv,hc⟩

def primera (G : ℕ) : Prop :=
  (∀ g ≤ G, 2 ≤ g →
    ReinasC2Articulo.Insercion.ordinaria (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g =
      ordinaria Y g) ∧
  (∀ g ≤ G, 2 ≤ g →
    ReinasC2Articulo.Insercion.marcada (Cotejo.dobles Y 0 0) (Cotejo.repetidas Y 0 0) g =
      marcada Y g)

theorem primeraIff (G : ℕ) : Redes.primera Y G ↔ primera Y G := by
  simp only [Redes.primera,primera,ordinariaExacta,marcadaExacta]

end Ventana


section Ramas

open ReinasFibras.Insercion ReinasFibras.Tubo

/-- En la zona de cancelación se retiran sólo los ciclos puros.
Los demás diagramas conservan las multiplicidades de la poda. -/
def ordinarios (a g : ℕ) : Red.Doble :=
  if a+1 < 2*g then sinCiclos Y a g else Red.podadoU Y a g

theorem restoOrdinario (a g : ℕ) (ha : a < ordenInsercion J n) :
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (Red.podadoU Y a g) a g =
    Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal (ordinarios Y a g) a g := by
  rw [ordinarios]
  split
  next hg => exact quitaCiclos Y a g ha hg
  rfl

def ramaHija : Prop :=
    (1 < ordenInsercion J n → primera Y (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal
         (ordinarios Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → Triangulo.resto Y (Pares.marcada Y) Compresion.marcaNormal
         (Red.podadoV Y a g) a g = 0)

theorem hijaIff : ReinasC2Filas.rama Y ↔ ramaHija Y := by
  unfold ReinasC2Filas.rama ramaHija
  simp only [primeraIff]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact forall_congr' fun a => forall_congr' fun ha => forall_congr' fun _ =>
    forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ => by
      rw [restoOrdinario Y a g ha]

variable (Z : MotoresFila n s j J p b B K r L)

def ramaPadre : Prop :=
    (1 < ordenInsercion J n → primera Z.padre (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → contraste n s L (Pares.ordinaria Z.padre) (ordinarios Z.padre a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → contraste n s L (Pares.marcada Z.padre) (Red.podadoV Z.padre a g) a g = 0)

theorem padreIff (h : TieneTubo Z A) : ReinasC2Filas.rama Z.padre ↔ ramaPadre Z := by
  rw [hijaIff,ramaHija,ramaPadre]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun ha =>
      forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ =>
        restoPadreIff Z h _ _ _ a g ha
  exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun ha =>
    forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ =>
      restoPadreIff Z h _ _ _ a g ha

def condicion : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      ramaPadre Z ∧ ∀ d, ∀ hd : d ∈ opciones n L j, ramaHija (Z.hija d hd)

theorem condicionIff : ReinasC2Filas.condicion ↔ condicion := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
    obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
    exact ⟨(padreIff Z hZ).mp hp,fun d hd => (hijaIff _).mp (hh d hd)⟩
  intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs ht hw Z hZ
  obtain ⟨hp,hh⟩ := h (n:=n) (t:=t) (j:=j) hJ hb hb' hK hA hB hs ht hw Z hZ
  exact ⟨(padreIff Z hZ).mpr hp,fun d hd => (hijaIff _).mpr (hh d hd)⟩

end Ramas

end
end ReinasC2Cierre.Inserciones
