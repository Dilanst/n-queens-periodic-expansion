import ReinasC2Soportes

/-! El último peso de cada convolución se puede probar en una rama
afín distinta. En grado de sitio cero las cuatro respuestas no cambian.
La anulación incluye las redes, la corona y la sustracción de la marca. -/
namespace ReinasC2Comparacion.Respuestas
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Campo.Marca (suma mixta interior reduce margen)
open ReinasC2Radios.Firma (amplitud vertical ejes reparte Compensa)
open ReinasCierreDos.Borde (bajoU bajoV)
open Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 250000
set_option Elab.async false
set_option pp.proofs false
set_option maxRecDepth 3800

variable {n s J p p' : ℕ} {b B K r B' K' r' : ℝ} {D L R C : Finset ℕ}
    {w w' : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)
    (Z : DatosRama n s J p' b B' K' r' D L R C w')

section Constantes

abbrev origen := PowerSeries.constantCoeff Aux

theorem toma (A : Dos) (g : ℕ) :
    lee A 0 g = PowerSeries.coeff ℂ g (origen A) := by
  rw [lee,PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem fuente (F : Interior.Fuente) :
    origen (Interior.conectada Y F) = origen (Interior.conectada Z F) := by
  apply PowerSeries.ext
  intro g
  rw [← toma,← toma,← Interior.base Y F (g+1) g (by omega),
      ← Interior.base Z F (g+1) g (by omega)]

theorem reserva (F : Interior.Fuente) (e : At) :
    origen (anclada Y F e) = origen (anclada Z F e) := by
  unfold anclada
  split
  · exact fuente Y Z _
  · rfl

theorem fijoU (e : At) (g : ℕ) :
    fuenteU Y e 0 g = fuenteU Z e 0 g := by
  unfold fuenteU Raiz.lectura
  simp only [toma,map_sub,reserva Y Z]

theorem fijoV (e : At) (g : ℕ) :
    fuenteV Y e 0 g = fuenteV Z e 0 g := by
  unfold fuenteV Raiz.lectura
  simp only [toma,map_sub,map_mul,reserva Y Z,← Interior.marcada,fuente Y Z]

theorem sinMasa (e : At) : origen (masaAt Y e) = 0 := by
  simp [masaAt,origen]

theorem sinGram (i j : ↥(soporte n L)) : origen (gram Y i j) = 0 := by
  change origen (ReinasCierreDos.Productos.sitio (indice Y) i j) = 0
  rw [gramPorAt,map_sum]
  simp only [map_mul,sinMasa,zero_mul,sum_const_zero]

theorem sinBucle (i j : ↥(soporte n L)) : origen (bucle Y i j) = 0 := by
  obtain ⟨T,hT⟩ := ReinasCierreDos.Productos.positivo (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
    (indice Y) i j
  change bucle Y i j = _ at hT
  rw [hT,map_mul,PowerSeries.constantCoeff_X,zero_mul]

theorem potencia (k : ℕ) (i j : ↥(soporte n L)) :
    origen ((bucle Y ^ k) i j) = origen ((bucle Z ^ k) i j) := by
  cases k with
  | zero => rw [pow_zero,pow_zero]
  | succ k =>
    simp only [pow_succ,Matrix.mul_apply,map_sum,map_mul,sinBucle,mul_zero,sum_const_zero]

theorem eleccion (e : At) (k : ℕ) (i j : ↥(soporte n L)) :
    origen (elige (bucle Y) (Raiz.paso n s L R C e) k i j) =
    origen (elige (bucle Z) (Raiz.paso n s L R C e) k i j) := by
  cases k with
  | zero => simp only [elige]
  | succ k =>
    simp only [elige,Matrix.add_apply,Matrix.mul_apply,map_add,map_sum,map_mul,
      sinBucle,mul_zero,sum_const_zero,potencia Y Z]

theorem fijaCorona (e : At) : origen (corona Y e) = origen (corona Z e) := by
  simp only [corona,Matrix.trace,Matrix.diag_apply,map_sum,map_mul,eleccion Y Z]

theorem fijaVia (t : Perfil) (i j : ↥(soporte n L)) :
    origen (matrizRama Y t i j) = origen (matrizRama Z t i j) := by
  have h (G : Matrix ↥(soporte n L) ↥(soporte n L) Dos)
      (hg : ∀ i j, origen (G i j) = 0)
      (A B C : Matrix ↥(soporte n L) ↥(soporte n L) Dos) :
      origen ((A * G * B * C) i j) = 0 := by
    simp only [Matrix.mul_apply,map_sum,map_mul,hg,mul_zero,zero_mul,sum_const_zero]
  rw [matrizRama,Ensamble.matrizFinita,matrizRama,Ensamble.matrizFinita,map_add,map_add]
  apply congrArg (_ + ·)
  exact (h (gram Y) (sinGram Y) _ _ _).trans (h (gram Z) (sinGram Z) _ _ _).symm

theorem fijoEnlace (e : At) (t : Perfil) (i j : ↥(soporte n L)) :
    origen (enlace Y e t i j) = origen (enlace Z e t i j) := by
  simp only [Raiz.enlace,Matrix.mul_apply,Matrix.add_apply,Matrix.sum_apply,map_sum,map_add,
    map_mul,sinGram,mul_zero,zero_mul,sum_const_zero,potencia Y Z]

section Redes
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

theorem sitioDirecto (e : At) : origen (externa Y d y e) = origen (externa Z d y e) := by
  simp only [externa,map_sum,map_mul,map_prod,sinMasa]

theorem sinSitios :
    origen (Ensamble.polSitios (Balance.motor Y).etiquetas d y) =
    origen (Ensamble.polSitios (Balance.motor Z).etiquetas d y) := by
  simp [Ensamble.sitioFisico,origen]

theorem mismoProducto (h : Ensamble.Admitida Y d y l m) (t : ↥(enlaces d) → Perfil) (e : At) :
    origen (puntua Y d y l m h t e) = origen (puntua Z d y l m h t e) := by
  have hv (v : ↥(enlaces d)) :
      origen (via Y d y l m h t v) = origen (via Z d y l m h t v) :=
    fijaVia Y Z _ _ _
  simp only [puntua,map_add,map_sum,map_mul,map_prod,sitioDirecto Y Z,
    sinSitios Y Z,hv,fijoEnlace Y Z]
  rfl

def proyecta (e : At) (g : ℕ) : Respuesta →ₗ[ℂ] ℂ where
  toFun F := F e 0 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mismaAsignada (e : At) (g : ℕ) :
    proyecta e g (asignada Y d y l m) = proyecta e g (asignada Z d y l m) := by
  by_cases h : Ensamble.Admitida Y d y l m
  · have hz : Ensamble.Admitida Z d y l m := h
    rw [asignada,asignada,dif_pos h,dif_pos hz,map_sum,map_sum]
    refine sum_congr rfl fun t _ => ?_
    change lee (puntua Y d y l m h t e) 0 _ = lee (puntua Z d y l m h t e) 0 _
    rw [toma,toma,mismoProducto Y Z]
  · have hz : ¬ Ensamble.Admitida Z d y l m := h
    rw [asignada,asignada,dif_neg h,dif_neg hz]

theorem mismoDiagrama (e : At) (g : ℕ) :
    proyecta e g (diagrama Y d) = proyecta e g (diagrama Z d) := by
  simp only [diagrama,map_smul,map_sum,mismaAsignada Y Z]
  rfl

end Redes

theorem fijaU (a g : ℕ) (e : At) : redU Y a g e 0 g = redU Z a g e 0 g := by
  have hc : proyecta e g (Raiz.lectura (corona Y) 0) =
      proyecta e g (Raiz.lectura (corona Z) 0) := by
    change lee (corona Y e) 0 (g+0) = lee (corona Z e) 0 (g+0)
    rw [toma,toma,fijaCorona Y Z]
  change proyecta e g (redU Y a g) = proyecta e g (redU Z a g)
  have ht (j : ℕ) : (sumasFinitas j (Balance.motor Y).T).1.choose =
      (sumasFinitas j (Balance.motor Z).T).1.choose :=
    Finset.ext fun d => ((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 d).trans
      ((sumasFinitas j (Balance.motor Z).T).1.choose_spec.1 d).symm
  have h (I P : ℕ → Finset Diagrama) (hI : ∀ j, I j = P j) :
      proyecta e g ((s:ℂ)^g • ((∑ j ∈ range (a+1+3*g+1),
        ∑ d ∈ I j, diagrama Y d) + Raiz.lectura (corona Y) 0)) =
      proyecta e g ((s:ℂ)^g • ((∑ j ∈ range (a+1+3*g+1),
        ∑ d ∈ P j, diagrama Z d) + Raiz.lectura (corona Z) 0)) := by
    simp only [hI,map_smul,map_add,map_sum,mismoDiagrama Y Z,hc]
  exact h (fun j => (sumasFinitas j (Balance.motor Y).T).1.choose)
    (fun j => (sumasFinitas j (Balance.motor Z).T).1.choose) ht

theorem fijaV (a g : ℕ) (e : At) : redV Y a g e 0 g = redV Z a g e 0 g := by
  change proyecta e g (redV Y a g) = proyecta e g (redV Z a g)
  have ht (j : ℕ) : (sumasFinitas j (Balance.motor Y).T).2.choose =
      (sumasFinitas j (Balance.motor Z).T).2.choose :=
    Finset.ext fun d => ((sumasFinitas j (Balance.motor Y).T).2.choose_spec.1 d).trans
      ((sumasFinitas j (Balance.motor Z).T).2.choose_spec.1 d).symm
  have h (I P : ℕ → Finset Diagrama) (hI : ∀ j, I j = P j) :
      proyecta e g ((s:ℂ)^g • ∑ j ∈ range (a+1+3*g), ∑ d ∈ I (j+1), diagrama Y d) =
      proyecta e g ((s:ℂ)^g • ∑ j ∈ range (a+1+3*g), ∑ d ∈ P (j+1), diagrama Z d) := by
    simp only [hI,map_smul,map_sum,mismoDiagrama Y Z]
  exact h (fun j => (sumasFinitas j (Balance.motor Y).T).2.choose)
    (fun j => (sumasFinitas j (Balance.motor Z).T).2.choose) ht

end Constantes

section Recta

/-- Para cada jet se construye un nuevo camino afín. Sólo se usa su
primera derivada. No se exige que su extremo sea un tablero del proceso. -/
def recta (k : ℕ) (e : At) (z : ℂ) := Y.x e 0 + z * amplitud Y k e

theorem tangente (k i : ℕ) (hi : i ∈ L) :
    (∑ e ∈ ramaFila (catalogo n D) L i, amplitud Y k e) = 0 := by
  simp only [amplitud,← mul_sum]
  exact mul_eq_zero_of_right _ (margen Y i hi k)

theorem ramaAfin (k : ℕ) :
    ∃ (p' : ℕ) (B' K' r' : ℝ) (Z : DatosRama n s J p' b B' K' r' D L R C (recta Y k)),
      Z.x = recta Y k := by
  let A := ∑ e ∈ activos n D L, ‖amplitud Y k e‖
  have hA : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  let W := 1 + A * (s:ℝ)
  have hW : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have hs : (1:ℝ) ≤ s := by exact_mod_cast Y.hs
  have hK : 2 ≤ K+1 := by linarith [Y.hk]
  obtain ⟨u,t,hu,_⟩ := escalaComun hW hK (show (0:ℝ)<1 by norm_num)
  have hc (e) (he : e ∈ activos n D L) (z : ℂ) (hz : ‖z‖ = 1/64) :
      ‖recta Y k e z - recta Y k e 0‖ ≤ A := by
    simp only [recta,zero_mul,add_zero,add_sub_cancel_left,norm_mul,hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/64 ≤ 1)).trans
      (single_le_sum (f:=fun e => ‖amplitud Y k e‖) (fun _ _ => norm_nonneg _) he)
  refine ⟨t,W,K+1,u,⟨recta Y k,fun _ _ => 0,Y.hs,Y.hb,Y.hor,by linarith,
    Y.hn.trans ?_,Y.ht.trans ?_,Y.H,?_,?_,?_,?_,?_,hu,?_⟩,rfl⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro e he
    simp [recta,Y.ho e he]
  · intro i _
    exact analyticAt_const
  · intro e _ z
    simp
  · exact Filter.Eventually.of_forall fun z i hi => by
      simp only [recta,sum_add_distrib,← mul_sum,tangente Y k i hi,mul_zero,add_zero,
        margenEnCero Y.H Y.ho i hi]
  · refine ⟨by norm_num,by linarith,?_,?_,?_⟩
    · intro e _
      unfold recta
      fun_prop
    · intro i hi z hz
      refine (hc _ hi z hz).trans ?_
      unfold W
      nlinarith
    · intro e he _ z hz
      refine (hc _ he z hz).trans ((le_div_iff₀ (by linarith : (0:ℝ)<s)).mpr ?_)
      unfold W
      nlinarith
  · intro i
    norm_num

theorem deriva (k : ℕ) (hx : Z.x = recta Y k) (e : At) (he : e ∈ activos n D L) :
    amplitud Z 0 e = ((2*r':ℝ):ℂ) * amplitud Y k e := by
  have h : HasDerivAt (recta Y k e) (amplitud Y k e) 0 := by
    simpa only [one_mul,recta] using
      (((hasDerivAt_id' (0:ℂ)).mul_const (amplitud Y k e)).const_add (Y.x e 0))
  rw [amplitud,activa he,hx,escalon,jetSig,jetCero,dslope_same,h.deriv]
  simp

end Recta

section Lineales

theorem sectorU (hN : 0 < ordenInsercion J n) (j g : ℕ) :
    Ensamble.sector Y (sumasFinitas j (Balance.motor Y).T).1.choose 1 g = 0 := by
  have hv := fun d hd => (((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 d).mp hd).1
  rw [← Ensamble.agrega Y _ hv,ordenes,Lineal.reduce (Lineal.fisica Y) _ hv]
  exact ReinasUnion.Vacio.sinRedes Y hN j g

theorem sectorV (hN : 0 < ordenInsercion J n) (j g : ℕ) :
    Ensamble.sector Y (sumasFinitas j (Balance.motor Y).T).2.choose 1 g = 0 := by
  have hv := fun d hd => (((sumasFinitas j (Balance.motor Y).T).2.choose_spec.1 d).mp hd).1
  rw [← Ensamble.agrega Y _ hv,ordenes,Lineal.reduce (Lineal.fisica Y) _ hv]
  exact ReinasCierreDos.Marca.sinRedes Y hN j g

theorem trazaNula (hN : 0 < ordenInsercion J n) (g : ℕ) :
    evalua Y 0 g (Raiz.lectura (corona Y) 0) = 0 := by
  rw [← leeAbierta Y (abreCorona Y) 0 g 0 hN,← ReinasCierreDos.Productos.traza,
    leeDos,Nat.zero_add,Nat.add_zero,ReinasCierreDos.Productos.entrada,mul_zero]

theorem redNulaU (hN : 0 < ordenInsercion J n) (a g : ℕ) :
    evalua Y 0 g (redU Y a g) = 0 := by
  have hu (j : ℕ) : evalua Y 0 g
      (∑ d ∈ (sumasFinitas j (Balance.motor Y).T).1.choose, diagrama Y d) = 0 := by
    rw [← abreSector Y _ 0 g hN,Nat.zero_add,sectorU Y hN,mul_zero]
  unfold redU
  rw [map_smul,map_add,map_sum,trazaNula Y hN]
  simp only [hu,sum_const_zero,zero_add,smul_zero]

theorem redNulaV (hN : 0 < ordenInsercion J n) (a g : ℕ) :
    evalua Y 0 g (redV Y a g) = 0 := by
  have hv (j : ℕ) : evalua Y 0 g
      (∑ d ∈ (sumasFinitas j (Balance.motor Y).T).2.choose, diagrama Y d) = 0 := by
    rw [← abreSector Y _ 0 g hN,Nat.zero_add,sectorV Y hN,mul_zero]
  unfold redV
  rw [map_smul,map_sum]
  simp only [hv,sum_const_zero,smul_zero]

def saldoU (a g : ℕ) := fuenteU Y - redU Y a g
def saldoV (a g : ℕ) := fuenteV Y - redV Y a g

theorem planoU (hN : 0 < ordenInsercion J n) (a g : ℕ) :
    evalua Y 0 g (saldoU Y a g) = 0 := by
  rw [saldoU,map_sub,← componenteU,Interior.raizFisica,
      (ReinasEnlace.General.sinLineal Y g).1,redNulaU Y hN,sub_zero]

theorem planoV (hN : 0 < ordenInsercion J n) (a g : ℕ) :
    evalua Y 0 g (saldoV Y a g) = 0 := by
  rw [saldoV,map_sub,← componenteV,Interior.marcaFisica,Nat.zero_add,
      (ReinasEnlace.General.sinLineal Y g).2,redNulaV Y hN,mul_zero,sub_zero]

end Lineales

section Corte

/-- Una capa en el grado de la respuesta, con los dos pesos de la misma
rama. El segundo suma antes las amplitudes sobre la misma pareja axial. -/
def capa (x y k i g : ℕ) (F : Respuesta) : ℂ :=
  let I := interior n D L R C x y
  (∑ e ∈ I, amplitud Y k e * ReinasC2Radios.Wick.cambio R C F e i g) +
    ∑ z ∈ I.image (ReinasC2Radios.Wick.axial R C),
      (∑ e ∈ I with ReinasC2Radios.Wick.axial R C e = z, amplitud Y k e) *
        mixta R C x y F z i g

theorem porAtomo (x y k i g : ℕ) (F : Respuesta) :
    capa Y x y k i g F = ∑ e ∈ interior n D L R C x y,
      amplitud Y k e * mixta R C x y F e i g :=
  (ReinasC2Radios.Wick.dosRespuestas R C x y F _ _ i g).symm

theorem transporta (x y k g : ℕ) (F G : Respuesta)
    (hx : Z.x = recta Y k) (hf : ∀ e, F e 0 g = G e 0 g)
    (hz : evalua Z 0 g G = 0) :
    capa Y x y k 0 g F = 0 := by
  have hm (e : At) : mixta R C x y F e 0 g = mixta R C x y G e 0 g := by
    simp only [mixta,Pi.sub_apply,ReinasC2Campo.Marca.lineal,ReinasC2Campo.Marca.ajuste,hf]
  have hn : ((2*r':ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (by norm_num) Z.e.positiva).ne'
  apply mul_left_cancel₀ hn
  rw [mul_zero,← hz,← reduce Z x y,porAtomo,mul_sum,suma]
  refine sum_congr rfl fun e he => ?_
  rw [sum_range_one,← mul_assoc,← deriva Y Z k hx e (mem_filter.mp he).1,hm]
  rfl

/-- Se anula el extremo para cualquier jet, cualquier ancla y cualquier
longitud del catálogo, antes de sumar los demás grados de sitio. -/
theorem ultimoU (hN : 0 < ordenInsercion J n) (x y a k g : ℕ) :
    capa Y x y k 0 g (saldoU Y a g) = 0 := by
  obtain ⟨_,_,_,_,Z,hx⟩ := ramaAfin Y k
  apply transporta Y Z x y k g _ _ hx _ (planoU Z hN a g)
  intro e
  simp only [saldoU,Pi.sub_apply,fijoU Y Z,fijaU Y Z]

theorem ultimoV (hN : 0 < ordenInsercion J n) (x y a k g : ℕ) :
    capa Y x y k 0 g (saldoV Y a g) = 0 := by
  obtain ⟨_,_,_,_,Z,hx⟩ := ramaAfin Y k
  apply transporta Y Z x y k g _ _ hx _ (planoV Z hN a g)
  intro e
  simp only [saldoV,Pi.sub_apply,fijoV Y Z,fijaV Y Z]

def corta (a g : ℕ) (F : Respuesta) := ∑ k ∈ range a, capa Y 0 0 k (a-k) g F

theorem retira (a g : ℕ) (F : Respuesta) (h : capa Y 0 0 a 0 g F = 0) :
    vertical Y 0 0 a g F + ejes Y 0 0 a g F = corta Y a g F := by
  have hx : vertical Y 0 0 a g F + ejes Y 0 0 a g F =
      ∑ k ∈ range (a+1), capa Y 0 0 k (a-k) g F := by
    simp only [capa,vertical,ejes,sum_add_distrib]
  rw [hx,sum_range_succ,Nat.sub_self,h,add_zero]
  rfl

def Pendiente : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g → corta Y a g (saldoU Y a g) = 0) ∧
  (∀ a < N, ∀ g ≤ G, ¬ bajoV (a+1) g → corta Y a g (saldoV Y a g) = 0)

theorem compensa : Compensa Y ↔ Pendiente Y := by
  constructor
  · intro h
    constructor
    · intro a ha g hg hu
      rw [← retira Y a g _ (ultimoU Y (by omega) 0 0 a a g)]
      exact eq_neg_iff_add_eq_zero.mp (h.1 a ha g hg hu)
    · intro a ha g hg hv
      rw [← retira Y a g _ (ultimoV Y (by omega) 0 0 a a g)]
      exact eq_neg_iff_add_eq_zero.mp (h.2 a ha g hg hv)
  intro h
  constructor
  · intro a ha g hg hu
    apply eq_neg_iff_add_eq_zero.mpr
    exact (retira Y a g _ (ultimoU Y (by omega) 0 0 a a g)).trans (h.1 a ha g hg hu)
  · intro a ha g hg hv
    apply eq_neg_iff_add_eq_zero.mpr
    exact (retira Y a g _ (ultimoV Y (by omega) 0 0 a a g)).trans (h.2 a ha g hg hv)

end Corte
end
end ReinasC2Comparacion.Respuestas
