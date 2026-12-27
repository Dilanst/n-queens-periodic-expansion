import ReinasLlegadaSeis.ExtremosCaraA

/-!
# Extremos de la cara, parte B: encaje de máscaras e invariancia del potencial

* `ecMat`: la matriz W = G + Π en las líneas de la máscara, con números reales.
* `ecFormula`: `potBalance` en función de la suma de masas, el determinante de `ecMat` y Σ 𝓑_j; el fondo de
  torres sólo aporta una constante que depende de la talla.
* `EcEncaje`: una máscara con masas dentro de otra; las líneas nuevas son oblicuas con una vacante de masa uno.
* `ecInvariante`: con determinante no nulo, un encaje conserva `potBalance` si conserva Σ 𝓑_j.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasRefina (ejesF ejesC)
open ReinasRamas.Extremos
open ReinasMetas.Exterior (soporte viva tablero sitio nombre columna pertenece leeColumna inyectivo)
open ReinasDiscos (extiendeCero proyeccion proyUno signoEjes)
open ReinasFibras.Tubo (nombres)
open ReinasConjunto (torresLazos campoTorres)
open ReinasCoste (Fam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n J : ℕ} {U : Atomos} {L : Finset ℕ} {q : Finset ℕ → ℝ}

/-! ## La matriz W con números reales -/

/-- Signo de una línea: uno en las filas, menos uno en las columnas y cero en las oblicuas. -/
def ecSig (n k : ℕ) : ℝ := if k < n then 1 else if k < 2*n then -1 else 0

def ecMat (n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : Matrix L L ℝ := fun i j =>
  (∑ a ∈ fibrasFila U L, q a * (if i.1 ∈ a ∧ j.1 ∈ a then 1 else 0)) + ecSig n i * ecSig n j / (2*(talla n L:ℝ))

/-- El campo d = I − W⁻¹ + Π en las líneas de la máscara. -/
def ecCampo (n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) (i j : L) : ℝ :=
  (if i = j then 1 else 0) - (ecMat n U L q)⁻¹ i j + ecSig n i * ecSig n j / (2*(talla n L:ℝ))

theorem ecSigno (i : L) : signoEjes (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L))
    (nombres n L i) = (ecSig n i : ℂ) := by
  change (if nombre n i ∈ soporte n (ejesF n L) then (1:ℂ)
    else if nombre n i ∈ soporte n (ejesC n L) then -1 else 0) = _
  simp only [pertenece,ejesF,ejesC,enFilas,enColumnas,i.2,true_and,ecSig]
  by_cases h : i.1 < n
  · simp [h]
  · by_cases h' : i.1 < 2*n <;> simp [h,h',Nat.le_of_not_lt h]

theorem ecProyeccion (i j : L) : proyeccion (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L))
    (talla n L) (nombres n L i) (nombres n L j) = ((ecSig n i * ecSig n j / (2*(talla n L:ℝ)) : ℝ) : ℂ) := by
  simp only [proyeccion,proyUno,ecSigno]
  push_cast
  ring

theorem ecGram (q : Finset ℕ → ℝ) : (gramMasas n U L q).submatrix (nombres n L) (nombres n L) =
    Complex.ofRealHom.mapMatrix (ecMat n U L q) := by
  apply Matrix.ext
  intro i j
  change (∑ a ∈ fibrasFila U L, columna n a (nombre n i) * viva L (fun a _ => (q a : ℂ)) a 0 *
    columna n a (nombre n j)) + proyeccion (soporte n L) _ _ _ (nombres n L i) (nombres n L j) =
      ((ecMat n U L q i j : ℝ) : ℂ)
  rw [ecProyeccion,ecMat,Complex.ofReal_add,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [ReinasMetas.Exterior.activa ha,leeColumna,leeColumna]
  by_cases h1 : i.1 ∈ a <;> by_cases h2 : j.1 ∈ a <;> simp [h1,h2]

theorem ecDet (q : Finset ℕ → ℝ) : (gramMasas n U L q).det = ((ecMat n U L q).det : ℂ) := by
  rw [← Matrix.det_submatrix_equiv_self (nombres n L),ecGram,← RingHom.map_det]
  rfl

theorem ecArista (q : Finset ℕ → ℝ) (i j : L) (z : ℂ) :
    aristasMasas n U L q (nombre n i) (nombre n j) z = (ecCampo n U L q i j : ℂ) := by
  have hi : nombre n i ∈ soporte n L := (pertenece n i L).mpr i.2
  have hj : nombre n j ∈ soporte n L := (pertenece n j L).mpr j.2
  have hinv : (gramMasas n U L q)⁻¹ (nombres n L i) (nombres n L j) = (((ecMat n U L q)⁻¹ i j : ℝ) : ℂ) := by
    have h := congrArg (fun W : Matrix L L ℂ => W⁻¹ i j) (ecGram (n:=n) (U:=U) (L:=L) q)
    simp only [Matrix.inv_submatrix_equiv,inversaReal] at h
    exact h
  unfold aristasMasas extiendeCero
  rw [dif_pos hi,dif_pos hj]
  change (1 : Matrix (soporte n L) (soporte n L) ℂ) (nombres n L i) (nombres n L j) -
    (gramMasas n U L q)⁻¹ (nombres n L i) (nombres n L j) +
    proyeccion (soporte n L) _ _ _ (nombres n L i) (nombres n L j) = _
  rw [hinv,ecProyeccion,Matrix.one_apply,ecCampo,Complex.ofReal_add,Complex.ofReal_sub]
  congr 2
  by_cases h : i = j
  · simp [h]
  · simp [h]

theorem ecFuera (q : Finset ℕ → ℝ) {l k : Linea} (h : l ∉ soporte n L ∨ k ∉ soporte n L) (z : ℂ) :
    aristasMasas n U L q l k z = 0 := by
  unfold aristasMasas extiendeCero
  rcases h with h|h
  · rw [dif_neg h]
  · split <;> simp [h]

/-! ## El fondo de torres -/

theorem ecSumaLineas {w : Finset ℕ → ℝ} (h : ∀ i ∈ L, ∑ a ∈ ramaFila U L i, w a = 1) (f : ℕ → ℝ) :
    ∑ a ∈ fibrasFila U L, w a * ∑ i ∈ a, f i = ∑ i ∈ L, f i := by
  have h1 : ∀ a ∈ fibrasFila U L, w a * ∑ i ∈ a, f i = ∑ i ∈ L, if i ∈ a then f i * w a else 0 := by
    intro a ha
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_filter.mp ha).2,mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl h1,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h2 := h i hi
  rw [ramaFila] at h2
  rw [← sum_filter,← mul_sum,h2,mul_one]

variable (H : FondoAxial U L (ejesF n L) (ejesC n L) (talla n L))
include H

theorem ecSumaFondo : ∑ a ∈ fibrasFila U L, masasFondo n L a = (L.card:ℝ) - talla n L := by
  let f (i : ℕ) : ℝ := 1 - if i ∈ ejesF n L then 1 else 0
  have hm : ∀ i ∈ L, ∑ a ∈ ramaFila U L i, masasFondo n L a = 1 := by
    intro i hi
    have h : ∑ a ∈ ramaFila U L i, (masasFondo n L a : ℂ) = 1 := ReinasMetas.Exterior.margenEnCero H
      (x:=fun a _ => (masasFondo n L a : ℂ)) (fun _ _ => rfl) i hi
    exact_mod_cast h
  have hf : ∑ i ∈ L, f i = (L.card:ℝ) - talla n L := by
    have hi : L.filter (fun i => i ∈ ejesF n L) = ejesF n L := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun h => H.filas h)
    simp only [f,sum_sub_distrib,← sum_filter,hi,sum_const,nsmul_eq_mul,mul_one,H.nr]
  rw [← hf,← ecSumaLineas hm f]
  refine sum_congr rfl fun a ha => ?_
  by_cases h : masasFondo n L a = 0
  · rw [h,zero_mul]
  rcases precioNoCero h with ⟨i,hi,k,hk,rfl⟩|⟨i,hi,_,rfl⟩
  · have hr : k ∉ ejesF n L := fun h => disjoint_left.mp H.separa h hk
    have hn : i ≠ k := fun h => hr (h ▸ hi)
    norm_num [f,hi,hr,hn]
  · simp [f,hi]

/-- Las contracciones del fondo de torres sólo dependen de la talla. -/
theorem ecLazosFondo (hs : 0 < talla n L) (j : ℕ) : ReinasCoste.B j (tableroMasas n U L (masasFondo n L)) =
    ReinasCoste.B j (torresLazos (talla n L)) := by
  have hs' : (0:ℝ) < talla n L := by exact_mod_cast hs
  have ho : OrigenPlano U L (ejesF n L) (ejesC n L) (talla n L) (fun a _ => (masasFondo n L a : ℂ)) :=
    fun _ _ => rfl
  have hn := ReinasDiscos.normaEjes (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L))
    (ReinasMetas.Exterior.restringe n H.filas) (ReinasMetas.Exterior.restringe n H.cols)
    (ReinasMetas.Exterior.separadas n H.separa)
    (show ((soporte n (ejesF n L)).card:ℝ) = talla n L by rw [ReinasMetas.Exterior.cardinal,H.nr])
    (by rw [ReinasMetas.Exterior.cardinal,H.nc])
  have hinv := (ReinasDiscos.propiedadesUno hs' hn).2
  have hg : gramMasas n U L (masasFondo n L) = ReinasDiscos.matrizBase (soporte n L)
      (soporte n (ejesF n L)) (soporte n (ejesC n L)) (talla n L) :=
    ReinasMetas.Exterior.fondoGram n H (ReinasMetas.Exterior.origenVivo ho)
  have hP : Plano (tableroMasas n U L (masasFondo n L)) (talla n L) := by
    refine ⟨fun i k => ?_,rfl,cuentaVivas H,?_⟩
    · change (if ReinasMascara.cuatro (i : Fin n) k ∈ fibrasFila U L
        then masasFondo n L (ReinasMascara.cuatro (i : Fin n) k) else 0) = 0
      rw [masasFondo,vacia,ite_self]
    · intro l k hl hk
      have hi := (vivaEnTablero (n:=n) (s:=talla n L) (L:=L) l).mp hl
      have hk := (vivaEnTablero (n:=n) (s:=talla n L) (L:=L) k).mp hk
      change (aristasMasas n U L (masasFondo n L) l k 0).re = campoTorres (talla n L) l k
      have h : aristasMasas n U L (masasFondo n L) l k 0 = (campoTorres (talla n L) l k : ℂ) := by
        unfold aristasMasas
        rw [hg,ReinasDiscos.matrizBase,hinv,sub_sub_cancel]
        simp only [extiendeCero,dif_pos hi,dif_pos hk,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
          proyeccion,proyUno,signoEjes,ReinasDiscos.unidadEjes,mem_union,filaSoporte hi,filaSoporte hk,
          columnaSoporte hi,columnaSoporte hk,Complex.ofReal_natCast]
        exact formulaCampo (talla n L) l k
      rw [h,Complex.ofReal_re]
  exact ecSumas (fun G hv => valorPlano hP (torresPlano (talla n L)) hv) j

/-- Constante del fondo de torres. -/
def ecFondoLazos (J s : ℕ) : ℝ :=
  ReinasCoste.B 0 (torresLazos s) + ∑ i : Fin J, ReinasCoste.B (i.val+1) (torresLazos s)

theorem ecFormula (hs : 0 < talla n L) (q : Finset ℕ → ℝ) : potBalance J n U L q =
    logUnif (talla n L) + ((∑ a ∈ fibrasFila U L, q a) - ((L.card:ℝ) - talla n L)) -
      (Real.log |(ecMat n U L q).det| - Real.log 2)/2 + (sumaMasas J n U L q - ecFondoLazos J (talla n L)) := by
  rw [potReal,sum_sub_distrib,ecSumaFondo H,ecDet,Complex.norm_real,Real.norm_eq_abs]
  congr 2
  unfold sumaMasas ecFondoLazos
  simp only [ecLazosFondo H hs]

omit H

/-! ## Encajes -/

/-- La máscara 1 con masas q₁ está dentro de la máscara 2, con sus líneas nombradas por e. Las líneas nuevas
son oblicuas y sólo tienen una vacante de masa uno. -/
structure EcEncaje (n₁ : ℕ) (U₁ : Atomos) (L₁ : Finset ℕ) (q₁ : Finset ℕ → ℝ)
    (n₂ : ℕ) (U₂ : Atomos) (L₂ : Finset ℕ) (q₂ : Finset ℕ → ℝ) (e : ℕ → ℕ) : Prop where
  iny : Set.InjOn e (L₁ : Set ℕ)
  va : ∀ i ∈ L₁, e i ∈ L₂
  fila : ∀ i ∈ L₁, e i < n₂ ↔ i < n₁
  col : ∀ i ∈ L₁, e i < 2*n₂ ↔ i < 2*n₁
  resto : ∀ v ∈ L₂, v ∉ L₁.image e → 2*n₂ ≤ v
  suma : ∀ φ : Finset ℕ → ℝ, ∑ a ∈ fibrasFila U₂ L₂, q₂ a * φ a =
    ∑ a ∈ fibrasFila U₁ L₁, q₁ a * φ (a.image e) + ∑ v ∈ L₂ \ L₁.image e, φ {v}

variable {n₁ n₂ : ℕ} {U₁ U₂ : Atomos} {L₁ L₂ : Finset ℕ} {q₁ q₂ : Finset ℕ → ℝ} {e : ℕ → ℕ}
  (E : EcEncaje n₁ U₁ L₁ q₁ n₂ U₂ L₂ q₂ e)
include E

theorem ecImagen {a : Finset ℕ} (ha : a ⊆ L₁) {i : ℕ} (hi : i ∈ L₁) : e i ∈ a.image e ↔ i ∈ a := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := mem_image.mp h
    exact E.iny (mem_coe.mpr (ha hj)) (mem_coe.mpr hi) h ▸ hj
  · exact mem_image_of_mem e

theorem ecTalla : talla n₂ L₂ = talla n₁ L₁ := by
  have h : ejesF n₂ L₂ = (ejesF n₁ L₁).image e := by
    ext k
    rw [ejesF,enFilas,mem_image]
    constructor
    · rintro ⟨hk,hn⟩
      by_contra hno
      have : k ∉ L₁.image e := by
        intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact hno ⟨i,enFilas.mpr ⟨hi,(E.fila i hi).mp hn⟩,rfl⟩
      have := E.resto k hk this
      omega
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨h1,h2⟩ := enFilas.mp hi
      exact ⟨E.va i h1,(E.fila i h1).mpr h2⟩
  rw [talla,h,card_image_of_injOn (E.iny.mono fun i hi => (enFilas.mp (mem_coe.mp hi)).1),talla]

theorem ecSg {i : ℕ} (hi : i ∈ L₁) : ecSig n₂ (e i) = ecSig n₁ i := by
  unfold ecSig
  rw [if_congr (E.fila i hi) rfl (if_congr (E.col i hi) rfl rfl)]

theorem ecSgNueva {v : ℕ} (hv : v ∈ L₂) (h : v ∉ L₁.image e) : ecSig n₂ v = 0 := by
  have := E.resto v hv h
  unfold ecSig
  rw [if_neg (by omega),if_neg (by omega)]

/-- La inclusión de líneas entre las dos matrices. -/
def ecLinea (i : L₁) : L₂ := ⟨e i,E.va i i.2⟩

theorem ecEntradaVieja (i j : L₁) :
    ecMat n₂ U₂ L₂ q₂ (ecLinea E i) (ecLinea E j) = ecMat n₁ U₁ L₁ q₁ i j := by
  unfold ecMat
  rw [E.suma (fun a => if (ecLinea E i).1 ∈ a ∧ (ecLinea E j).1 ∈ a then 1 else 0),ecTalla E]
  change _ + ecSig n₂ (e i) * ecSig n₂ (e j) / _ = _
  rw [ecSg E i.2,ecSg E j.2]
  congr 1
  have h0 : ∑ v ∈ L₂ \ L₁.image e,
      (if (ecLinea E i).1 ∈ ({v} : Finset ℕ) ∧ (ecLinea E j).1 ∈ ({v} : Finset ℕ) then (1:ℝ) else 0) = 0 := by
    refine sum_eq_zero fun v hv => if_neg fun h => (mem_sdiff.mp hv).2 ?_
    exact mem_singleton.mp h.1 ▸ mem_image_of_mem e i.2
  rw [h0,add_zero]
  refine sum_congr rfl fun a ha => ?_
  have h := (mem_filter.mp ha).2
  exact congrArg _ (if_congr (and_congr (ecImagen E h i.2) (ecImagen E h j.2)) rfl rfl)

theorem ecEntradaNueva {v : L₂} (hv : v.1 ∉ L₁.image e) (l : L₂) :
    ecMat n₂ U₂ L₂ q₂ v l = (if v = l then 1 else 0) ∧ ecMat n₂ U₂ L₂ q₂ l v = if l = v then 1 else 0 := by
  have hz {a : Finset ℕ} (ha : a ∈ fibrasFila U₁ L₁) : v.1 ∉ a.image e :=
    fun h => hv (image_subset_image (mem_filter.mp ha).2 h)
  have hm : v.1 ∈ L₂ \ L₁.image e := mem_sdiff.mpr ⟨v.2,hv⟩
  constructor
  · unfold ecMat
    rw [E.suma (fun a => if v.1 ∈ a ∧ l.1 ∈ a then 1 else 0),ecSgNueva E v.2 hv,zero_mul,zero_div,add_zero,
      sum_eq_zero fun a ha => by rw [if_neg fun h => hz ha h.1,mul_zero],zero_add]
    rw [sum_eq_single_of_mem v.1 hm fun w _ hw => if_neg fun h => hw (mem_singleton.mp h.1).symm]
    simp [Subtype.ext_iff,eq_comm]
  · unfold ecMat
    rw [E.suma (fun a => if l.1 ∈ a ∧ v.1 ∈ a then 1 else 0),ecSgNueva E v.2 hv,mul_zero,zero_div,add_zero,
      sum_eq_zero fun a ha => by rw [if_neg fun h => hz ha h.2,mul_zero],zero_add]
    rw [sum_eq_single_of_mem v.1 hm fun w _ hw => if_neg fun h => hw (mem_singleton.mp h.2).symm]
    simp [Subtype.ext_iff]

theorem ecNueva {k : L₂} : (∀ i : L₁, ecLinea E i ≠ k) ↔ k.1 ∉ L₁.image e := by
  constructor
  · intro h hk
    obtain ⟨i,hi,he⟩ := mem_image.mp hk
    exact h ⟨i,hi⟩ (Subtype.ext he)
  · intro h i he
    exact h (he ▸ mem_image_of_mem e i.2)

theorem ecInyLinea : Function.Injective (ecLinea E) := fun i j h =>
  Subtype.ext (E.iny (mem_coe.mpr i.2) (mem_coe.mpr j.2) (congrArg Subtype.val h))

theorem ecDetIgual : (ecMat n₂ U₂ L₂ q₂).det = (ecMat n₁ U₁ L₁ q₁).det :=
  (ecBloque (ecLinea E) (ecInyLinea E) _ _ (ecEntradaVieja E)
    (fun _ hk l => ecEntradaNueva E ((ecNueva E).mp hk) l)).1

theorem ecCampoViejo (hd : (ecMat n₁ U₁ L₁ q₁).det ≠ 0) (i j : L₁) :
    ecCampo n₂ U₂ L₂ q₂ (ecLinea E i) (ecLinea E j) = ecCampo n₁ U₁ L₁ q₁ i j := by
  have h := ((ecBloque (ecLinea E) (ecInyLinea E) _ _ (ecEntradaVieja E)
    (fun _ hk l => ecEntradaNueva E ((ecNueva E).mp hk) l)).2 hd).1 i j
  unfold ecCampo
  rw [h,ecTalla E]
  change _ + ecSig n₂ (e i) * ecSig n₂ (e j) / _ = _
  rw [ecSg E i.2,ecSg E j.2]
  congr 2
  exact if_congr (ecInyLinea E).eq_iff rfl rfl

theorem ecCampoNuevo (hd : (ecMat n₁ U₁ L₁ q₁).det ≠ 0) {v : L₂} (hv : v.1 ∉ L₁.image e) (l : L₂) :
    ecCampo n₂ U₂ L₂ q₂ v l = 0 ∧ ecCampo n₂ U₂ L₂ q₂ l v = 0 := by
  have h := ((ecBloque (ecLinea E) (ecInyLinea E) _ _ (ecEntradaVieja E)
    (fun _ hk l => ecEntradaNueva E ((ecNueva E).mp hk) l)).2 hd).2 v ((ecNueva E).mpr hv) l
  unfold ecCampo
  rw [h.1,h.2,ecSgNueva E v.2 hv]
  simp

/-- Un encaje conserva el potencial en cuanto conserva la suma de las contracciones. -/
theorem ecInvariante (H₁ : FondoAxial U₁ L₁ (ejesF n₁ L₁) (ejesC n₁ L₁) (talla n₁ L₁))
    (H₂ : FondoAxial U₂ L₂ (ejesF n₂ L₂) (ejesC n₂ L₂) (talla n₂ L₂)) (hs : 0 < talla n₁ L₁)
    (hB : ∀ j, ReinasCoste.B j (tableroMasas n₂ U₂ L₂ q₂) = ReinasCoste.B j (tableroMasas n₁ U₁ L₁ q₁)) :
    potBalance J n₂ U₂ L₂ q₂ = potBalance J n₁ U₁ L₁ q₁ := by
  have ht := ecTalla E
  have hsum : ∑ a ∈ fibrasFila U₂ L₂, q₂ a = ∑ a ∈ fibrasFila U₁ L₁, q₁ a + ((L₂.card:ℝ) - L₁.card) := by
    have h := E.suma fun _ => 1
    have hc : (L₁.image e).card = L₁.card := card_image_of_injOn E.iny
    have hsub : L₁.image e ⊆ L₂ := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact E.va i hi
    simp only [mul_one,sum_const,nsmul_eq_mul,card_sdiff hsub,hc] at h
    rw [h,Nat.cast_sub (hc ▸ card_le_card hsub)]
  have hS : sumaMasas J n₂ U₂ L₂ q₂ = sumaMasas J n₁ U₁ L₁ q₁ := by
    unfold sumaMasas
    simp only [hB]
  rw [ecFormula H₂ (ht ▸ hs),ecFormula H₁ hs,hsum,ecDetIgual E,hS,ht]
  ring

end
end ReinasLlegadaSeis
