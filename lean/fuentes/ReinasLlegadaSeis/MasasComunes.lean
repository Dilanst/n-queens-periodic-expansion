import ReinasLlegadaSeis.ControlPotencial

/-!
# Lemas comunes a las pruebas

* `masasUnicas`: las masas equilibradas son únicas para pesos no negativos.
* `potDeMasas`: el potencial no depende de la elección; la entropía relativa es la suma de los potenciales de
  línea.
* `lazosReales`: con masas reales, `lazosMasas` es Σ_{j ≤ J} 𝓑_j del tablero con esas masas y su campo.
* `puntoEsBalance`: el valor en uno de `ReinasFibras.Tubo.potencial` es `potBalance` en las masas finales, sin
  calibre.
* `fisicoEsPotencial`: la definición coincide con el potencial del proceso físico en las máscaras exteriores.

Así las leyes L1, L3, L4 y L6 comparten definiciones ya enlazadas y sus pruebas no se esperan unas a otras.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasMetas.Exterior (soporte viva tablero sitio)
open ReinasDiscos (extiendeCero proyeccion)
open ReinasRamas.Extremos (cambia desdeContracciones contraccionReal vacia)
open ReinasFibras.Tubo (punto sitios aristas lazos localAccion detRama)
open ReinasCoste (Diagrama Fam)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n J : ℕ} {U : Atomos} {L : Finset ℕ} {w q q' : Finset ℕ → ℝ}

/-- Suma por átomos de un potencial de línea, leída por líneas. -/
theorem porLineas (h : Masas U w L q) (f : ℕ → ℝ) :
    ∑ a ∈ fibrasFila U L, q a * ∑ i ∈ a, f i = ∑ i ∈ L, f i := by
  have h1 : ∀ a ∈ fibrasFila U L, q a * ∑ i ∈ a, f i = ∑ i ∈ L, if i ∈ a then f i * q a else 0 := by
    intro a ha
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_filter.mp ha).2,mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_congr rfl h1,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h2 := h.eq i hi
  rw [ramaFila] at h2
  rw [← sum_filter,← mul_sum,h2,mul_one]

theorem masasUnicas (hw : ∀ a, 0 ≤ w a) (h : Masas U w L q) (h' : Masas U w L q') : q = q' := by
  obtain ⟨u,hu⟩ := h.dual
  obtain ⟨u',hu'⟩ := h'.dual
  let S := fun a => (q a - q' a) * ((∑ i ∈ a, u i) - ∑ i ∈ a, u' i)
  have hpos : ∀ a ∈ fibrasFila U L, 0 ≤ S a := by
    intro a ha
    change 0 ≤ (q a - q' a) * _
    rw [hu a ha,hu' a ha,← mul_sub,mul_assoc]
    refine mul_nonneg (hw a) ?_
    rcases le_total (∑ i ∈ a, u i) (∑ i ∈ a, u' i) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr h)
  have hz : ∑ a ∈ fibrasFila U L, S a = 0 := by
    have e : ∀ a, S a = (q a * ∑ i ∈ a, u i) - (q a * ∑ i ∈ a, u' i) -
        ((q' a * ∑ i ∈ a, u i) - q' a * ∑ i ∈ a, u' i) := fun a => by change _ * _ = _; ring
    simp only [e,sum_sub_distrib,porLineas h,porLineas h']
    ring
  funext a
  by_cases ha : a ∈ fibrasFila U L
  · have h0 := (sum_eq_zero_iff_of_nonneg hpos).mp hz a ha
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact sub_eq_zero.mp h1
    · rw [hu a ha,hu' a ha,sub_eq_zero.mp h1]
  · rw [h.fuera a ha,h'.fuera a ha]

theorem masasElegidas (hw : ∀ a, 0 ≤ w a) (h : Masas U w L q) : masasDe U w L = q := by
  have hex : ∃ q, Masas U w L q := ⟨q,h⟩
  rw [masasDe,dif_pos hex]
  exact masasUnicas hw hex.choose_spec h

/-- Valor del potencial en cualquier representación con potenciales de línea u. -/
theorem potDeMasas (hw : ∀ a, 0 ≤ w a) (h : Masas U w L q) {u : ℕ → ℝ}
    (hu : ∀ a ∈ fibrasFila U L, q a = w a * Real.exp (∑ i ∈ a, u i)) :
    potPesos J n U w L = potBalance J n U L q - ∑ i ∈ L, u i := by
  have e : ∑ a ∈ fibrasFila U L, q a * Real.log (q a / w a) = ∑ i ∈ L, u i := by
    rw [← porLineas h u]
    refine sum_congr rfl fun a ha => ?_
    rcases (hw a).eq_or_lt with h0 | h0
    · rw [hu a ha,← h0]
      simp
    · congr 1
      rw [hu a ha,mul_div_cancel_left₀ _ h0.ne',Real.log_exp]
  simp only [potPesos,masasElegidas hw h]
  rw [e]

/-! ## Los lazos con masas reales -/

theorem inversaReal {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    (Complex.ofRealHom.mapMatrix W)⁻¹ = Complex.ofRealHom.mapMatrix W⁻¹ := by
  by_cases h : IsUnit W.det
  · apply Matrix.inv_eq_left_inv
    rw [← map_mul,Matrix.nonsing_inv_mul _ h,map_one]
  · have h' : ¬ IsUnit (Complex.ofRealHom.mapMatrix W).det := by
      rw [← RingHom.map_det,isUnit_iff_ne_zero,not_not]
      rw [isUnit_iff_ne_zero,not_not] at h
      rw [h,map_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h,Matrix.nonsing_inv_apply_not_isUnit _ h',map_zero]

theorem signoReal (S A E : Finset Linea) (s : ℝ) (i j : S) :
    proyeccion S A E s i j = ((proyeccion S A E s i j).re : ℂ) := by
  have h (i : S) : ReinasDiscos.signoEjes S A E i = ((ReinasDiscos.signoEjes S A E i).re : ℂ) := by
    unfold ReinasDiscos.signoEjes
    split_ifs <;> simp
  symm
  rw [← Complex.conj_eq_iff_re]
  have hc (i : S) : conj (ReinasDiscos.signoEjes S A E i) = ReinasDiscos.signoEjes S A E i :=
    Complex.conj_eq_iff_re.mpr (h i).symm
  simp only [proyeccion,ReinasDiscos.proyUno,map_mul,map_div₀,hc,Complex.conj_ofReal,map_ofNat]

theorem gramReal (q : Finset ℕ → ℝ) : gramMasas n U L q =
    Complex.ofRealHom.mapMatrix (Matrix.of fun i j => (gramMasas n U L q i j).re) := by
  apply Matrix.ext
  intro i j
  change gramMasas n U L q i j = ((gramMasas n U L q i j).re : ℂ)
  symm
  rw [← Complex.conj_eq_iff_re]
  unfold gramMasas ReinasFibras.Tubo.soporteGram ReinasDiscos.gramCorregida
  simp only [Matrix.add_apply,map_add,map_sum,map_mul]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    have h1 (k : Linea) : conj (ReinasMetas.Exterior.columna n a k) = ReinasMetas.Exterior.columna n a k := by
      unfold ReinasMetas.Exterior.columna
      split_ifs <;> simp
    have h2 : conj (viva L (fun a _ => (q a : ℂ)) a 0) = viva L (fun a _ => (q a : ℂ)) a 0 := by
      unfold viva
      split_ifs <;> simp
    rw [h1,h1,h2]
  · exact Complex.conj_eq_iff_re.mpr (signoReal _ _ _ _ i j).symm

/-- El campo es real. -/
theorem aristasReales (q : Finset ℕ → ℝ) (i j : Linea) (z : ℂ) :
    aristasMasas n U L q i j z = ((aristasMasas n U L q i j 0).re : ℂ) := by
  change aristasMasas n U L q i j 0 = _
  unfold aristasMasas extiendeCero
  split
  · split
    · rename_i hi hj
      simp only [Matrix.add_apply,Matrix.sub_apply]
      rw [gramReal,inversaReal]
      have h1 : (1 : Matrix (soporte n L) (soporte n L) ℂ) ⟨i,hi⟩ ⟨j,hj⟩ =
          (((1 : Matrix (soporte n L) (soporte n L) ℂ) ⟨i,hi⟩ ⟨j,hj⟩).re : ℂ) := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      have h2 := signoReal (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) (talla n L)
        ⟨i,hi⟩ ⟨j,hj⟩
      rw [h1,h2]
      simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Complex.ofRealHom_eq_coe,Complex.add_re,
        Complex.sub_re,Complex.ofReal_re,Complex.ofReal_add,Complex.ofReal_sub]
    · simp
  · simp

/-- Tablero de las masas q: casillas de cuatro líneas y campo d. -/
def tableroMasas (n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : ReinasCoste.Tablero :=
  cambia (tablero n (talla n L) L)
    (fun i j => if ReinasMascara.cuatro i j ∈ fibrasFila U L then q (ReinasMascara.cuatro i j) else 0)
    (fun i j => (aristasMasas n U L q i j 0).re)

/-- Σ_{j ≤ J} 𝓑_j en las masas q. -/
def sumaMasas (J n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : ℝ :=
  ReinasCoste.B 0 (tableroMasas n U L q) + ∑ i : Fin J, ReinasCoste.B (i.val+1) (tableroMasas n U L q)

theorem lazosReales (q : Finset ℕ → ℝ) : lazosMasas J n U L q = (sumaMasas J n U L q : ℂ) := by
  refine desdeContracciones (tableroMasas n U L q) (fun G _ => ?_) J
  refine contraccionReal (T:=tablero n (talla n L) L) _ _ ?_ (fun i k => aristasReales q i k 0) G
  intro F i k
  unfold sitiosMasas sitio
  split_ifs <;> simp

theorem potReal (q : Finset ℕ → ℝ) : potBalance J n U L q =
    logUnif (talla n L) + ∑ a ∈ fibrasFila U L, (q a - masasFondo n L a) -
      (Real.log ‖(gramMasas n U L q).det‖ - Real.log 2)/2 +
      (sumaMasas J n U L q - sumaMasas J n U L (masasFondo n L)) := by
  rw [potBalance,lazosReales,lazosReales,← Complex.ofReal_sub,Complex.ofReal_re]

/-! ## El valor en uno de una rama -/

variable {s p : ℕ} {b B K r : ℝ} {R C D : Finset ℕ} {x : Finset ℕ → ℂ → ℂ}

theorem puntoEsBalance (Y : DatosRama n s J p b B K r D L R C x) (hr : R = ejesF n L) (hc : C = ejesC n L)
    (hq : ∀ a ∈ fibrasFila (catalogo n D) L, Y.x a 1 = (q a : ℂ)) :
    punto Y = ((potBalance J n (catalogo n D) L q : ℝ) : ℂ) - sumaCampo L Y.v 1 := by
  have hs : s = talla n L := by rw [← Y.H.nr,hr]; rfl
  subst hs
  subst hr
  subst hc
  have ho := Y.ho
  have hW (z : ℂ) (f : Finset ℕ → ℝ) (hf : ∀ a ∈ fibrasFila (catalogo n D) L, Y.x a z = (f a : ℂ)) :
      ReinasFibras.Tubo.soporteGram n (catalogo n D) L (ejesF n L) (ejesC n L) (talla n L) Y.x z =
        gramMasas n (catalogo n D) L f := by
    unfold gramMasas ReinasFibras.Tubo.soporteGram ReinasDiscos.gramCorregida
    congr 1
    funext i j
    refine sum_congr rfl fun a ha => ?_
    rw [ReinasMetas.Exterior.activa ha,ReinasMetas.Exterior.activa ha,hf a ha]
  have hsit (z : ℂ) (f : Finset ℕ → ℝ) (hf : ∀ a ∈ fibrasFila (catalogo n D) L, Y.x a z = (f a : ℂ))
      (F : Finset Fam) (i j : Fin n) : sitios Y F i j z =
        ((if ReinasMascara.cuatro i j ∈ fibrasFila (catalogo n D) L then f (ReinasMascara.cuatro i j)
          else 0 : ℝ) : ℂ) := by
    unfold sitios
    rw [Fintype.sum_unique]
    unfold sitio
    split_ifs with h
    · rw [ReinasMetas.Exterior.activa h,hf _ h,ho _ h,vacia]
      simp
    · simp
  have hlaz (z : ℂ) (f : Finset ℕ → ℝ) (hf : ∀ a ∈ fibrasFila (catalogo n D) L, Y.x a z = (f a : ℂ)) :
      lazosZ (sitios Y) (aristas Y) J z = (sumaMasas J n (catalogo n D) L f : ℂ) := by
    refine desdeContracciones (tableroMasas n (catalogo n D) L f) (fun G _ => ?_) J
    refine contraccionReal (T:=techoTablero (tablero n (talla n L) L) K) _ _ (hsit z f hf) ?_ G
    intro i k
    rw [← aristasReales f i k z]
    unfold aristas aristasMasas
    rw [hW z f hf]
  have h0 : ∀ a ∈ fibrasFila (catalogo n D) L, Y.x a 0 = (masasFondo n L a : ℂ) := fun a ha => ho a ha
  have hacc : localAccion Y 1 - localAccion Y 0 =
      ((∑ a ∈ fibrasFila (catalogo n D) L, (q a - masasFondo n L a) : ℝ) : ℂ) := by
    unfold localAccion
    rw [ReinasFibras.Tubo.activaAccion,ReinasFibras.Tubo.activaAccion,← sum_sub_distrib,Complex.ofReal_sum]
    exact sum_congr rfl fun a ha => by rw [hq a ha,h0 a ha,Complex.ofReal_sub]
  rw [punto,hacc,lazos,hlaz 1 q hq,hlaz 0 _ h0,detRama,hW 1 q hq,potReal,logPlano,logUnif]
  push_cast
  ring

/-! ## Contraste de la definición con el potencial físico -/

open ReinasRefina ReinasMetas.Exterior ReinasConjunto ReinasFila.Fisico in
/-- En una máscara exterior con sus masas de Poisson, `potPesos` con pesos unidad es el potencial del proceso
físico. Es la ley L2 sin oblicuas muertas, con las pruebas ya hechas de `Extremos.puntoFisico`. -/
theorem fisicoEsPotencial {j : ℕ} {A : ℝ} {Z : MotoresFila n s j J p b B K r L}
    (h : ReinasFibras.Tubo.Listo Z.padre A) (hx : Z.padre.x = via n s L) (hw : PesosFila n s L B) :
    potencialMascara Λlazos J n L s = potPesos J n (catalogo n L)
      (fun a => if a ∈ ReinasTrayecto.atomos n L then 1 else 0) L := by
  obtain ⟨u,hu⟩ := hw.dual
  let q := fun a => if a ∈ ReinasTrayecto.atomos n L then masaPoisson n L a else 0
  have hsub : ReinasTrayecto.atomos n L ⊆ fibrasFila (catalogo n L) L := soportePadre n L
  have hq : ∀ a ∈ fibrasFila (catalogo n L) L, Z.padre.x a 1 = (q a : ℂ) := by
    intro a _
    rw [hx]
    simp only [via,ReinasCorrespondencia.recorrido,sub_self,zero_mul,one_mul,zero_add,q]
    split_ifs <;> simp
  have hu' : ∀ a ∈ fibrasFila (catalogo n L) L, q a =
      (if a ∈ ReinasTrayecto.atomos n L then (1:ℝ) else 0) * Real.exp (∑ i ∈ a, u i) := by
    intro a _
    simp only [q]
    split_ifs with ha
    · rw [hu a ha,one_mul]
    · rw [zero_mul]
  have hm : Masas (catalogo n L) (fun a => if a ∈ ReinasTrayecto.atomos n L then 1 else 0) L q := by
    refine ⟨fun a ha => if_neg fun h => ha (hsub h),⟨u,hu'⟩,fun i hi => ?_⟩
    rw [← hw.eq i hi]
    symm
    refine Eq.trans (sum_congr rfl fun a ha => (if_pos (mem_filter.mp ha).1).symm) (sum_subset ?_ ?_)
    · intro a ha
      exact mem_filter.mpr ⟨hsub (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    · intro a ha hn
      exact if_neg fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp ha).2⟩)
  have h1 := ReinasRamas.Extremos.puntoFisico h hw (Subset.refl L) rfl rfl hu
  have h2 := puntoEsBalance Z.padre rfl rfl hq
  have h3 : sumaCampo L Z.padre.v 1 = 0 := by simp [sumaCampo,Z.padreCero]
  rw [h3,sub_zero,h1] at h2
  have h4 : potencialMascara Λlazos J n L s + ∑ i ∈ L, u i = potBalance J n (catalogo n L) L q := by
    exact_mod_cast h2
  rw [potDeMasas (fun a => by split_ifs <;> norm_num) hm hu',← h4]
  ring

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.potDeMasas
#print axioms ReinasLlegadaSeis.puntoEsBalance
#print axioms ReinasLlegadaSeis.fisicoEsPotencial
