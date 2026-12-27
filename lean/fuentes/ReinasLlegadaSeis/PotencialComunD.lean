import ReinasLlegadaSeis.PotencialComunC

/-!
# Potencial común · Parte D. Determinante y lazos con masas complejas

`pcGram`, `pcSitios`, `pcAristas` y `pcLazos` son las definiciones de `LlegadaR6Meta` con masas complejas y el
lado t a la vista; con masas reales y t = `talla n L` coinciden con ellas por definición. Aquí van su
analiticidad en un parámetro y las cotas uniformes: O(1) para los lazos y O(t) para el logaritmo del
determinante.
-/

namespace ReinasLlegadaSeis
open Finset Metric ReinasInserta ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasMascara (cuatro cardCuatro)
open ReinasRefina (ejesF ejesC)
open ReinasMetas.Exterior (soporte viva tablero sitio Margen restringe separadas cardinal pocasLineas
  origenVivo)
open ReinasDiscos (extiendeCero proyeccion)
open ReinasDoble.Equilibrio (gramAxial filasC onceEntradas)
open ReinasFibras.Tubo (soporteGram renombra detSoporte nombres entradasInversa)
open ReinasRamas.Fisica (cambiaIndices bordeProy)
open ReinasCoste (Diagrama Puerto Fam Tablero)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n t : ℕ} {U : Atomos} {L : Finset ℕ} {Q : Finset ℕ → ℂ}

def pcGram (n : ℕ) (U : Atomos) (L : Finset ℕ) (t : ℕ) (Q : Finset ℕ → ℂ) :
    Matrix (soporte n L) (soporte n L) ℂ :=
  soporteGram n U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0

def pcSitios (n : ℕ) (U : Atomos) (L : Finset ℕ) (t : ℕ) (Q : Finset ℕ → ℂ) : SitiosZ (tablero n t L) :=
  fun F i j z => sitio (n:=n) U L (fun a _ => Q a) F i j () z

def pcAristas (n : ℕ) (U : Atomos) (L : Finset ℕ) (t : ℕ) (Q : Finset ℕ → ℂ) : AristasZ :=
  fun i j _ => extiendeCero (soporte n L)
    (1 - (pcGram n U L t Q)⁻¹ + proyeccion (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) t) i j

def pcLazos (J n : ℕ) (U : Atomos) (L : Finset ℕ) (t : ℕ) (Q : Finset ℕ → ℂ) : ℂ :=
  lazosZ (T:=tablero n t L) (pcSitios n U L t Q) (pcAristas n U L t Q) J 0

theorem pcGramReal (q : Finset ℕ → ℝ) : gramMasas n U L q = pcGram n U L (talla n L) fun a => (q a:ℂ) := rfl

theorem pcLazosReal (J : ℕ) (q : Finset ℕ → ℝ) :
    lazosMasas J n U L q = pcLazos J n U L (talla n L) fun a => (q a:ℂ) := rfl

section Analitica
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y₀ : E}

theorem pcConjuntoAnalitico {T : Tablero} {a : E → SitiosZ T} {d : E → AristasZ}
    (ha : ∀ F i j, AnalyticAt ℂ (fun y => a y F i j 0) y₀) (hd : ∀ i j, AnalyticAt ℂ (fun y => d y i j 0) y₀)
    (S : Finset Diagrama) : AnalyticAt ℂ (fun y => conjuntoZ (a y) (d y) S 0) y₀ := by
  have hp (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :
      AnalyticAt ℂ (fun y => parZ D pos lam mu (d y) p 0) y₀ := by
    unfold parZ
    cases D.tipo p <;> cases p.esNudo <;> cases (D.par p).esNudo <;>
      first | exact analyticAt_const | exact hd _ _ | exact analyticAt_const.mul (hd _ _)
  unfold conjuntoZ
  refine Finset.analyticAt_sum _ fun D _ => ?_
  unfold contraccionZ
  refine analyticAt_const.mul (Finset.analyticAt_sum _ fun pos _ => Finset.analyticAt_sum _ fun lam _ =>
    Finset.analyticAt_sum _ fun mu _ => ?_)
  unfold terminoZ
  exact analyticAt_const.mul ((Finset.analyticAt_prod _ fun _ _ => ha _ _ _).mul
    (Finset.analyticAt_prod _ fun _ _ => hp D pos lam mu _))

open ReinasUnica in
theorem pcLazosAnaliticos {T : Tablero} {a : E → SitiosZ T} {d : E → AristasZ}
    (ha : ∀ F i j, AnalyticAt ℂ (fun y => a y F i j 0) y₀) (hd : ∀ i j, AnalyticAt ℂ (fun y => d y i j 0) y₀)
    (J : ℕ) : AnalyticAt ℂ (fun y => lazosZ (a y) (d y) J 0) y₀ := by
  have hc (l : List ℕ) : AnalyticAt ℂ (fun y => cadenas (VZ (a y) (d y)) l 0) y₀ := by
    induction l with
    | nil => exact analyticAt_const
    | cons j l ih => exact (pcConjuntoAnalitico ha hd _).mul ih
  have hL (l : List (List ℕ)) :
      AnalyticAt ℂ (fun y => (l.map fun l => cadenas (VZ (a y) (d y)) l 0).sum) y₀ := by
    induction l with
    | nil => exact analyticAt_const
    | cons l L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hc l).add ih
  unfold lazosZ campoOrden
  refine Finset.analyticAt_sum _ fun j _ => ?_
  unfold filaCampo
  exact (pcConjuntoAnalitico ha hd _).add
    (Finset.analyticAt_sum _ fun p _ => analyticAt_const.mul (hL _))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : E → Matrix ι ι ℂ}

theorem pcDetAnalitico (h : ∀ i j, AnalyticAt ℂ (fun y => W y i j) y₀) :
    AnalyticAt ℂ (fun y => (W y).det) y₀ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_prod _ fun i _ => h (σ i) i)

theorem pcInversaAnalitica (h : ∀ i j, AnalyticAt ℂ (fun y => W y i j) y₀) (hn : (W y₀).det ≠ 0) (i j : ι) :
    AnalyticAt ℂ (fun y => (W y)⁻¹ i j) y₀ := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  refine ((pcDetAnalitico h).inv hn).mul (pcDetAnalitico (W:=fun y => (W y).updateRow j (Pi.single i 1)) ?_)
  intro a b
  by_cases ha : a = j
  · simp only [ha,Matrix.updateRow_self]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_ne ha] using h a b

variable {q : E → Finset ℕ → ℂ}

theorem pcGramAnalitico (h : ∀ a, AnalyticAt ℂ (fun y => q y a) y₀) (i j) :
    AnalyticAt ℂ (fun y => pcGram n U L t (q y) i j) y₀ := by
  unfold pcGram soporteGram ReinasDiscos.gramCorregida
  simp only [Matrix.add_apply]
  refine (Finset.analyticAt_sum _ fun a _ => ?_).add analyticAt_const
  refine (analyticAt_const.mul ?_).mul analyticAt_const
  unfold viva
  split_ifs
  · exact h a
  · exact analyticAt_const

/-- Los lazos son analíticos en el parámetro donde lo son las masas y la matriz es invertible. -/
theorem pcLazosParametro (h : ∀ a, AnalyticAt ℂ (fun y => q y a) y₀) (hn : (pcGram n U L t (q y₀)).det ≠ 0)
    (J : ℕ) : AnalyticAt ℂ (fun y => pcLazos J n U L t (q y)) y₀ := by
  refine pcLazosAnaliticos (T:=tablero n t L) ?_ ?_ J
  · intro F i j
    unfold pcSitios sitio
    split_ifs
    · exact h _
    · exact analyticAt_const
  · intro i j
    unfold pcAristas extiendeCero
    split_ifs with hi hj
    · simp only [Matrix.add_apply,Matrix.sub_apply]
      exact (analyticAt_const.sub (pcInversaAnalitica (fun i j => pcGramAnalitico h i j) hn _ _)).add
        analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const

end Analitica

section Cotas
variable {a b κ B H : ℝ}

/-- Control de los lazos desde la cota de las casillas y la del campo. -/
theorem pcControlBase (ht : 0 < t) (hκ : 1 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : (n:ℝ) ≤ κ*t)
    (hl : (L.card:ℝ) ≤ κ*t) (h1 : ∀ i j, ‖(1-(pcGram n U L t Q)⁻¹) i j‖ ≤ a/t)
    (h2 : ∀ i j : Fin n, cuatro i j ∈ fibrasFila U L → ‖Q (cuatro i j)‖ ≤ b/t) :
    ReinasRamas.Catalogo.Control (κ+a+b+1) (pcSitios n U L t Q) (pcAristas n U L t Q) 0 := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hK : κ ≤ κ+a+b+1 := by linarith
  have hK0 : 0 ≤ κ+a+b+1 := by linarith
  refine ⟨by linarith,show 1 ≤ (t:ℝ) by exact_mod_cast ht,hn.trans (mul_le_mul_of_nonneg_right hK ht'.le),
    fun F => (pocasLineas n hl F).trans (mul_le_mul_of_nonneg_right hK ht'.le),?_,?_⟩
  · intro F i j
    change ‖sitio (n:=n) U L (fun a _ => Q a) F i j () 0‖ ≤ (κ+a+b+1)/(t:ℝ)
    unfold sitio
    split_ifs with h
    · exact (h2 i j h).trans (div_le_div_of_nonneg_right (by linarith) ht'.le)
    · rw [norm_zero]
      positivity
  · intro i j
    change ‖extiendeCero (soporte n L) _ i j‖ ≤ (κ+a+b+1)/(t:ℝ)
    unfold extiendeCero
    split_ifs with hi hj
    · rw [Matrix.add_apply]
      refine (norm_add_le _ _).trans ((add_le_add (h1 _ _) (bordeProy _ _ _ _ _ _)).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) ht'.le
    all_goals rw [norm_zero]; positivity

/-- Con masas que equilibran, difusión e inversa acotada, valen el control de los lazos y la cota del
logaritmo del determinante. -/
theorem pcControl {D : Finset ℕ} (hU : U ⊆ catalogo n D) (H0 : FondoAxial U L (ejesF n L) (ejesC n L) t)
    (ht : 0 < t) (hκ : 1 ≤ κ) (hB : 1 ≤ B) (hH : 0 ≤ H) (hn : (n:ℝ) ≤ κ*t) (hl : (L.card:ℝ) ≤ κ*t)
    (hm : Margen U L (fun a _ => Q a) 0) (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖Q a‖ ≤ 5*B/t)
    (hd : (gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0).det ≠ 0)
    (hi : filasC (gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0)⁻¹ H) :
    ReinasRamas.Catalogo.Control (κ+H*(11*B)+5*B+1) (pcSitios n U L t Q) (pcAristas n U L t Q) 0 ∧
      (pcGram n U L t Q).det ≠ 0 ∧ |Real.log ‖(pcGram n U L t Q).det‖| ≤ κ*t*(1+κ*(11*B)+H) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hB0 := zero_le_one.trans hB
  have hκ0 := zero_le_one.trans hκ
  have hg := onceEntradas (ejesF n L) (ejesC n L) hU hm hB hf
  have hdet : (pcGram n U L t Q).det = (gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0).det :=
    detSoporte n H0 _ 0
  refine ⟨?_,by rw [hdet]; exact hd,?_⟩
  · refine pcControlBase ht hκ (by positivity) (by positivity) hn hl ?_ fun i j h =>
      hf _ h (by rw [cardCuatro]; decide)
    have h1 := entradasInversa hd (by positivity : 0 ≤ 11*B/t) hg hi
    rw [← renombra n H0 (fun a _ => Q a) 0] at h1
    have h2 := cambiaIndices _ _ h1
    intro i j
    exact (h2 i j).trans_eq (by ring)
  · rw [hdet]
    have hrow : filasC (gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0) (1+κ*(11*B)+H) := by
      intro i
      have h1 (j : L) : ‖gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0 i j‖ ≤
          (if i = j then 1 else 0) + 11*B/t := by
        have h2 := norm_sub_le ((1 : Matrix L L ℂ) i j)
          ((1-gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0) i j)
        rw [Matrix.sub_apply,sub_sub_cancel] at h2
        refine h2.trans (add_le_add ?_ ?_)
        · rw [Matrix.one_apply]
          split_ifs <;> simp
        · rw [← Matrix.sub_apply]
          exact hg i j
      refine (sum_le_sum fun j _ => h1 j).trans ?_
      rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      have h3 : (L.card:ℝ)*(11*B/t) ≤ κ*(11*B) := by
        refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
        field_simp
        ring
      linarith
    have hinv : filasC (gramAxial U L (ejesF n L) (ejesC n L) t (fun a _ => Q a) 0)⁻¹ (1+κ*(11*B)+H) := by
      intro i
      have : 0 ≤ κ*(11*B) := by positivity
      exact (hi i).trans (by linarith)
    have hc : 1 ≤ 1+κ*(11*B)+H := by
      have : 0 ≤ κ*(11*B) := by positivity
      linarith
    have h4 := pcLogDet hd hc hrow hinv ((Real.log_le_sub_one_of_pos (by linarith)).trans (sub_one_lt _).le)
    refine h4.trans ?_
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right hl (by linarith)

/-- Los lazos del fondo de torres están acotados. -/
theorem pcFondo (H0 : FondoAxial U L (ejesF n L) (ejesC n L) t) (ht : 0 < t) (hκ : 1 ≤ κ) (hn : (n:ℝ) ≤ κ*t)
    (hl : (L.card:ℝ) ≤ κ*t) (J : ℕ) :
    ‖pcLazos J n U L t (fun a => (precioOrigen (ejesF n L) (ejesC n L) t a:ℂ))‖ ≤
      ReinasRamas.Catalogo.precio (κ+1+0+1) J := by
  refine ReinasRamas.Catalogo.todos (pcControlBase ht hκ zero_le_one le_rfl hn hl ?_ ?_) J
  · have ht' : (0:ℝ) < t := by exact_mod_cast ht
    have ho : OrigenPlano U L (ejesF n L) (ejesC n L) t
        (fun a _ => (precioOrigen (ejesF n L) (ejesC n L) t a:ℂ)) := fun _ _ => rfl
    have hW : pcGram n U L t (fun a => (precioOrigen (ejesF n L) (ejesC n L) t a:ℂ)) =
        ReinasDiscos.matrizBase (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) t :=
      ReinasMetas.Exterior.fondoGram n H0 (origenVivo ho)
    have hinv := (ReinasDiscos.propiedadesUno ht' (ReinasDiscos.normaEjes (soporte n L) (soporte n (ejesF n L))
      (soporte n (ejesC n L)) (restringe n H0.filas) (restringe n H0.cols) (separadas n H0.separa)
      (by rw [cardinal,H0.nr]) (by rw [cardinal,H0.nc]))).2
    intro i j
    rw [hW,ReinasDiscos.matrizBase,hinv,sub_sub_cancel,Matrix.smul_apply,ReinasDiscos.proyUno,smul_eq_mul]
    have h1 (k : soporte n L) : ‖ReinasDiscos.unidadEjes (soporte n L) (soporte n (ejesF n L))
        (soporte n (ejesC n L)) k‖ ≤ 1 := by
      unfold ReinasDiscos.unidadEjes
      split_ifs <;> simp
    rw [norm_mul,norm_mul,norm_div,norm_one,Complex.norm_ofNat,norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ht'.le,Complex.norm_ofNat]
    have h2 : ‖ReinasDiscos.unidadEjes (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) j‖/(2*t) ≤
        1/(2*t) := div_le_div_of_nonneg_right (h1 j) (by positivity)
    have h3 := mul_le_mul (h1 i) h2 (by positivity) zero_le_one
    have h4 : 1/2*(1*(1/(2*(t:ℝ)))) ≤ 1/t := by
      rw [one_mul,← one_div_mul_one_div]
      have : 0 ≤ 1/(t:ℝ) := by positivity
      linarith
    linarith
  · intro i j _
    rw [ReinasRamas.Extremos.vacia]
    simp

end Cotas

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.pcLazosParametro
#print axioms ReinasLlegadaSeis.pcControl
#print axioms ReinasLlegadaSeis.pcFondo
