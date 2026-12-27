import ReinasRamas.Complejo

namespace ReinasRamas.Fisica
open Finset Filter Topology ReinasFirmada ReinasMetas.Exterior ReinasRefina
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasDiscos ReinasDoble.Equilibrio ReinasFibras.Tubo
open ReinasFila.Fisico ReinasComponentes
open ReinasTrayecto hiding soporte
open ReinasMascara (cardCuatro)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

variable {n s s₀ j p J : ℕ} {L R C D : Finset ℕ} {A B b K r : ℝ}
  {z : ℂ}

theorem cambiaIndices {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (W : Matrix κ κ ℂ)
    (h : ∀ i j, ‖(1-(W.submatrix e e)⁻¹) i j‖ ≤ A) :
    ∀ i j, ‖(1-W⁻¹) i j‖ ≤ A := by
  intro i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simpa only [Matrix.inv_submatrix_equiv,Matrix.sub_apply,Matrix.one_apply,
    Matrix.submatrix_apply,Equiv.apply_eq_iff_eq] using h i j

theorem bordeProy (S F G : Finset ReinasExtraccion.Linea) (i j : S) (s : ℕ) :
    ‖proyeccion S F G s i j‖ ≤ 1/(s:ℝ) := by
  have h (u : S) : ‖signoEjes S F G u‖ ≤ 1 := by
    unfold signoEjes
    split_ifs <;> simp
  simp only [proyeccion,proyUno,norm_div,norm_mul,Complex.norm_real,Complex.norm_ofNat,
    Real.norm_eq_abs,Nat.abs_cast]
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul (h i) (h j) (norm_nonneg _) zero_le_one)
    (by positivity : 0 ≤ 2*(s:ℝ))).trans ?_
  rw [mul_one]
  by_cases h : s = 0
  · simp [h]
  · exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast Nat.pos_of_ne_zero h) (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)])

theorem origen {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (hh : Listo Y A) (hw : PesosFila n s₀ D B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : s ≤ s₀) (hL : L ⊆ D)
    (hm : ∀ t, Margen (catalogo n D) D (via n s₀ D) t)
    (hz : z ∈ tubo r) (ht : z ∈ entorno A)
    (a) (ha : a ∈ fibrasFila (catalogo n D) L) (ht' : 1 < a.card) :
    ‖Y.x a z‖ ≤ 5*(2*B)/s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast Y.hs
  have hb := zero_le_one.trans hB
  have hy := (cotasFisicas hw.pos hB hw.dif hm (entornoAcotado hA z ht)).1
  have hd : a ∈ fibrasFila (catalogo n D) D :=
    mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hL⟩
  rw [Y.hcal a ha z]
  have hv := (hh.2.2 z hz).2.1
  have ho := cotaCorreccion (w:=via n s₀ D) (v:=fun t i => Y.v i t) (z:=z)
    (by norm_num : 8*((1:ℝ)/8) ≤ 1) hv (tamanio (Subset.refl (catalogo n D)) (mem_filter.mp ha).1)
  refine ho.trans ((mul_le_mul_of_nonneg_left (hy a hd ht') (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_div_assoc,show 2*(5*B) = 5*(2*B) by ring]
  exact div_le_div_of_nonneg_left (by positivity) hs' (by exact_mod_cast hs)

def maximo (A K B : ℝ) := max K (max (5*(2*B)+5*(2*B)) ((2*(2*(2*A)))*(11*(2*B))+1))

theorem fisico {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}
    (hh : Listo Y A) (hw : PesosFila n s₀ D B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : s ≤ s₀) (hL : L ⊆ D)
    (hm : ∀ t, Margen (catalogo n D) D (via n s₀ D) t)
    (ht : tubo r ⊆ entorno A) (hz : z ∈ tubo r) :
    Catalogo.Control (maximo A K B) (sitios Y) (aristas Y) z := by
  have h0 : (0:ℂ) ∈ tubo r := ⟨0,⟨le_rfl,zero_le_one⟩,by
    rw [Complex.ofReal_zero]
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Y.e.positiva.le)⟩
  have hf := origen hh hw hA hB hs hL hm hz (ht hz)
  have hf₀ := origen hh hw hA hB hs hL hm h0 (ht h0)
  have hs' : (0:ℝ) < s := by exact_mod_cast Y.hs
  have hK : K ≤ maximo A K B := le_max_left _ _
  have hp := Y.hk.trans hK
  refine ⟨hp,show 1 ≤ (s:ℝ) by exact_mod_cast (show 1 ≤ s from Y.hs),
    Y.hn.trans (mul_le_mul_of_nonneg_right hK hs'.le),
    fun F => (pocasLineas n Y.ht F).trans (mul_le_mul_of_nonneg_right hK hs'.le),?_,?_⟩
  · intro F i j
    change ‖∑ u : Unit, (sitio (catalogo n D) L (viva L Y.x) F i j u z -
      sitio (catalogo n D) L (viva L Y.x) F i j u 0)‖ ≤ maximo A K B/(s:ℝ)
    rw [Fintype.sum_unique]
    unfold sitio
    split
    · rename_i he
      rw [ReinasMetas.Exterior.activa he]
      have hh' : 1 < (ReinasMascara.cuatro i j).card := by rw [cardCuatro]; decide
      refine (norm_sub_le _ _).trans ((add_le_add (hf _ he hh') (hf₀ _ he hh')).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs'.le
    · simp only [sub_self,norm_zero]
      exact div_nonneg (zero_le_one.trans hp) hs'.le
  · intro i j
    obtain ⟨hm',_,hn,hi⟩ := hh.2.2 z hz
    have hb := zero_le_one.trans hB
    have hi' := entradasInversa hn (by positivity : 0 ≤ 11*(2*B)/s)
      (onceEntradas R C (Subset.refl (catalogo n D)) hm' (by linarith : 1 ≤ 2*B) hf) hi
    rw [← renombra n Y.H Y.x z] at hi'
    have hW := cambiaIndices _ _ hi'
    change ‖extiendeCero (soporte n L) _ i j‖ ≤ maximo A K B/(s:ℝ)
    unfold extiendeCero
    split_ifs with hiS hjS
    · rw [Matrix.add_apply]
      refine (norm_add_le _ _).trans ((add_le_add (hW _ _) (bordeProy _ _ _ _ _ _)).trans ?_)
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs'.le
    all_goals rw [norm_zero]; exact div_nonneg (zero_le_one.trans hp) hs'.le

theorem precioFila {Z : MotoresFila n s j J p b B K r L}
    (hZ : TieneTubo Z A) (hw : PesosFila n s L B) (hA : 2 ≤ A) (hB : 1 ≤ B)
    (hs : 1 < s) (hu : 76800*(2*(2*A))^2*B ≤ s) :
    ∀ d, ∀ hd : d ∈ opciones n L j, ∀ z ∈ tubo r,
      (lazos (Z.hija d hd) z - lazos Z.padre z).re ≤
      4 * Catalogo.precio (maximo A K B) J := by
  obtain ⟨hp,hf⟩ := listos hZ hw hA hB hs hu
  have ht : tubo r ⊆ entorno A := by
    rintro z ⟨u,h,hz⟩
    exact hZ.2.1 u h hz
  have hm := (equilibrioPadre Z.padre.H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1
  have h0 : (0:ℂ) ∈ tubo r := ⟨0,⟨le_rfl,zero_le_one⟩,by
    rw [Complex.ofReal_zero]
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Z.padre.e.positiva.le)⟩
  intro d hd z hz
  have cp {y : ℂ} (hy : y ∈ tubo r) := fisico hp hw hA hB le_rfl (Subset.refl L) hm ht hy
  have cf {y : ℂ} (hy : y ∈ tubo r) := fisico (hf d hd) hw hA hB (Nat.sub_le _ _) sdiff_subset hm ht hy
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  unfold lazos
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (Catalogo.todos (cf hz) J) (Catalogo.todos (cf h0) J)))
    ((norm_sub_le _ _).trans (add_le_add
    (Catalogo.todos (cp hz) J) (Catalogo.todos (cp h0) J)))).trans_eq ?_
  ring

end
end ReinasRamas.Fisica
