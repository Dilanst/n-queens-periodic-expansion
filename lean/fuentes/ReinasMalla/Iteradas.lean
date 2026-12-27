import ReinasMalla.Inversa
import ReinasOperador.Dominio
import ReinasOperador.IntegracionReal
import ReinasGanancia.InversaCeldas

/-! # Las potencias de la matriz muestreada siguen a las del operador: `LeyIteradas`. Demostrada.

Cada paso es una cuadratura en las 6n celdas. Con `celdasDominio` sólo se pide la cota de Lipschitz dentro de la
hoja, y los cortes son los de las dos secciones de H. Las constantes no dependen de n ni de las líneas. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 MeasureTheory
noncomputable section
open scoped Classical

variable {P : Perfil}

/-- Acotada por T y, fuera de los cortes de la sección de y y dentro de cada hoja, T-lipschitziana. -/
def it_Sec (y : Linea) (T : ℝ) (f : Linea → ℝ) : Prop :=
  0 ≤ T ∧ (∀ x, |f x| ≤ T) ∧ ∀ (j : Fin 6) (a b : ℝ), a ≤ b → (∀ z ∈ Set.Icc a b, Dom j z) →
    (∀ t ∈ bordesH y j, t ∉ Set.Icc a b) → Cero a b T fun z => f (j,z)

theorem it_masa : ∫ _y : Linea, (1:ℝ) ∂tab = 6 := by
  rw [integral_const,smul_eq_mul,mul_one]
  simp [measureReal_def,masaTab.1]

/-- Una cuadratura de la sección de H contra una función acotada y regular fuera de cuatro cortes. -/
theorem it_cuadra (hp : Fisico P) {M T : ℝ} (hM : ControlH P M) {f : Linea → ℝ} {v : Espacio} {y : Linea}
    (hf : Representa f v) (hs : it_Sec y T f) (x : Linea) (n : ℕ) (hn : 0 < n) :
    |1/(n:ℝ) * (∑ m : Etiqueta n hn, Hfis P x (lineaFis m) * f (lineaFis m)) -
      innerₗ Espacio (columnas P x) v| ≤
      (12*(2*M*T) + 2*50*(M*T))*(1/(n:ℝ)) := by
  obtain ⟨hT,hb,hc⟩ := hs
  have hM0 := hM.1
  let F (j : Fin 6) (z : ℝ) : ℝ := Hfis P x (j,z) * f (j,z)
  obtain ⟨i1,i2⟩ := parL2 hp x f v hf
  have ig : IntegracionHojas n F (innerₗ Espacio (columnas P x) v) := by
    obtain ⟨h1,h2⟩ := integralTab _ i1
    refine integracionReal n hn F _ (fun j => ?_) ?_
    · have h := h1 j
      simpa only [finHoja,F,simetria P x] using h
    · rw [i2,h2]
      simp only [finHoja,F,simetria P x]
  have cel := celdasDominio n hn (F := F) (B := M*T) (L := 2*M*T)
    (c := fun j => bordesH x j ∪ bordesH y j)
    (fun j => (card_union_le _ _).trans (Nat.add_le_add (bordes x j).1 (bordes y j).1))
    (fun j a b hab dom libre => by
      have c1 : Cero a b M fun z => Hfis P x (j,z) := hM.2.2 x j a b hab
        ((bordes x j).2 a b hab fun t ht => libre t (mem_union_left _ ht))
      have c2 := hc j a b hab dom fun t ht => libre t (mem_union_right _ ht)
      have := productoSuave (p := 0) c1 c2
      simp only [zero_add,pow_one] at this
      exact this.2.2)
    (fun j z => by
      simp only [F,abs_mul]
      exact mul_le_mul (hM.2.1 _ _) (hb _) (abs_nonneg _) hM0)
    (by positivity) ig
  exact cuadraturaInv (by positivity) (tamFisico n hn) (by positivity) (by positivity) cel

/-- La imagen de una función acotada es acotada y lipschitziana en cada hoja. -/
theorem it_imagen (hp : Fisico P) {M T : ℝ} (hM : ControlH P M) {f : Linea → ℝ} {v : Espacio} {y : Linea}
    (hf : Representa f v) (hs : it_Sec y T f) : it_Sec y (396*M*T) (imagen P v) := by
  obtain ⟨hT,hb,_⟩ := hs
  have hM0 := hM.1
  have h0 : 0 ≤ M*T := mul_nonneg hM0 hT
  haveI : IsFiniteMeasure tab := finita
  have cota (x : Linea) : |imagen P v x| ≤ 396*M*T := by
    obtain ⟨h1,e1⟩ := parL2 hp x f v hf
    unfold imagen
    rw [e1]
    calc _ ≤ ∫ y, M*T*1 ∂tab := by
          refine (abs_integral_le_integral_abs).trans (integral_mono h1.abs (integrable_const _) fun y => ?_)
          change |Hfis P y x * f y| ≤ M*T*1
          rw [abs_mul,mul_one]
          exact mul_le_mul (hM.2.1 _ _) (hb y) (abs_nonneg _) hM0
      _ = M*T*6 := by rw [integral_const_mul,it_masa]
      _ ≤ _ := by linarith
  refine ⟨by positivity,cota,fun j a b hab dom _ => ⟨by positivity,fun z _ => cota _,fun s hs t ht => ?_⟩⟩
  refine (imagenLip hp hM hf hT hb j (dom s hs) (dom t ht)).trans ?_
  calc _ = 390*(M*T)*|t-s| := by ring
    _ ≤ 396*(M*T)*|t-s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := by ring

/-- La fila k de las iteradas es el representante puntual de K^k c(y), con cota y regularidad uniformes en y. -/
theorem it_filas (hp : Fisico P) {M : ℝ} (hM : ControlH P M) (k : ℕ) (y : Linea) :
    Representa (fun x => iterada hp k x y) (((operador hp)^k) (columnas P y)) ∧
      it_Sec y ((396*M)^k*M) fun x => iterada hp k x y := by
  induction k with
  | zero =>
    refine ⟨filaL2 hp y,?_⟩
    simp only [pow_zero,one_mul,iterada]
    refine ⟨hM.1,fun x => hM.2.1 x y,fun j a b hab _ libre => ?_⟩
    have := hM.2.2 y j a b hab ((bordes y j).2 a b hab libre)
    simpa only [simetria P y] using this
  | succ k ih =>
    refine ⟨representaPotencia hp k (columnas P y),?_⟩
    have := it_imagen hp hM ih.1 ih.2
    have e : 396*M*((396*M)^k*M) = (396*M)^(k+1)*M := by rw [pow_succ]; ring
    rw [e] at this
    exact this

theorem leyIteradas : LeyIteradas := by
  intro P hp k
  obtain ⟨M,hM⟩ := controlH hp
  have hM0 := hM.1
  induction k with
  | zero =>
    refine ⟨0,le_rfl,fun n hn i j => ?_⟩
    simp [iterada,muestraInv]
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    let T := (396*M)^k*M
    have hT : 0 ≤ T := by positivity
    refine ⟨6*(M*C) + (12*(2*M*T) + 2*50*(M*T)),by positivity,fun n hn i j => ?_⟩
    have hx : (0:ℝ) < n := by exact_mod_cast hn
    let A := muestraInv (lineaFis (hn:=hn)) (Hfis P)
    have e1 : (1/(n:ℝ))^(k+1) * (A^(k+1+1)) i j =
        1/(n:ℝ) * ∑ m, A i m * ((1/(n:ℝ))^k * (A^(k+1)) m j) := by
      rw [pow_succ' A,Matrix.mul_apply,pow_succ',mul_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun m _ => by ring
    obtain ⟨r1,r2⟩ := it_filas hp hM k (lineaFis j)
    have q := it_cuadra hp hM r1 r2 (lineaFis i) n hn
    have e2 : |1/(n:ℝ) * (∑ m, A i m * ((1/(n:ℝ))^k * (A^(k+1)) m j)) -
        1/(n:ℝ) * (∑ m : Etiqueta n hn, Hfis P (lineaFis i) (lineaFis m) *
          iterada hp k (lineaFis m) (lineaFis j))| ≤ 6*(M*C)/n := by
      rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
      have s : |∑ m, (A i m * ((1/(n:ℝ))^k * (A^(k+1)) m j) - Hfis P (lineaFis i) (lineaFis m) *
          iterada hp k (lineaFis m) (lineaFis j))| ≤ (Fintype.card (Etiqueta n hn):ℝ) * (M*(C/n)) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ (M*(C/n)) fun m _ => ?_).trans ?_)
        · change |Hfis P (lineaFis i) (lineaFis m) * _ - _| ≤ _
          rw [← mul_sub,abs_mul]
          exact mul_le_mul (hM.2.1 _ _) (h n hn m j) (abs_nonneg _) hM0
        · rw [nsmul_eq_mul,card_univ]
      have ht := tamFisico n hn
      calc _ ≤ 1/(n:ℝ) * ((Fintype.card (Etiqueta n hn):ℝ) * (M*(C/n))) :=
            mul_le_mul_of_nonneg_left s (by positivity)
        _ = ((Fintype.card (Etiqueta n hn):ℝ) * (1/(n:ℝ))) * (M*(C/n)) := by ring
        _ ≤ 6 * (M*(C/n)) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by ring
    rw [e1]
    change |_ - innerₗ Espacio (columnas P (lineaFis i)) (((operador hp)^k) (columnas P (lineaFis j)))| ≤ _
    refine (abs_sub_le _ _ _).trans ((add_le_add e2 q).trans (le_of_eq ?_))
    ring

end
end ReinasMalla
#print axioms ReinasMalla.leyIteradas
