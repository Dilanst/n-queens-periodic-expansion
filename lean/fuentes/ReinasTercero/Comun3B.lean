import ReinasTercero.Comun3A

/-! # Módulo común de las reducciones de c₃, parte B: la inversa como polinomio en los cruces y un residuo

La inversa de I + H_n es I + h A_n con error de entradas O(h^(S+1)), donde A_n es una suma finita de productos
normalizados de dos matrices: los cruces G_n = n H_n y el residuo R_n = ⟨Φ(nodo), L Φ(nodo)⟩. Aquí L no depende
de n y Φ son las columnas de una potencia del operador. Sale de la prueba de `inversaMansa`. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 ReinasPuente
open ReinasExtraccion hiding Linea
open ReinasEnergia (peso mallaPesos inversaCasillas pesosPerfil pesosEntradas)
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

variable {n : ℕ} {P : Perfil} {T : ∀ n, Fin n → Fin n → ℝ}

/-! ## 1. Las piezas -/

/-- Las columnas suavizadas. -/
def co_Fi (hp : Fisico P) (S : ℕ) (x : Linea) : Espacio := ((operador hp)^(S+1)) (columnas P x)

/-- Los cruces, por n, con el proyector axial. -/
def co_G (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  (n:ℝ) • matH n fun i j => T n i j / n

/-- El residuo. -/
def co_R (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => innerₗ Espacio (co_Fi hp S (nodoL n a.val)) (L (co_Fi hp S (nodoL n b.val)))

/-- Primera aproximación de n (X − I). -/
def co_D (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S : ℕ) (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    Matrix (LinFis n) (LinFis n) ℝ :=
  (∑ k ∈ range (2*(S+1)+1), (-1:ℝ)^(k+1) • pn (co_G T n) k) + co_R hp L S n

/-- El defecto, por n. Sus entradas son O(1/n). -/
def co_T (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S : ℕ) (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    Matrix (LinFis n) (LinFis n) ℝ :=
  -(co_G T n + co_D hp L S T n + (1/(n:ℝ)) • (co_G T n * co_D hp L S T n))

def co_U (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S : ℕ) (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    Matrix (LinFis n) (LinFis n) ℝ := ∑ i ∈ range S, pn (co_T hp L S T n) i

/-- El polinomio que aproxima n (X − I). -/
def co_A (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S : ℕ) (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) :
    Matrix (LinFis n) (LinFis n) ℝ :=
  co_D hp L S T n + co_U hp L S T n + (1/(n:ℝ)) • (co_D hp L S T n * co_U hp L S T n)

theorem co_uneG (hn : 0 < n) : 1 + matH n (fun i j => T n i j / n) = 1 + (1/(n:ℝ)) • co_G T n := by
  have hnz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold co_G
  rw [smul_smul,one_div,inv_mul_cancel₀ hnz,one_smul]

/-! ## 2. La aproximación, con todas las cotas -/

/-- Todo lo que se sabe de la inversa y de su polinomio, desde un tamaño. -/
structure co_Datos (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S : ℕ) (T : ∀ n, Fin n → Fin n → ℝ) (C : ℝ)
    (n : ℕ) : Prop where
  izquierda : inversaT T n * (1 + matH n fun i j => T n i j / n) = 1
  derecha : (1 + matH n fun i j => T n i j / n) * inversaT T n = 1
  filas : ∀ i, ∑ j, |inversaT T n i j| ≤ C
  cerca : Ent ((n:ℝ) • (inversaT T n - 1) - co_A hp L S T n) (C/(n:ℝ)^S)
  cotaG : Ent (co_G T n) C
  cotaR : Ent (co_R hp L S n) C
  cotaD : Ent (co_D hp L S T n) C
  cotaT : Ent (co_T hp L S T n) (C/n)
  cotaU : Ent (co_U hp L S T n) (C/n)
  cotaA : Ent (co_A hp L S T n) C

/-- Las columnas suavizadas están acotadas. -/
theorem co_cotaFi (hp : Fisico P) (S : ℕ) : ∃ q : ℝ, 0 ≤ q ∧ ∀ x, ‖co_Fi hp S x‖ ≤ q := by
  obtain ⟨_,_,_,_,M,_,_,_,_,hM,_⟩ := ReinasEnergia.inversaCasillas hp
  have hM0 : 0 ≤ M := hM.1
  refine ⟨‖(operador hp)^(S+1)‖*(3*M),by positivity,fun x => ?_⟩
  have hcol : ‖columnas P x‖ ≤ 3*M := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact (cotaColumna hp hM x).trans (by nlinarith [sq_nonneg M])
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hcol (norm_nonneg _))

/-- Como `datosL`, y además L es la inversa de I + K por los dos lados. -/
theorem co_datosL (hp : Fisico P) : ∃ (M c : ℝ) (N : Nucleo Linea Espacio) (L : Espacio →L[ℝ] Espacio),
    (∀ v, L v + operador hp (L v) = v) ∧ (∀ v, L (v + operador hp v) = v) ∧
    0 ≤ M ∧ 0 ≤ c ∧ (∀ x y, |Hfis P x y| ≤ M) ∧
    (∀ m x y, N.J x y = (∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) * iterada hp k x y) +
      innerₗ Espacio (((operador hp)^m) (columnas P x)) (L (((operador hp)^m) (columnas P y)))) ∧
    ∀ a : ℝ, 0 ≤ a → ∃ (n₀ : ℕ) (d : ℝ), 0 ≤ d ∧ ∀ n ≥ n₀, 0 < n → ∀ r : Fin n → Fin n → ℝ,
      (∀ i j, |r i j - peso P i j| ≤ a/(n:ℝ)^2) →
      ∃ X : Matrix (LinFis n) (LinFis n) ℝ, X * (1 + matH n fun i j => r i j / n) = 1 ∧
        (1 + matH n fun i j => r i j / n) * X = 1 ∧ (∀ i, ∑ j, |X i j| ≤ c) ∧
        Ent (X - 1 - (1/(n:ℝ)) • muestraL n N.J) (d/(n:ℝ)^2) := by
  obtain ⟨δ,hδ,_,N,M,hH,hc,hq,hK,hM,hinv⟩ := inversaCasillas hp
  obtain ⟨δ',hδ',_,hdat⟩ := ReinasEnergia.datosFisicos hp
  have hL (v : Espacio) : ‖N.L v‖ ≤ δ'⁻¹ * ‖v‖ := by
    have h1 : N.L v + operador hp (N.L v) = v := by
      have := LinearMap.congr_fun N.der v
      change N.L v + N.K (N.L v) = v at this
      rwa [hK] at this
    have h2 := hdat.energia (N.L v)
    rw [h1] at h2
    have h3 : innerₗ Espacio v (N.L v) ≤ ‖v‖ * ‖N.L v‖ := by
      rw [innerₗ_apply]; exact real_inner_le_norm _ _
    rcases (norm_nonneg (N.L v)).eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [← div_eq_inv_mul,le_div_iff₀ hδ']
      have : δ' * ‖N.L v‖ * ‖N.L v‖ ≤ ‖v‖ * ‖N.L v‖ := by nlinarith
      linarith [le_of_mul_le_mul_right this h]
  let T := costeHilbert δ M (3*M)
  refine ⟨M,|2*costeD T|,N,N.L.mkContinuous δ'⁻¹ hL,fun v => ?_,fun v => ?_,hM.1,abs_nonneg _,hM.2.1,
    fun m x y => ?_,fun a ha => ?_⟩
  · have := LinearMap.congr_fun N.der v
    change N.L v + N.K (N.L v) = v at this
    rwa [hK] at this
  · have := LinearMap.congr_fun N.izq v
    change N.L (v + N.K v) = v at this
    rwa [hK] at this
  · have hi (k : ℕ) : N.iterada k x y = iterada hp k x y := by
      cases k with
      | zero => change N.H x y = _; rw [hH]; rfl
      | succ k =>
        change N.q (N.c x) ((N.K^k) (N.c y)) = _
        rw [hq,hc,hK,potLineal]; rfl
    rw [expansionJ N m x y]
    simp only [hi]
    rw [hq,hc,hK,potLineal,potLineal]; rfl
  obtain ⟨n₀,h0⟩ := hinv a a ha ha
  refine ⟨n₀,|costeCampo T (costeHJ M T) a a 0|,abs_nonneg _,fun n hn hp' r hr => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp'
  have hnz : (n:ℝ) ≠ 0 := hx.ne'
  have h1n : (1:ℝ) ≤ n := by exact_mod_cast hp'
  obtain ⟨X,x1,x2,x3,x4⟩ := h0 n hn hp' r (peso P) 0
    (fun i j => (hr i j).trans_eq (by field_simp))
    (fun i j => (hr i j).trans (by
      rw [zero_add,pow_one,mul_one_div]
      exact div_le_div_of_nonneg_left ha hx (le_self_pow₀ h1n two_ne_zero)))
    (fun _ => rfl)
  let e := etq hp'
  have hB : (1 + matH n fun i j => r i j / n) = (pasoInv (1/(n:ℝ)) (mallaPesos hp' r)).submatrix e e := by
    have h := crucesEtq hp' r
    have h2 : (matH n fun i j => r i j / n) = (1/(n:ℝ)) • (mallaPesos hp' r).submatrix e e := by
      rw [← h,smul_smul,one_div,inv_mul_cancel₀ hnz,one_smul]
    rw [h2]
    ext i j
    simp only [pasoInv,Matrix.add_apply,Matrix.one_apply,Matrix.submatrix_apply,Matrix.smul_apply,
      EmbeddingLike.apply_eq_iff_eq]
  refine ⟨X.submatrix e e,?_,?_,fun i => ?_,fun i j => ?_⟩
  · rw [hB,Matrix.submatrix_mul_equiv,x1,Matrix.submatrix_one_equiv]
  · rw [hB,Matrix.submatrix_mul_equiv,x2,Matrix.submatrix_one_equiv]
  · refine le_trans (le_of_eq ?_) ((x3 (e i)).trans (le_abs_self _))
    exact e.sum_comp fun j => |X (e i) j|
  · have h := x4 0 (e i) (e j)
    have hc0 : ReinasOperador.campo (1/(n:ℝ)) 0 (mallaPesos hp' (peso P))
        (muestraInv (lineaFis (hn:=hp')) N.J) 0 = -muestraInv (lineaFis (hn:=hp')) N.J := by
      simp [ReinasOperador.campo,ReinasOperador.regular,compone,encadena,serie]
    have hp0 : pasoInv (1/(n:ℝ)) (0 : Matrix (Etiqueta n hp') (Etiqueta n hp') ℝ) = 1 := by simp [pasoInv]
    rw [hc0,hp0,zero_add,pow_one] at h
    have e2 : (1 : Matrix (LinFis n) (LinFis n) ℝ) i j =
        (1 : Matrix (Etiqueta n hp') (Etiqueta n hp') ℝ) (e i) (e j) := by
      simp [Matrix.one_apply]
    have e3 : muestraL n N.J i j = muestraInv (lineaFis (hn:=hp')) N.J (e i) (e j) := by
      rw [← muestraEtq hp' N.J]; rfl
    rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.submatrix_apply,e2,e3,smul_eq_mul]
    rw [Matrix.sub_apply,Matrix.neg_apply,sub_neg_eq_add] at h
    generalize X (e i) (e j) = u at h ⊢
    generalize (1 : Matrix (Etiqueta n hp') (Etiqueta n hp') ℝ) (e i) (e j) = v at h ⊢
    generalize muestraInv (lineaFis (hn:=hp')) N.J (e i) (e j) = w at h ⊢
    have e4 : u - v - 1/(n:ℝ)*w = -(1/(n:ℝ)) * ((v-u)/(1/(n:ℝ)) + w) := by field_simp; ring
    rw [e4,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
    calc _ ≤ 1/(n:ℝ) * (|costeCampo T (costeHJ M T) a a 0| * (1/(n:ℝ))) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
            (by positivity)
      _ = _ := by ring

/-- La inversa como polinomio. L es la inversa de I + K y no depende de n, de S ni de la tabla. -/
theorem co_inversa (hp : Fisico P) : ∃ L : Espacio →L[ℝ] Espacio, (∀ v, L v + operador hp (L v) = v) ∧
    (∀ v, L (v + operador hp v) = v) ∧ ∀ (S : ℕ) (T : ∀ n, Fin n → Fin n → ℝ),
    (∃ (a : ℝ) (N : ℕ), 0 ≤ a ∧ ∀ n ≥ N, 0 < n → ∀ i j, |T n i j - peso P i j| ≤ a/(n:ℝ)^2) →
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → co_Datos hp L S T C n := by
  obtain ⟨M,c,NN,L,hL1,hL2,hM0,hc0,hM,hJ,hX⟩ := co_datosL hp
  refine ⟨L,hL1,hL2,fun S T ⟨a,N₁,ha,hcerca⟩ => ?_⟩
  obtain ⟨n₀,d,hd,hX⟩ := hX a ha
  let m := S+1
  choose Cq hCq hiter using fun k => iteradasL leyIteradas hp k
  let g := M+a
  have hg : 0 ≤ g := add_nonneg hM0 ha
  let e (k : ℕ) : ℝ := Cq k + ((k:ℝ)+1)*(6*g)^k*a
  have he (k : ℕ) : 0 ≤ e k := add_nonneg (hCq k) (by positivity)
  let z := d + ∑ k ∈ range (2*m+1), e k
  have hz : 0 ≤ z := add_nonneg hd (sum_nonneg fun k _ => he k)
  let t := z + 6*g*z
  have ht : 0 ≤ t := by positivity
  obtain ⟨q,hq,hcol⟩ := co_cotaFi hp S
  let ρ := q*(‖L‖*q)
  have hρ : 0 ≤ ρ := by positivity
  let r₀ := c*((6*t)^S*t)
  have hr₀ : 0 ≤ r₀ := by positivity
  let D₀ := (∑ k ∈ range (2*m+1), (6*g)^k*g) + ρ
  have hD₀ : 0 ≤ D₀ := add_nonneg (sum_nonneg fun k _ => by positivity) hρ
  let U₀ := ∑ i ∈ range S, (6*t)^i*t
  have hU₀ : 0 ≤ U₀ := sum_nonneg fun k _ => by positivity
  let A₀ := D₀ + U₀ + 6*D₀*U₀
  have hA₀ : 0 ≤ A₀ := by positivity
  let C := c + g + t + r₀ + A₀
  have kc : c ≤ C := by simp only [C]; linarith
  have kg : g ≤ C := by simp only [C]; linarith
  have kt : t ≤ C := by simp only [C]; linarith
  have kr : r₀ ≤ C := by simp only [C]; linarith
  have kA : A₀ ≤ C := by simp only [C]; linarith
  have hDU : 0 ≤ 6*D₀*U₀ := by positivity
  have kD : D₀ ≤ C := by refine le_trans ?_ kA; simp only [A₀]; linarith
  have kU : U₀ ≤ C := by refine le_trans ?_ kA; simp only [A₀]; linarith
  have kρ : ρ ≤ C := by
    refine le_trans ?_ kD
    simp only [D₀]
    exact le_add_of_nonneg_left (sum_nonneg fun k _ => by positivity)
  refine ⟨C,max N₁ n₀,by positivity,fun n hn hp' => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp'
  have h1n : (1:ℝ) ≤ n := by exact_mod_cast hp'
  have hnz : (n:ℝ) ≠ 0 := hx.ne'
  obtain ⟨X,x1,x2,x3,x4⟩ := hX n (le_of_max_le_right hn) hp' (T n) (hcerca n (le_of_max_le_left hn) hp')
  have hB : (1 + matH n fun i j => T n i j / n) = 1 + (1/(n:ℝ)) • co_G T n := co_uneG hp'
  have inv : inversaT T n = X := Matrix.inv_eq_left_inv x1
  have y1 := x1
  have y2 := x2
  rw [hB] at x1 x2
  -- G y H cercanas y acotadas
  have q2 : a/(n:ℝ)^2 ≤ a/n := div_le_div_of_nonneg_left ha hx (le_self_pow₀ h1n two_ne_zero)
  have q1 : a/(n:ℝ)^2 ≤ a := div_le_self ha (one_le_pow₀ h1n)
  have cG : Ent (co_G T n - muestraL n (Hfis P)) (a/(n:ℝ)^2) :=
    crucesCerca hp' P (T n) (by positivity) (hcerca n (le_of_max_le_left hn) hp')
  have cH : Ent (muestraL n (Hfis P)) g := fun a b => (hM _ _).trans (le_add_of_nonneg_right ha)
  have bG : Ent (co_G T n) g := fun a b => by
    have h1 := cG a b
    have h2 := hM (nodoL n a.val) (nodoL n b.val)
    rw [Matrix.sub_apply] at h1
    change |co_G T n a b - Hfis P (nodoL n a.val) (nodoL n b.val)| ≤ _ at h1
    calc |co_G T n a b| = |Hfis P (nodoL n a.val) (nodoL n b.val) +
          (co_G T n a b - Hfis P (nodoL n a.val) (nodoL n b.val))| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 (h1.trans q1))
  have bR : Ent (co_R hp L S n) ρ := fun a b => by
    rw [co_R,Matrix.of_apply,innerₗ_apply]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hcol _) ?_ (norm_nonneg _) hq)
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcol _) (norm_nonneg _))
  have bD : Ent (co_D hp L S T n) D₀ := by
    refine Ent.mas (Ent.suma _ fun k _ => ((bG.pn hp' k).escala _).sube (le_of_eq ?_)) bR
    rw [abs_pow,abs_neg,abs_one,one_pow,one_mul]
  -- cada potencia
  have cP (k : ℕ) : Ent (muestraL n (iterada hp k) - pn (co_G T n) k) (e k/n) := by
    have h1 := (hiter k n hp').menosComm
    have h2 := (pnCerca hp' bG cH cG k).menosComm
    have h3 := h1.mas h2
    rw [sub_add_sub_cancel] at h3
    refine h3.sube ?_
    have : ((k:ℝ)+1)*(6*g)^k*(a/(n:ℝ)^2) ≤ ((k:ℝ)+1)*(6*g)^k*(a/n) :=
      mul_le_mul_of_nonneg_left q2 (by positivity)
    calc _ ≤ Cq k/n + ((k:ℝ)+1)*(6*g)^k*(a/n) := add_le_add le_rfl this
      _ = _ := by simp only [e]; ring
  -- el defecto de D
  have eJ : muestraL n NN.J - co_D hp L S T n =
      ∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) • (muestraL n (iterada hp k) - pn (co_G T n) k) := by
    ext u v
    have h1 := hJ m (nodoL n u.val) (nodoL n v.val)
    simp only [smul_sub,sum_sub_distrib,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,co_D,
      Matrix.add_apply]
    change NN.J (nodoL n u.val) (nodoL n v.val) - _ = _
    rw [h1]
    have h2 : (∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) * iterada hp k (nodoL n u.val) (nodoL n v.val)) =
        ∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) * muestraL n (iterada hp k) u v := rfl
    have h3 : innerₗ Espacio (((operador hp)^m) (columnas P (nodoL n u.val)))
        (L (((operador hp)^m) (columnas P (nodoL n v.val)))) = co_R hp L S n u v := rfl
    rw [h2,h3]; ring
  have cJ : Ent (muestraL n NN.J - co_D hp L S T n) ((∑ k ∈ range (2*m+1), e k)/n) := by
    rw [eJ,sum_div]
    refine Ent.suma _ fun k _ => ((cP k).escala _).sube (le_of_eq ?_)
    rw [abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have cZ : Ent (X - 1 - (1/(n:ℝ)) • co_D hp L S T n) (z/(n:ℝ)^2) := by
    have h1 := x4.mas (cJ.escala (1/(n:ℝ)))
    have h2 : X - 1 - (1/(n:ℝ)) • muestraL n NN.J + (1/(n:ℝ)) • (muestraL n NN.J - co_D hp L S T n) =
        X - 1 - (1/(n:ℝ)) • co_D hp L S T n := by rw [smul_sub]; abel
    rw [h2] at h1
    refine h1.sube (le_of_eq ?_)
    rw [abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
    simp only [z]; field_simp; ring
  have cT : Ent (co_T hp L S T n) (t/n) := by
    have h1 : co_T hp L S T n = (n:ℝ) • ((X - 1 - (1/(n:ℝ)) • co_D hp L S T n) +
        (1/(n:ℝ)) • (co_G T n * (X - 1 - (1/(n:ℝ)) • co_D hp L S T n))) := by
      have h2 : (X - 1 - (1/(n:ℝ)) • co_D hp L S T n) +
          (1/(n:ℝ)) • (co_G T n * (X - 1 - (1/(n:ℝ)) • co_D hp L S T n)) =
          (1 + (1/(n:ℝ)) • co_G T n) * X - (1 + (1/(n:ℝ)) • co_G T n) * (1 + (1/(n:ℝ)) • co_D hp L S T n) := by
        simp only [mul_add,mul_sub,add_mul,one_mul,mul_one,Matrix.smul_mul,smul_sub]
        abel
      rw [h2,x2]
      have h3 : 1 - (1 + (1/(n:ℝ)) • co_G T n) * (1 + (1/(n:ℝ)) • co_D hp L S T n) =
          (1/(n:ℝ)) • co_T hp L S T n := by
        simp only [co_T,mul_add,add_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_neg]
        abel
      rw [h3,smul_smul,mul_one_div_cancel hnz,one_smul]
    rw [h1]
    refine ((cZ.mas (bG.por hp' cZ)).escala (n:ℝ)).sube (le_of_eq ?_)
    rw [abs_of_pos hx]
    simp only [t]; field_simp; ring
  have cU : Ent (co_U hp L S T n) (U₀/n) := by
    simp only [U₀,sum_div]
    refine Ent.suma _ fun i _ => (cT.pn hp' i).sube ?_
    have h1 : 6*(t/n) ≤ 6*t := mul_le_mul_of_nonneg_left (div_le_self ht h1n) (by norm_num)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 i) (by positivity)
  have cU' : Ent (co_U hp L S T n) U₀ := cU.sube (div_le_self hU₀ h1n)
  -- el resto de la serie
  have key := serieNormal hp' (D₁ := co_D hp L S T n) x1 S
  have dif : (n:ℝ) • (inversaT T n - 1) - co_A hp L S T n = X * pn (co_T hp L S T n) S := by
    rw [inv,key]
    exact add_sub_cancel_left _ _
  refine ⟨by rw [inv]; exact y1,by rw [inv]; exact y2,fun i => by rw [inv]; exact (x3 i).trans kc,fun i j => ?_,
    bG.sube kg,bR.sube kρ,bD.sube kD,cT.sube (div_le_div_of_nonneg_right kt hx.le),
    cU.sube (div_le_div_of_nonneg_right kU hx.le),((bD.mas cU').mas (bD.por hp' cU')).sube kA⟩
  rw [dif,Matrix.mul_apply]
  have cR := cT.pn hp' S
  have hr0 : (0:ℝ) ≤ (6*(t/n))^S*(t/n) := by positivity
  calc |∑ l, X i l * pn (co_T hp L S T n) S l j| ≤ ∑ l, |X i l| * ((6*(t/n))^S*(t/n)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cR l j) (abs_nonneg _))
    _ ≤ c*((6*(t/n))^S*(t/n)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (x3 i) hr0
    _ ≤ c*((6*t)^S*t/(n:ℝ)^S) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have h1 : (6*(t/n))^S = (6*t)^S/(n:ℝ)^S := by rw [← div_pow]; congr 1; ring
        rw [h1,div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self ht h1n) (by positivity))
          (by positivity)
    _ = r₀/(n:ℝ)^S := (mul_div_assoc _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right kr (by positivity)

/-! ## 3. La acción en un vector y el campo de la raíz -/

/-- La inversa aplicada a un vector acotado, con error O(1/n³) si S = 3. -/
theorem co_accion {hp : Fisico P} {L : Espacio →L[ℝ] Espacio} {S : ℕ} {C B : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (h : co_Datos hp L S T C n) {m : LinFis n → ℝ} (hB : ∀ l, |m l| ≤ B) (l : LinFis n) :
    |(inversaT T n).mulVec m l - (m l + (1/(n:ℝ)) * (co_A hp L S T n).mulVec m l)| ≤ 6*C*B/(n:ℝ)^S := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB l)
  let E := (n:ℝ) • (inversaT T n - 1) - co_A hp L S T n
  have e : inversaT T n = 1 + (1/(n:ℝ)) • co_A hp L S T n + (1/(n:ℝ)) • E := by
    simp only [E,smul_sub,smul_smul]
    rw [one_div,inv_mul_cancel₀ hx.ne',one_smul,one_smul]
    abel
  have e2 : (inversaT T n).mulVec m l - (m l + (1/(n:ℝ)) * (co_A hp L S T n).mulVec m l) =
      (1/(n:ℝ)) * E.mulVec m l := by
    rw [e,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,
      Matrix.smul_mulVec_assoc]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hE : |E.mulVec m l| ≤ 6*n*(C/(n:ℝ)^S*B) := by
    change |∑ j, E l j * m j| ≤ _
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ (C/(n:ℝ)^S*B) fun j _ => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (h.cerca l j) (hB j) (abs_nonneg _) (by positivity)
    · rw [nsmul_eq_mul,card_univ]; exact mul_le_mul_of_nonneg_right (cardLin hn) (by positivity)
  rw [e2,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
  calc _ ≤ 1/(n:ℝ) * (6*n*(C/(n:ℝ)^S*B)) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

/-- n veces el campo es el proyector menos el polinomio, con el mismo error. -/
theorem co_campo {hp : Fisico P} {L : Espacio →L[ℝ] Espacio} {S : ℕ} {C : ℝ} (hn : 0 < n)
    (h : co_Datos hp L S T C n) (a b : LinFis n) :
    |(n:ℝ) * campoFis n (fun i j => T n i j / n) a.val b.val -
      (signoAx a.val.1 * signoAx b.val.1/2 - co_A hp L S T n a b)| ≤ C/(n:ℝ)^S := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have e : campoFis n (fun i j => T n i j / n) a.val b.val =
      (matE n + 1 - inversaT T n) a b := by
    unfold campoFis nucleoDe inversaT
    rw [dif_pos ⟨a.2,b.2⟩]
  have k := h.cerca a b
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at k
  rw [e,Matrix.sub_apply,Matrix.add_apply,matE,Matrix.of_apply,proyFis]
  rw [abs_sub_comm] at k
  refine le_trans (le_of_eq (congrArg _ ?_)) k
  field_simp
  ring

/-! ## 4. La tabla de la raíz -/

/-- La tabla de la raíz está a distancia O(1/n²) del perfil físico normal. -/
theorem co_raizCerca : ∃ P : Perfil, Fisico P ∧ ReinasEstabilidad.Normal P ∧ ∃ (a : ℝ) (N : ℕ), 0 ≤ a ∧
    ∀ n ≥ N, 0 < n → ∀ i j, |tablaRaiz n i j - peso P i j| ≤ a/(n:ℝ)^2 := by
  obtain ⟨P,X,C,hP,hN,hC,hX⟩ := ReinasEstabilidad.casoFisico
  refine ⟨P,hP,hN,C,128,hC,fun n hn hp i j => ?_⟩
  obtain ⟨h1,_,_,h2⟩ := hX n hn
  rw [ReinasPuente.tablaDeExacta hp (X n) h1 i j]
  exact h2 i j

end
end ReinasTercero
#print axioms ReinasTercero.co_inversa
#print axioms ReinasTercero.co_accion
#print axioms ReinasTercero.co_campo
#print axioms ReinasTercero.co_raizCerca
