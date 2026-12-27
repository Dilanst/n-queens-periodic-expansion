import ReinasMalla.Residuo
import ReinasExtraccion.Etiquetas
import ReinasEnergia.Casillas

/-! # La inversa es mansa: reducción a la ley de la suma, las potencias lisas y las potencias muestreadas.

Con G = n H_n y X = (I + H_n)⁻¹ se toma D = I + h D₁, con D₁ la suma de las 2S + 3 primeras potencias de G
más el residuo liso. Entonces T = I − (I + H_n) D = −h (G + D₁ + h G D₁) tiene entradas O(h²), y
X = D Σ_{i ≤ S} T^i + X T^(S+1). Ninguna potencia ni producto gasta nivel, así que el número de factores puede
depender de S. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 ReinasPuente ReinasExtraccion
open ReinasEnergia (peso mallaPesos inversaCasillas pesosPerfil pesosEntradas)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

variable {n : ℕ}

/-! ## 1. Las dos numeraciones de las líneas -/

def etq (hn : 0 < n) : LinFis n ≃ Etiqueta n hn := (equivRaiz hn).symm.trans (lineasHojas hn)

theorem nodoEtq (hn : 0 < n) (a : LinFis n) : lineaFis (etq hn a) = nodoL n a.val := by
  obtain ⟨i,rfl⟩ := (equivRaiz hn).surjective a
  have e : etq hn (equivRaiz hn i) = lineasHojas hn i := by simp [etq]
  rw [e,codigoHojas]
  change _ = nodoL n (ReinasConjunto.lineaDe n (ReinasTrayecto.enumera (ReinasFila.Fisico.raiz n) i))
  have hr := memRaiz.mp (ReinasTrayecto.enum_mem (ReinasFila.Fisico.raiz n) i)
  generalize ReinasTrayecto.enumera (ReinasFila.Fisico.raiz n) i = c at hr
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold deIndice ReinasConjunto.lineaDe nodoL
  by_cases h1 : c < n
  · simp only [if_pos h1,hojaL,paso]; push_cast; rfl
  by_cases h2 : c < 2*n
  · simp only [if_neg h1,if_pos h2,hojaL,paso]
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  by_cases h3 : c < 4*n
  · simp only [if_neg h1,if_neg h2,if_pos h3,hojaL,paso]
    simp
  · simp only [if_neg h1,if_neg h2,if_neg h3,hojaL,paso]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [sub_add_cancel]
    · dsimp only; push_cast; ring

/-- La matriz de cruces, por n, es la de los pesos en las hojas. -/
theorem crucesEtq (hn : 0 < n) (r : Fin n → Fin n → ℝ) :
    (n:ℝ) • matH n (fun i j => r i j / n) = (mallaPesos hn r).submatrix (etq hn) (etq hn) := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext a b
  obtain ⟨u,rfl⟩ := (equivRaiz hn).surjective a
  obtain ⟨v,rfl⟩ := (equivRaiz hn).surjective b
  have e (i) : etq hn (equivRaiz hn i) = lineasHojas hn i := by simp [etq]
  have sg (i) : signoAx (equivRaiz hn i).val.1 = omegaRC (hojaFis (lineasHojas hn i)) :=
    (polarSigno i).symm.trans (calibreHojas hn i)
  rw [Matrix.submatrix_apply,e,e,Matrix.smul_apply,matH,Matrix.of_apply,HFis,smul_eq_mul,mul_add]
  have pr : (n:ℝ) * proyFis n (equivRaiz hn u).val (equivRaiz hn v).val =
      proy (hojaFis (lineasHojas hn u)) (hojaFis (lineasHojas hn v)) := by
    unfold proyFis proy
    rw [sg,sg]; field_simp; ring
  rw [pr]
  by_cases huv : u = v
  · subst huv
    rw [ReinasEnergia.pesosDiagonal,cruceFis,if_pos rfl,mul_zero,zero_add]
  rw [contribucionDos hn huv]
  congr 1
  have cl (i : ReinasRecorte.LineasD n) (x : Fin n × Fin n) :
      ReinasTrayecto.enumera (ReinasFila.Fisico.raiz n) i ∈
      ReinasMascara.cuatro x.1 x.2 ↔ (equivRaiz hn i).val = lineaC n (equivRaiz hn i).val.1 x :=
    claveLinea _ x
  unfold cruceFis
  split_ifs with hf
  · rw [mul_zero]
    symm
    refine sum_eq_zero fun x _ => if_neg ?_
    rintro ⟨h1,h2⟩
    refine huv ((equivRaiz hn).injective (Subtype.ext ?_))
    rw [(cl u x).mp h1,(cl v x).mp h2,hf]
  · rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold delta
    rw [if_congr (and_congr (cl u x) (cl v x)) rfl rfl]
    by_cases h1 : (equivRaiz hn u).val = lineaC n (equivRaiz hn u).val.1 x
    · by_cases h2 : (equivRaiz hn v).val = lineaC n (equivRaiz hn v).val.1 x
      · rw [if_pos (And.intro h1 h2),if_pos h1,if_pos h2,mul_one,mul_one,mul_div_cancel₀ _ hp]
      · rw [if_neg fun h => h2 (And.right h),if_neg h2,mul_zero,mul_zero]
    · rw [if_neg fun h => h1 (And.left h),if_neg h1,mul_zero,zero_mul,mul_zero]

/-! ## 2. Cotas de entradas -/

def Ent (A : Matrix (LinFis n) (LinFis n) ℝ) (c : ℝ) : Prop := ∀ a b, |A a b| ≤ c

theorem cardLin (hn : 0 < n) : (Fintype.card (LinFis n):ℝ) ≤ 6*n := by
  have h := tamFisico n hn
  rw [Fintype.card_congr (etq hn)]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ hp] at h

theorem Ent.cota0 {A : Matrix (LinFis n) (LinFis n) ℝ} {c : ℝ} (hn : 0 < n) (h : Ent A c) : 0 ≤ c := by
  let a : LinFis n := (etq hn).symm (lineasHojas hn ⟨0,by rw [cuentaRaiz hn]; omega⟩)
  exact (abs_nonneg _).trans (h a a)

/-- El producto normalizado de dos matrices de entradas acotadas. -/
theorem Ent.por (hn : 0 < n) {A B : Matrix (LinFis n) (LinFis n) ℝ} {c d : ℝ} (hA : Ent A c) (hB : Ent B d) :
    Ent ((1/(n:ℝ)) • (A*B)) (6*c*d) := by
  intro a b
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hc := hA.cota0 hn
  have hd := hB.cota0 hn
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ)),Matrix.mul_apply]
  have h : |∑ j, A a j * B j b| ≤ 6*n*(c*d) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ (c*d) fun j _ => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (hA a j) (hB j b) (abs_nonneg _) hc
    · rw [nsmul_eq_mul,card_univ]; exact mul_le_mul_of_nonneg_right (cardLin hn) (mul_nonneg hc hd)
  calc _ ≤ 1/(n:ℝ) * (6*n*(c*d)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

theorem Ent.mas {A B : Matrix (LinFis n) (LinFis n) ℝ} {c d : ℝ} (hA : Ent A c) (hB : Ent B d) :
    Ent (A+B) (c+d) := fun a b => (abs_add_le _ _).trans (add_le_add (hA a b) (hB a b))

theorem Ent.escala {A : Matrix (LinFis n) (LinFis n) ℝ} {c : ℝ} (hA : Ent A c) (t : ℝ) :
    Ent (t • A) (|t| * c) := fun a b => by
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (hA a b) (abs_nonneg _)

theorem Ent.sube {A : Matrix (LinFis n) (LinFis n) ℝ} {c d : ℝ} (hA : Ent A c) (h : c ≤ d) : Ent A d :=
  fun a b => (hA a b).trans h

theorem Ent.suma {ι : Type} (s : Finset ι) {A : ι → Matrix (LinFis n) (LinFis n) ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, Ent (A i) (c i)) : Ent (∑ i ∈ s, A i) (∑ i ∈ s, c i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi a b)

/-- Potencia normalizada h^k A^(k+1). -/
def pn (A : Matrix (LinFis n) (LinFis n) ℝ) (k : ℕ) : Matrix (LinFis n) (LinFis n) ℝ := (1/(n:ℝ))^k • A^(k+1)

theorem pnPaso (A : Matrix (LinFis n) (LinFis n) ℝ) (k : ℕ) : pn A (k+1) = (1/(n:ℝ)) • (A * pn A k) := by
  unfold pn
  rw [Matrix.mul_smul,smul_smul,← pow_succ' A,← pow_succ' (1/(n:ℝ))]

theorem Ent.pn (hn : 0 < n) {A : Matrix (LinFis n) (LinFis n) ℝ} {c : ℝ} (hA : Ent A c) (k : ℕ) :
    Ent (ReinasMalla.pn A k) ((6*c)^k*c) := by
  induction k with
  | zero => simpa [ReinasMalla.pn] using hA
  | succ k ih => rw [pnPaso]; exact (hA.por hn ih).sube (by rw [pow_succ]; ring_nf; rfl)

/-- Dos matrices cercanas tienen potencias normalizadas cercanas. -/
theorem pnCerca (hn : 0 < n) {A B : Matrix (LinFis n) (LinFis n) ℝ} {c e : ℝ} (hA : Ent A c) (hB : Ent B c)
    (hd : Ent (A-B) e) (k : ℕ) : Ent (pn A k - pn B k) ((k+1)*(6*c)^k*e) := by
  induction k with
  | zero => simpa [pn] using hd
  | succ k ih =>
    have e1 : pn A (k+1) - pn B (k+1) =
        (1/(n:ℝ)) • ((A-B) * pn A k) + (1/(n:ℝ)) • (B * (pn A k - pn B k)) := by
      rw [pnPaso,pnPaso,← smul_sub,← smul_add]
      congr 1; noncomm_ring
    rw [e1]
    refine ((hd.por hn (hA.pn hn k)).mas (hB.por hn ih)).sube (le_of_eq ?_)
    push_cast; ring

/-! ## 3. Los datos del operador en las líneas físicas -/

/-- El núcleo muestreado en las líneas físicas. -/
def muestraL (n : ℕ) (H : Linea → Linea → ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => H (nodoL n a.val) (nodoL n b.val)

theorem muestraEtq (hn : 0 < n) (H : Linea → Linea → ℝ) :
    (muestraInv (lineaFis (hn:=hn)) H).submatrix (etq hn) (etq hn) = muestraL n H := by
  ext a b
  rw [Matrix.submatrix_apply]
  change H (lineaFis (etq hn a)) (lineaFis (etq hn b)) = _
  rw [nodoEtq,nodoEtq]; rfl

theorem potSub {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (A : Matrix β β ℝ) (k : ℕ) : (A.submatrix e e)^k = (A^k).submatrix e e := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_succ,ih,Matrix.submatrix_mul_equiv]

variable {P : Perfil}

/-- `LeyIteradas` en las líneas físicas. -/
theorem iteradasL (hQ : LeyIteradas) (hp : Fisico P) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n →
    Ent (pn (muestraL n (Hfis P)) k - muestraL n (iterada hp k)) (C/n) := by
  obtain ⟨C,hC,h⟩ := hQ hp k
  refine ⟨C,hC,fun n hn a b => ?_⟩
  have := h n hn (etq hn a) (etq hn b)
  rw [nodoEtq,nodoEtq] at this
  rw [Matrix.sub_apply,pn,← muestraEtq hn,potSub,Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul]
  exact this

theorem potLineal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : E →L[ℝ] E) (k : ℕ) (v : E) :
    ((K.toLinearMap : Module.End ℝ E)^k) v = (K^k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pow_succ,pow_succ,ContinuousLinearMap.mul_apply,← ih]; rfl

/-- La inversa a primer orden y la descomposición de J, en las líneas físicas. -/
theorem datosL (hp : Fisico P) : ∃ (M c : ℝ) (N : Nucleo Linea Espacio) (L : Espacio →L[ℝ] Espacio),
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
  refine ⟨M,|2*costeD T|,N,N.L.mkContinuous δ'⁻¹ hL,hM.1,abs_nonneg _,hM.2.1,fun m x y => ?_,fun a ha => ?_⟩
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

/-! ## 4. La serie finita -/

/-- La identidad de la serie: con T = 1 − B D y X B = 1, X = D Σ_{i<q} T^i + X T^q. -/
theorem serieExacta {α : Type} [Ring α] {X B D : α} (hX : X * B = 1) (q : ℕ) :
    X = D * (∑ i ∈ range q, (1 - B*D)^i) + X * (1 - B*D)^q := by
  have h1 : D = X * (1 - (1 - B*D)) := by rw [sub_sub_cancel,← mul_assoc,hX,one_mul]
  have h2 : (1 - (1 - B*D)) * (∑ i ∈ range q, (1 - B*D)^i) = 1 - (1 - B*D)^q := mul_neg_geom_sum _ _
  calc X = X * (1 - (1 - B*D)^q) + X * (1 - B*D)^q := by noncomm_ring
    _ = _ := by rw [← h2,← mul_assoc,← h1]

/-- Con B = 1 + h G, D = 1 + h D₁ y T₁ = −(G + D₁ + h G D₁): n (X − 1) es una expresión normalizada en
D₁ y T₁ más n X T^(q+1). -/
theorem serieNormal (hn : 0 < n) {X G D₁ : Matrix (LinFis n) (LinFis n) ℝ}
    (hX : X * (1 + (1/(n:ℝ)) • G) = 1) (q : ℕ) :
    let T₁ := -(G + D₁ + (1/(n:ℝ)) • (G * D₁))
    let U := ∑ i ∈ range q, pn T₁ i
    (n:ℝ) • (X - 1) = (D₁ + U + (1/(n:ℝ)) • (D₁ * U)) + X * pn T₁ q := by
  intro T₁ U
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set h := 1/(n:ℝ) with hh
  have hnh : (n:ℝ) * h = 1 := by rw [hh]; field_simp
  have hT : 1 - (1 + h • G) * (1 + h • D₁) = h • T₁ := by
    unfold T₁
    simp only [mul_add,add_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_neg]
    abel
  have hp (i : ℕ) : (h • T₁)^(i+1) = h • pn T₁ i := by
    rw [pn,smul_smul,smul_pow,← pow_succ']
  have hs : ∑ i ∈ range (q+1), (h • T₁)^i = 1 + h • U := by
    rw [sum_range_succ',pow_zero,add_comm,smul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => hp i)
  have e := serieExacta (D := 1 + h • D₁) hX (q+1)
  rw [hT,hs,hp] at e
  have e2 : X - 1 = h • ((D₁ + U + h • (D₁ * U)) + X * pn T₁ q) := by
    conv_lhs => rw [e]
    simp only [mul_add,add_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    abel
  rw [e2,smul_smul,hnh,one_smul]

theorem Ent.menosComm {A B : Matrix (LinFis n) (LinFis n) ℝ} {c : ℝ} (h : Ent (A-B) c) : Ent (B-A) c :=
  fun a b => by rw [Matrix.sub_apply,abs_sub_comm]; exact h a b

/-- La matriz de cruces dista O(h²) de la del perfil. -/
theorem crucesCerca (hn : 0 < n) (P : Perfil) (r : Fin n → Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |r i j - peso P i j| ≤ c) :
    Ent (((n:ℝ) • matH n fun i j => r i j / n) - muestraL n (Hfis P)) c := fun a b => by
  rw [crucesEtq hn,← muestraEtq hn,← pesosPerfil hn P]
  exact (pesosEntradas hn r (peso P) hc).mpr h _ _

/-- Reducción demostrada. -/
theorem inversaMansa : ReduccionInversa := by
  rintro hS hPot hQ P hp T hT ⟨a,N₁,ha,hcerca⟩
  suffices H : ∀ S, NM S fun n => (n:ℝ) • ((1 + matH n fun i j => T n i j / n)⁻¹ - 1) from
    fun F F' S => H S F F'
  intro S
  obtain ⟨M,c,N,L,hM0,hc0,hM,hJ,hX⟩ := datosL hp
  obtain ⟨n₀,d,hd,hX⟩ := hX a ha
  let m := S+1
  let Φ : Linea → Espacio := fun x => ((operador hp)^m) (columnas P x)
  let G (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ := (n:ℝ) • matH n fun i j => T n i j / n
  let R (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
    Matrix.of fun a b => innerₗ Espacio (Φ (nodoL n a.val)) (L (Φ (nodoL n b.val)))
  let D₁ (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ := (∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) • pn (G n) k) + R n
  let T₁ (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ := -(G n + D₁ n + (1/(n:ℝ)) • (G n * D₁ n))
  have mG : NM S G := mansaCruces hT
  have mR : NM S R := mansaPar L fun i k h1 h2 => hPot hp S i k h1 h2
  have mP {A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} (hA : NM S A) (k : ℕ) : NM S fun n => pn (A n) k :=
    hA.potencia hS k
  have mD : NM S D₁ := (NM.suma _ fun k _ => (mP mG k).escala _).mas mR
  have mT : NM S T₁ := by
    have := ((mG.mas mD).mas (mG.por hS mD)).escala (-1)
    simpa only [neg_one_smul] using this
  have mU : NM S fun n => ∑ i ∈ range S, pn (T₁ n) i := NM.suma _ fun i _ => mP mT i
  have mA := (mD.mas mU).mas (mD.por hS mU)
  choose C hC hiter using fun k => iteradasL hQ hp k
  let g := M+a
  have hg : 0 ≤ g := add_nonneg hM0 ha
  let e (k : ℕ) : ℝ := C k + ((k:ℝ)+1)*(6*g)^k*a
  have he (k : ℕ) : 0 ≤ e k := add_nonneg (hC k) (by positivity)
  let z := d + ∑ k ∈ range (2*m+1), e k
  have hz : 0 ≤ z := add_nonneg hd (sum_nonneg fun k _ => he k)
  let t := z + 6*g*z
  have ht : 0 ≤ t := by positivity
  refine mA.aprox (C := c*((6*t)^S*t)) (N := max N₁ n₀) (by positivity) fun n hn hp' i j => ?_
  have hx : (0:ℝ) < n := by exact_mod_cast hp'
  have h1n : (1:ℝ) ≤ n := by exact_mod_cast hp'
  have hnz : (n:ℝ) ≠ 0 := hx.ne'
  obtain ⟨X,x1,x2,x3,x4⟩ := hX n (le_of_max_le_right hn) hp' (T n) (hcerca n (le_of_max_le_left hn) hp')
  have hB : (1 + matH n fun i j => T n i j / n) = 1 + (1/(n:ℝ)) • G n := by
    simp only [G]; rw [smul_smul,one_div,inv_mul_cancel₀ hnz,one_smul]
  have inv : (1 + matH n fun i j => T n i j / n)⁻¹ = X := Matrix.inv_eq_left_inv x1
  rw [hB] at x1 x2
  -- G y H cercanas y acotadas
  have q2 : a/(n:ℝ)^2 ≤ a/n := div_le_div_of_nonneg_left ha hx (le_self_pow₀ h1n two_ne_zero)
  have q1 : a/(n:ℝ)^2 ≤ a := div_le_self ha (one_le_pow₀ h1n)
  have cG : Ent (G n - muestraL n (Hfis P)) (a/(n:ℝ)^2) :=
    crucesCerca hp' P (T n) (by positivity) (hcerca n (le_of_max_le_left hn) hp')
  have cH : Ent (muestraL n (Hfis P)) g := fun a b => (hM _ _).trans (le_add_of_nonneg_right ha)
  have bG : Ent (G n) g := fun a b => by
    have h1 := cG a b
    have h2 := hM (nodoL n a.val) (nodoL n b.val)
    rw [Matrix.sub_apply] at h1
    change |G n a b - Hfis P (nodoL n a.val) (nodoL n b.val)| ≤ _ at h1
    calc |G n a b| = |Hfis P (nodoL n a.val) (nodoL n b.val) +
          (G n a b - Hfis P (nodoL n a.val) (nodoL n b.val))| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 (h1.trans q1))
  -- cada potencia
  have cP (k : ℕ) : Ent (muestraL n (iterada hp k) - pn (G n) k) (e k/n) := by
    have h1 := (hiter k n hp').menosComm
    have h2 := (pnCerca hp' bG cH cG k).menosComm
    have h3 := h1.mas h2
    rw [sub_add_sub_cancel] at h3
    refine h3.sube ?_
    have : ((k:ℝ)+1)*(6*g)^k*(a/(n:ℝ)^2) ≤ ((k:ℝ)+1)*(6*g)^k*(a/n) :=
      mul_le_mul_of_nonneg_left q2 (by positivity)
    calc _ ≤ C k/n + ((k:ℝ)+1)*(6*g)^k*(a/n) := add_le_add le_rfl this
      _ = _ := by simp only [e]; ring
  -- el defecto de D
  have eJ : muestraL n N.J - D₁ n =
      ∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) • (muestraL n (iterada hp k) - pn (G n) k) := by
    ext u v
    have h1 := hJ m (nodoL n u.val) (nodoL n v.val)
    simp only [smul_sub,sum_sub_distrib,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,D₁,
      Matrix.add_apply]
    change N.J (nodoL n u.val) (nodoL n v.val) - _ = _
    rw [h1]
    have h2 : (∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) * iterada hp k (nodoL n u.val) (nodoL n v.val)) =
        ∑ k ∈ range (2*m+1), (-1:ℝ)^(k+1) * muestraL n (iterada hp k) u v := rfl
    have h3 : innerₗ Espacio (((operador hp)^m) (columnas P (nodoL n u.val)))
        (L (((operador hp)^m) (columnas P (nodoL n v.val)))) = R n u v := rfl
    rw [h2,h3]; ring
  have cJ : Ent (muestraL n N.J - D₁ n) ((∑ k ∈ range (2*m+1), e k)/n) := by
    rw [eJ,sum_div]
    refine Ent.suma _ fun k _ => ((cP k).escala _).sube (le_of_eq ?_)
    rw [abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have cZ : Ent (X - 1 - (1/(n:ℝ)) • D₁ n) (z/(n:ℝ)^2) := by
    have h1 := x4.mas (cJ.escala (1/(n:ℝ)))
    have h2 : X - 1 - (1/(n:ℝ)) • muestraL n N.J + (1/(n:ℝ)) • (muestraL n N.J - D₁ n) =
        X - 1 - (1/(n:ℝ)) • D₁ n := by rw [smul_sub]; abel
    rw [h2] at h1
    refine h1.sube (le_of_eq ?_)
    rw [abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
    simp only [z]; field_simp; ring
  have cT : Ent (T₁ n) (t/n) := by
    have h1 : T₁ n = (n:ℝ) • ((X - 1 - (1/(n:ℝ)) • D₁ n) +
        (1/(n:ℝ)) • (G n * (X - 1 - (1/(n:ℝ)) • D₁ n))) := by
      have h2 : (X - 1 - (1/(n:ℝ)) • D₁ n) + (1/(n:ℝ)) • (G n * (X - 1 - (1/(n:ℝ)) • D₁ n)) =
          (1 + (1/(n:ℝ)) • G n) * X - (1 + (1/(n:ℝ)) • G n) * (1 + (1/(n:ℝ)) • D₁ n) := by
        simp only [mul_add,mul_sub,add_mul,one_mul,mul_one,Matrix.smul_mul,smul_sub]
        abel
      rw [h2,x2]
      have h3 : 1 - (1 + (1/(n:ℝ)) • G n) * (1 + (1/(n:ℝ)) • D₁ n) = (1/(n:ℝ)) • T₁ n := by
        simp only [T₁,mul_add,add_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_neg]
        abel
      rw [h3,smul_smul,mul_one_div_cancel hnz,one_smul]
    rw [h1]
    refine ((cZ.mas (bG.por hp' cZ)).escala (n:ℝ)).sube (le_of_eq ?_)
    rw [abs_of_pos hx]
    simp only [t]; field_simp; ring
  -- el resto de la serie
  have key := serieNormal hp' (D₁ := D₁ n) x1 S
  rw [inv,key]
  change |(D₁ n + ∑ i ∈ range S, pn (T₁ n) i + (1/(n:ℝ)) • (D₁ n * ∑ i ∈ range S, pn (T₁ n) i) +
    X * pn (T₁ n) S) i j - (D₁ n + ∑ i ∈ range S, pn (T₁ n) i +
    (1/(n:ℝ)) • (D₁ n * ∑ i ∈ range S, pn (T₁ n) i)) i j| ≤ _
  rw [Matrix.add_apply _ (X * pn (T₁ n) S),add_sub_cancel_left,Matrix.mul_apply]
  have cR := cT.pn hp' S
  have hr0 : (0:ℝ) ≤ (6*(t/n))^S*(t/n) := by positivity
  calc |∑ l, X i l * pn (T₁ n) S l j| ≤ ∑ l, |X i l| * ((6*(t/n))^S*(t/n)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cR l j) (abs_nonneg _))
    _ ≤ c*((6*(t/n))^S*(t/n)) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (x3 i) hr0
    _ ≤ c*((6*t)^S*t/(n:ℝ)^S) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have h1 : (6*(t/n))^S = (6*t)^S/(n:ℝ)^S := by rw [← div_pow]; congr 1; ring
        rw [h1,div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_self ht h1n) (by positivity))
          (by positivity)
    _ = _ := (mul_div_assoc _ _ _).symm

end
end ReinasMalla
#print axioms ReinasMalla.inversaMansa
