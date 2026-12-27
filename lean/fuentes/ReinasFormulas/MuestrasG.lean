import ReinasFormulas.MuestrasF

/-! # Muestras, parte G: la ecuación (I + H_n) w = m escrita con márgenes

I + H_n aplicada a un vector es el propio vector, más el margen de una tabla, más las medias en filas y en
columnas, que también son márgenes (`mu_accion`). Una inversa por la izquierda con filas acotadas da la cota de
la solución (`mu_invierte`). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {n : ℕ}

/-! ## 1. I + H_n por márgenes -/

/-- La suma de un vector en las líneas de una casilla que no son de la familia G. -/
def mu_S (G : Fam) (u : LinFis n → ℝ) (i j : Fin n) : ℝ := ∑ F, if G = F then 0 else u (ma_Lin n F (i,j))

/-- Si el vector está acotado por A, la suma lo está por 4 A. -/
theorem mu_sCota {G : Fam} {u : LinFis n → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ l, |u l| ≤ A) (i j : Fin n) :
    |mu_S G u i j| ≤ 4*A := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ A fun F _ => ?_).trans (le_of_eq ?_))
  · split_ifs
    · simpa using hA
    · exact h _
  · rw [nsmul_eq_mul]; rfl

/-- Un vector de líneas, prolongado por cero. -/
def mu_ext (u : LinFis n → ℝ) (l : Fam × ℤ) : ℝ := if h : l ∈ todasFis n then u ⟨l,h⟩ else 0

/-- La prolongación, en una línea física. -/
theorem mu_extVale (u : LinFis n → ℝ) (l : LinFis n) : mu_ext u l.val = u l := dif_pos l.2

/-- Las etiquetas de un eje, como números naturales. -/
theorem mu_ejes : Ico (0:ℤ) n = (range n).image (Nat.cast : ℕ → ℤ) := by
  ext v
  rw [mem_Ico,mem_image]
  constructor
  · intro h; exact ⟨v.toNat,mem_range.mpr (by omega),by omega⟩
  · rintro ⟨k,hk,rfl⟩; have := mem_range.mp hk; omega

/-- La media en las filas es el margen, en una columna cualquiera, de la lectura en las filas. -/
theorem mu_mediaR (u : LinFis n → ℝ) {a : ℤ} (ha : a ∈ Ico (0:ℤ) n) :
    ma_Mar n (fun i j => u (ma_Lin n .R (i,j))) (.C,a) = (1/(n:ℝ)) * ∑ v ∈ Ico (0:ℤ) n, mu_ext u (.R,v) := by
  rw [mem_Ico] at ha
  have k := mu_camino (n := n) (fun x _ : ℕ => mu_ext u (.R,(x:ℤ))) .C a n (fun k => k) (fun _ => a.toNat)
    (fun k hk => ⟨hk,by beta_reduce; omega,by simp only [idx]; omega⟩) (fun k _ k' _ h _ => h)
    fun i hi j hj h => ⟨i,hi,rfl,by simp only [idx] at h; beta_reduce; omega⟩
  rw [mu_ejes,sum_image fun _ _ _ _ h => Nat.cast_injective h,← k]
  congr 1
  funext i j
  exact (mu_extVale u (ma_Lin n .R (i,j))).symm

/-- La media en las columnas es el margen, en una fila cualquiera, de la lectura en las columnas. -/
theorem mu_mediaC (u : LinFis n → ℝ) {a : ℤ} (ha : a ∈ Ico (0:ℤ) n) :
    ma_Mar n (fun i j => u (ma_Lin n .C (i,j))) (.R,a) = (1/(n:ℝ)) * ∑ v ∈ Ico (0:ℤ) n, mu_ext u (.C,v) := by
  rw [mem_Ico] at ha
  have k := mu_camino (n := n) (fun _ y : ℕ => mu_ext u (.C,(y:ℤ))) .R a n (fun _ => a.toNat) (fun k => k)
    (fun k hk => ⟨by beta_reduce; omega,hk,by simp only [idx]; omega⟩) (fun k _ k' _ _ h => h)
    fun i hi j hj h => ⟨j,hj,by simp only [idx] at h; beta_reduce; omega,rfl⟩
  rw [mu_ejes,sum_image fun _ _ _ _ h => Nat.cast_injective h,← k]
  congr 1
  funext i j
  exact (mu_extVale u (ma_Lin n .C (i,j))).symm

/-- El proyector axial aplicado a un vector. -/
theorem mu_eje (u : LinFis n → ℝ) {a b : ℤ} (ha : a ∈ Ico (0:ℤ) n) (hb : b ∈ Ico (0:ℤ) n) (l : LinFis n) :
    (matE n).mulVec u l = signoAx l.val.1/2 * (ma_Mar n (fun i j => u (ma_Lin n .R (i,j))) (.C,a) -
      ma_Mar n (fun i j => u (ma_Lin n .C (i,j))) (.R,b)) := by
  rw [mu_mediaR u ha,mu_mediaC u hb]
  have e : (matE n).mulVec u l =
      signoAx l.val.1/(2*n) * ∑ c : LinFis n, signoAx c.val.1 * mu_ext u c.val := by
    change ∑ c, proyFis n l.val c.val * u c = _
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by rw [mu_extVale]; unfold proyFis; ring
  rw [e,sumaLineas fun c => signoAx c.1 * mu_ext u c,ma_sumaFam]
  simp only [signoAx,zero_mul,sum_const_zero,add_zero,one_mul,neg_one_mul,sum_neg_distrib,lineasFis]
  ring

/-- I + H_n aplicada a un vector, por márgenes. -/
theorem mu_accion (T : Fin n → Fin n → ℝ) (u : LinFis n → ℝ) {a b : ℤ} (ha : a ∈ Ico (0:ℤ) n)
    (hb : b ∈ Ico (0:ℤ) n) (l : LinFis n) :
    (1 + matH n fun i j => T i j / n).mulVec u l =
      u l + ma_Mar n (fun i j => T i j * mu_S l.val.1 u i j) l.val +
      signoAx l.val.1/2 * (ma_Mar n (fun i j => u (ma_Lin n .R (i,j))) (.C,a) -
        ma_Mar n (fun i j => u (ma_Lin n .C (i,j))) (.R,b)) := by
  have h1 : (matH n fun i j => T i j / n) = fi_cruz n (fun e => T e.1 e.2) + matE n := rfl
  rw [Matrix.add_mulVec,Matrix.one_mulVec,h1,Matrix.add_mulVec,Pi.add_apply,Pi.add_apply,fi_cruzAccion,
    mu_eje u ha hb,← add_assoc]
  rfl

/-- Una inversa por la izquierda con filas acotadas en ℓ¹ acota la solución. -/
theorem mu_invierte {X M : Matrix (LinFis n) (LinFis n) ℝ} {C ε : ℝ} (hX : X * M = 1)
    (hC : ∀ i, ∑ j, |X i j| ≤ C) (hε : 0 ≤ ε) {z : LinFis n → ℝ} (hz : ∀ l, |M.mulVec z l| ≤ ε) (l : LinFis n) :
    |z l| ≤ C*ε := by
  have e : z = X.mulVec (M.mulVec z) := by rw [Matrix.mulVec_mulVec,hX,Matrix.one_mulVec]
  rw [e]
  change |∑ j, X l j * M.mulVec z j| ≤ _
  calc _ ≤ ∑ j, |X l j| * ε := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hC l) hε

/-! ## 2. Cotas de un vector regular -/

/-- Un vector regular está acotado desde un tamaño. -/
theorem mu_cotaRegular {w : ∀ n, LinFis n → ℝ} (hw : LineaRegular w) : ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧
    ∀ n ≥ N, 0 < n → ∀ l, |w n l| ≤ A := by
  have h (F : Fam) : ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ n ≥ N, 0 < n → ∀ v (hv : v ∈ lineasFis n F),
      |w n ⟨(F,v),enTodas.mpr hv⟩| ≤ A := by
    obtain ⟨L,_,_,h⟩ := hw F
    obtain ⟨C,_,N,hC,h⟩ := h 0
    refine ⟨C,N,hC,fun n hn hp v hv => ?_⟩
    have := (h n hn hp fun _ => v).1 ((dentroLinea F L n _).mpr hv)
    rwa [co_vecVale hv] at this
  choose A N hA h using h
  refine ⟨∑ F, A F,univ.sup N,sum_nonneg fun F _ => hA F,fun n hn hp l => ?_⟩
  obtain ⟨⟨F,v⟩,hl⟩ := l
  exact (h F n ((le_sup (mem_univ F)).trans hn) hp v (enTodas.mp hl)).trans
    (single_le_sum (f := A) (fun F _ => hA F) (mem_univ F))

end
end ReinasTercero
