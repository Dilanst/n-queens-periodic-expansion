import ReinasFormulas.LazosMB

/-! # Los eslabones muestreados están en la clase

Un eslabón es la diagonal de un vector de líneas muestreado por la matriz de cruces de una tabla muestreada o
por el proyector axial. La diagonal está en la clase porque el centro de una línea del lado 2n y el de su
línea madre, divididos por el lado, distan a lo sumo 1/n. La matriz de cruces de T es H(T + k) − H(k), con T +
k entre 0 y 2k, y el proyector es H(0). -/
namespace ReinasTercero
open Finset ReinasCoste
noncomputable section
open scoped Classical
attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpIsBoundedSMul

/-! ## 1. La diagonal -/

/-- El centro de una línea del lado 2n y el de su línea madre. -/
theorem lz_centro {n : ℕ} (hn : 0 < n) (l : Fam × ℤ) :
    |centroL l/(2*n : ℕ) - centroL (md_par l)/n| ≤ 1/n := by
  obtain ⟨F,v⟩ := l
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1,h2⟩ := md_pi_cerca F v
  have h1' : (-1:ℝ) ≤ v - 2*(md_pi F v : ℤ) := by exact_mod_cast h1
  have h2' : (v:ℝ) - 2*(md_pi F v : ℤ) ≤ 2 := by exact_mod_cast h2
  have e : centroL (F,v)/(2*n : ℕ) - centroL (md_par (F,v))/n =
      (centroL (F,v) - 2*centroL (md_par (F,v)))/(2*n) := by
    push_cast; field_simp; ring
  have h3 : |centroL (F,v) - 2*centroL (md_par (F,v))| ≤ 2 := by
    rw [abs_le]
    cases F <;> simp only [centroL,md_par] <;> constructor <;> linarith
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*n)]
  calc _ ≤ 2/(2*(n:ℝ)) := div_le_div_of_nonneg_right h3 (by positivity)
    _ = 1/n := by field_simp

theorem lz_diagonalFila {m : ℕ} (v : LinFis m → ℝ) {k : ℝ} (hk : 0 ≤ k) (h : ∀ a, |v a| ≤ k) :
    ‖Matrix.diagonal v‖ ≤ k := by
  refine (lz_norma hk).mpr fun a => ?_
  rw [sum_eq_single a]
  · rw [Matrix.diagonal_apply_eq]; exact h a
  · intro b _ hb; rw [Matrix.diagonal_apply_ne _ (Ne.symm hb),abs_zero]
  · intro k; exact absurd (mem_univ _) k

theorem lz_diagonal {m : ∀ n, LinFis n → ℝ} (h : MuestraLinea m) :
    ∃ (y : ℝ) (N : ℕ), ∀ n ≥ N, 0 < n → lz_Cl (fun n => Matrix.diagonal (m n)) n y := by
  obtain ⟨k,N₁,hk,h1⟩ := h.cota
  obtain ⟨_,υ,hL,C,N₂,hC,h2⟩ := h
  obtain ⟨L,_,hL0,_,lip,_⟩ := cm_cotaLinea hL
  refine ⟨k+(2*C+L),max N₁ N₂,fun n hn hp => ?_⟩
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hx0 : (0:ℝ) < n := by linarith
  have hn1 := le_of_max_le_left hn
  have hn2 := le_of_max_le_right hn
  have hk' : k ≤ k+(2*C+L) := by linarith
  have q (M : ℕ) (hM : n ≤ M) : C/(M:ℝ)^2 ≤ C/n := by
    have h3 : (n:ℝ) ≤ M := by exact_mod_cast hM
    refine div_le_div_of_nonneg_left hC hx0 ?_
    nlinarith
  refine ⟨(lz_diagonalFila _ hk (h1 n hn1 hp)).trans hk',
    (lz_diagonalFila _ hk (h1 (2*n) (by omega) (by omega))).trans hk',
    (lz_norma (by positivity)).mpr fun a => ?_⟩
  have e (u : LinFis n) : lz_paso (fun n => Matrix.diagonal (m n)) n a u =
      if u.1 = md_par a.1 then m (2*n) a - m n u else 0 := by
    rw [lz_paso,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    simp only [md_J,Matrix.of_apply]
    split_ifs <;> ring
  have h4 (u : LinFis n) (hu : u.1 = md_par a.1) : |m (2*n) a - m n u| ≤ (k+(2*C+L))/n := by
    have a1 := (h2 (2*n) (by omega) (by omega) a).trans (q (2*n) (by omega))
    have a2 := (h2 n hn2 hp u).trans (q n le_rfl)
    have a3 := lip a.1.1 _ (cm_centroEn (by omega) a) _
      (by have := cm_centroEn hp u; rwa [hu] at this)
    have a4 := mul_le_mul_of_nonneg_left (lz_centro hp a.1) hL0
    rw [hu] at a2
    change |m n u - υ a.1.1 (centroL (md_par a.1)/n)| ≤ C/n at a2
    have e1 : m (2*n) a - m n u = (m (2*n) a - υ a.1.1 (centroL a.1/(2*n : ℕ))) +
        (υ a.1.1 (centroL a.1/(2*n : ℕ)) - υ a.1.1 (centroL (md_par a.1)/n)) -
        (m n u - υ a.1.1 (centroL (md_par a.1)/n)) := by ring
    rw [e1]
    calc _ ≤ C/n + L*(1/n) + C/n := (abs_sub _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add a1 (a3.trans a4))) a2)
      _ = (2*C+L)/n := by ring
      _ ≤ (k+(2*C+L))/n := div_le_div_of_nonneg_right (by linarith) hx0.le
  simp only [e]
  by_cases hm : md_par a.1 ∈ todasFis n
  · rw [sum_eq_single (⟨_,hm⟩ : LinFis n)]
    · rw [if_pos rfl]; exact h4 _ rfl
    · intro u _ hu
      rw [if_neg fun k => hu (Subtype.ext k),abs_zero]
    · intro k; exact absurd (mem_univ _) k
  · have h5 (u : LinFis n) : ¬ u.1 = md_par a.1 := fun k => hm (by rw [← k]; exact u.2)
    rw [sum_eq_zero fun u _ => by rw [if_neg (h5 u),abs_zero]]
    positivity

/-! ## 2. Los cruces y el proyector -/

theorem lz_cruceMas (n : ℕ) (x x' : Fin n → Fin n → ℝ) (l l' : Fam × ℤ) :
    cruceFis n (fun i j => x i j + x' i j) l l' = cruceFis n x l l' + cruceFis n x' l l' := by
  unfold cruceFis
  split_ifs
  · rw [add_zero]
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring

/-- Una tabla constante. -/
theorem lz_dosCte {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : 0 ≤ k) :
    md_Dos n (2*n) (fun _ _ => k) (fun _ _ => k) (fun _ _ => k) k 0 0 where
  hN := rfl
  hn := hn
  K0 := hk
  L0 := le_rfl
  e0 := le_rfl
  bn := fun _ _ => ⟨hk,le_rfl⟩
  bN := fun _ _ => ⟨hk,le_rfl⟩
  sn := fun _ _ => by simp
  sN := fun _ _ => by simp
  lip := fun _ _ _ _ _ _ _ _ => by simp

theorem lz_cruce {T : ∀ n, Fin n → Fin n → ℝ} (h : MuestraTabla T) : ∃ (y : ℝ) (N : ℕ), ∀ n ≥ N, 0 < n →
    lz_Cl (fun n => Matrix.of fun a b : LinFis n => cruceFis n (fun i j => T n i j/n) a.val b.val) n y := by
  obtain ⟨k,N₁,hk,h1⟩ := h.cota
  obtain ⟨_,p,⟨L,hL⟩,C,N₂,hC,h2⟩ := h
  refine ⟨lz_a (2*k) (max L 0) C + lz_a k 0 0,max N₁ N₂,fun n hn hp => ?_⟩
  have hn1 := le_of_max_le_left hn
  have hn2 := le_of_max_le_right hn
  have b (m : ℕ) (hm : N₁ ≤ m) (h0 : 0 < m) (i j : Fin m) : 0 ≤ T m i j + k ∧ T m i j + k ≤ 2*k := by
    have := abs_le.mp (h1 m hm h0 i j)
    constructor <;> linarith [this.1,this.2]
  have s (m : ℕ) (hm : N₂ ≤ m) (h0 : 0 < m) (i j : Fin m) :
      |T m i j + k - (p ((((i:ℕ):ℝ)+1/2)/m) ((((j:ℕ):ℝ)+1/2)/m) + k)| ≤ C/m := by
    have h3 : (1:ℝ) ≤ m := by exact_mod_cast h0
    rw [add_sub_add_right_eq_sub]
    refine (h2 m hm h0 i j).trans (div_le_div_of_nonneg_left hC (by linarith) ?_)
    nlinarith
  have H : md_Dos n (2*n) ((fun n i j => T n i j + k : ∀ n, Fin n → Fin n → ℝ) n)
      ((fun n i j => T n i j + k : ∀ n, Fin n → Fin n → ℝ) (2*n)) (fun x y => p x y + k) (2*k) (max L 0) C :=
    ⟨rfl,hp,by positivity,le_max_right _ _,hC,b n hn1 hp,b (2*n) (by omega) (by omega),s n hn2 hp,
      s (2*n) (by omega) (by omega),fun x y x' y' hx hy hx' hy' => by
        rw [add_sub_add_right_eq_sub]
        exact (hL x y x' y' hx hy hx' hy').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have H0 : md_Dos n (2*n) ((fun n _ _ => k : ∀ n, Fin n → Fin n → ℝ) n)
      ((fun n _ _ => k : ∀ n, Fin n → Fin n → ℝ) (2*n)) (fun _ _ => k) k 0 0 := lz_dosCte hp hk
  have e : (fun n => Matrix.of fun a b : LinFis n => cruceFis n (fun i j => T n i j/n) a.val b.val) =
      fun n => lz_H (fun n i j => T n i j + k) n - lz_H (fun n _ _ => k) n := by
    funext n; ext a b
    simp only [lz_H,matH,Matrix.of_apply,Matrix.sub_apply,HFis]
    rw [add_sub_add_right_eq_sub,show (fun i j => (T n i j + k)/(n:ℝ)) = fun i j => T n i j/n + k/n from by
      funext i j; ring,lz_cruceMas]
    ring
  rw [e]
  exact (lz_claseH H).menos (lz_claseH H0)

theorem lz_proyector {n : ℕ} (hn : 0 < n) : lz_Cl matE n (lz_a 0 0 0) := by
  have H0 : md_Dos n (2*n) ((fun n _ _ => 0 : ∀ n, Fin n → Fin n → ℝ) n)
      ((fun n _ _ => 0 : ∀ n, Fin n → Fin n → ℝ) (2*n)) (fun _ _ => 0) 0 0 0 := lz_dosCte hn le_rfl
  have e : matE = lz_H fun n _ _ => 0 := by
    funext n; ext a b
    simp [lz_H,matH,matE,HFis,cruceFis]
  rw [e]
  exact lz_claseH H0

/-! ## 3. Los eslabones -/

theorem lz_eslabon {e : Eslabon} (h : EslabonMuestra e) :
    ∃ (y : ℝ) (N : ℕ), ∀ n ≥ N, 0 < n → lz_Cl e.matriz n y := by
  obtain ⟨m,t⟩ := e
  obtain ⟨y,N,h1⟩ := lz_diagonal h.1
  cases t with
  | some T =>
    obtain ⟨y',N',h2⟩ := lz_cruce (h.2 T rfl)
    exact ⟨2*y*y',max N N',fun n hn hp =>
      (h1 n (le_of_max_le_left hn) hp).por (h2 n (le_of_max_le_right hn) hp)⟩
  | none => exact ⟨2*y*lz_a 0 0 0,N,fun n hn hp => (h1 n hn hp).por (lz_proyector hp)⟩

/-- Una constante y un tamaño para todos los eslabones de una palabra. -/
theorem lz_eslabones {L : List Eslabon} (h : ∀ e ∈ L, EslabonMuestra e) :
    ∃ (y : ℝ) (N : ℕ), 0 ≤ y ∧ ∀ n ≥ N, 0 < n → ∀ e ∈ L, lz_Cl e.matriz n y := by
  induction L with
  | nil => exact ⟨0,0,le_rfl,fun _ _ _ e he => by cases he⟩
  | cons e L ih =>
    obtain ⟨y,N,hy,h1⟩ := ih fun e' h' => h e' (List.mem_cons_of_mem _ h')
    obtain ⟨y',N',h2⟩ := lz_eslabon (h e List.mem_cons_self)
    refine ⟨max y y',max N N',hy.trans (le_max_left _ _),fun n hn hp e' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact (h2 n (le_of_max_le_right hn) hp).sube (le_max_right _ _)
    · exact (h1 n (le_of_max_le_left hn) hp e' h').sube (le_max_left _ _)

end
end ReinasTercero
#print axioms ReinasTercero.lz_eslabones
