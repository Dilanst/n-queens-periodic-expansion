import ReinasFormulas.MuestrasG

/-! # Muestras, parte H: el paso de n a 3n en la ecuación (I + H_n) w = m

Un vector regular es lipschitziano en cada tablero. Si (I + H_n) w_n = m_n para todo n, con tabla y datos
muestreados, el lema central da (I + H_n)(w₃ₙ∘ι) = m_n + O(1/n²), con ι la línea hija; como la inversa está
acotada en norma del supremo, w cambia O(1/n²) de una línea a su hija. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {n : ℕ}

/-! ## 1. Un vector regular es lipschitziano en cada tablero -/

/-- Dos líneas de una familia, en el mismo tablero. -/
theorem mu_lipRegular {w : ∀ n, LinFis n → ℝ} (hw : LineaRegular w) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧
    ∀ n ≥ N, 0 < n → ∀ (F : Fam) (v v' : ℤ), v ∈ lineasFis n F → v' ∈ lineasFis n F →
      |mu_ext (w n) (F,v) - mu_ext (w n) (F,v')| ≤ K * (|(v:ℝ)-v'|/n) := by
  have e (n : ℕ) (F : Fam) (v : ℤ) : mu_ext (w n) (F,v) = ma_Vec w F n fun _ => v := by
    unfold mu_ext ma_Vec
    by_cases h : v ∈ lineasFis n F
    · rw [dif_pos h,dif_pos (enTodas.mpr h)]
    · rw [dif_neg h,dif_neg fun a => h (enTodas.mp a)]
  simp only [e]
  have h (F : Fam) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n ≥ N, 0 < n → ∀ (v v' : ℤ), v ∈ lineasFis n F →
      v' ∈ lineasFis n F → |ma_Vec w F n (fun _ => v) - ma_Vec w F n fun _ => v'| ≤ K * (|(v:ℝ)-v'|/n) := by
    obtain ⟨L,_,_,h⟩ := hw F
    obtain ⟨C,_,N,hC,h⟩ := h 4
    refine ⟨6*C,N+3,by positivity,fun n hn hp => ?_⟩
    have hx : (0:ℝ) < n := by exact_mod_cast hp
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have hm : 0 < m := by omega
    have hmx : (0:ℝ) < m := by exact_mod_cast hm
    have h := h m (by omega) hm
    have uno (v : ℤ) (hv : v ∈ lineasFis (m+2) F) (hv' : v+1 ∈ lineasFis (m+2) F) :
        |ma_Vec w F (m+2) (fun _ => v) - ma_Vec w F (m+2) fun _ => v+1| ≤ 6*C/((m+2:ℕ):ℝ) := by
      obtain ⟨x,hx0,h1,h2⟩ : ∃ x ∈ lineasFis m F, |v-x| ≤ ((4:ℕ):ℤ) ∧ |v+1-x| ≤ ((4:ℕ):ℤ) := by
        cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at hv hv' ⊢
        · exact ⟨min v (m-1),by omega,by rw [abs_le]; omega,by rw [abs_le]; omega⟩
        · exact ⟨min v (m-1),by omega,by rw [abs_le]; omega,by rw [abs_le]; omega⟩
        · exact ⟨max (1-m) (min v (m-1)),by omega,by rw [abs_le]; omega,by rw [abs_le]; omega⟩
        · exact ⟨min v (2*m-2),by omega,by rw [abs_le]; omega,by rw [abs_le]; omega⟩
      have li (s : Unit → ℤ) : (redLinea F L).licito s := fun π hπ => absurd hπ List.not_mem_nil
      have k (z : ℤ) (hz : z ∈ lineasFis (m+2) F) (hzx : |z-x| ≤ ((4:ℕ):ℤ)) :
          |ma_Vec w F (m+2) (fun _ => z) - ma_Vec w F m fun _ => x| ≤ C/m := by
        have a := (h fun _ => x).2.1 (fun _ => z-x) (fun _ => hzx) (li _) ((dentroLinea F L m _).mpr hx0)
          ((dentroLinea F L (m+2) _).mpr (by beta_reduce; rwa [add_sub_cancel]))
        simp only [avance,add_sub_cancel] at a
        exact a
      have a1 := k v hv h1
      have a2 := k (v+1) hv' h2
      rw [abs_sub_comm] at a2
      refine (abs_sub_le _ _ _).trans ((add_le_add a1 a2).trans ?_)
      rw [← add_div,div_le_div_iff₀ hmx (by positivity)]
      push_cast
      have : (1:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have dos (k : ℕ) : ∀ v : ℤ, v ∈ lineasFis (m+2) F → v+k ∈ lineasFis (m+2) F →
        |ma_Vec w F (m+2) (fun _ => v) - ma_Vec w F (m+2) fun _ => v+k| ≤ k*(6*C/((m+2:ℕ):ℝ)) := by
      induction k with
      | zero => intro v _ _; simp
      | succ k ih =>
        intro v hv hv'
        have hi : v+k ∈ lineasFis (m+2) F := by
          cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at hv hv' ⊢ <;> omega
        have a := ih v hv hi
        have b := uno (v+k) hi (by rw [add_assoc]; exact_mod_cast hv')
        rw [add_assoc] at b
        refine (abs_sub_le _ _ _).trans ((add_le_add a (by exact_mod_cast b)).trans (le_of_eq ?_))
        push_cast; ring
    have tres (v v' : ℤ) (hv : v ∈ lineasFis (m+2) F) (hv' : v' ∈ lineasFis (m+2) F) (hvv : v ≤ v') :
        |ma_Vec w F (m+2) (fun _ => v) - ma_Vec w F (m+2) fun _ => v'| ≤ 6*C*(|(v:ℝ)-v'|/((m+2:ℕ):ℝ)) := by
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hvv)
      obtain rfl : v' = v+k := by omega
      refine (dos k v hv hv').trans (le_of_eq ?_)
      push_cast
      rw [show (v:ℝ)-(v+k) = -(k:ℝ) by ring,abs_neg,Nat.abs_cast]
      ring
    intro v v' hv hv'
    rcases le_total v v' with a | a
    · exact tres v v' hv hv' a
    · rw [abs_sub_comm,abs_sub_comm (v:ℝ)]
      exact tres v' v hv' hv a
  choose K N hK h using h
  refine ⟨∑ F, K F,univ.sup N,sum_nonneg fun F _ => hK F,fun n hn hp F v v' hv hv' => ?_⟩
  exact (h F n ((le_sup (mem_univ F)).trans hn) hp v v' hv hv').trans
    (mul_le_mul_of_nonneg_right (single_le_sum (f := K) (fun F _ => hK F) (mem_univ F)) (by positivity))

/-! ## 2. La hija de la solución casi resuelve la ecuación de la madre -/

/-- Lo que se pide de la inversa desde un tamaño: resuelve por la izquierda y sus filas están acotadas. -/
def mu_Resuelve (T : ∀ n, Fin n → Fin n → ℝ) (m w : ∀ n, LinFis n → ℝ) (C : ℝ) (N : ℕ) : Prop :=
  0 ≤ C ∧ ∀ n ≥ N, 0 < n → (1 + matH n fun i j => T n i j / n).mulVec (w n) = m n ∧
    ∃ X : Matrix (LinFis n) (LinFis n) ℝ, X * (1 + matH n fun i j => T n i j / n) = 1 ∧ ∀ i, ∑ j, |X i j| ≤ C

/-- La solución de la ecuación cambia O(1/n²) de una línea a su hija. -/
theorem mu_respuestaTriple {T : ∀ n, Fin n → Fin n → ℝ} (hT : MuestraTabla T) {m w : ∀ n, LinFis n → ℝ}
    (hm : MuestraLinea m) (hw : LineaRegular w) {Cx : ℝ} {Nx : ℕ} (hr : mu_Resuelve T m w Cx Nx) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l : LinFis n, |w (3*n) (mu_linea l) - w n l| ≤ C/(n:ℝ)^2 := by
  obtain ⟨A,Na,hA,ha⟩ := mu_cotaRegular hw
  obtain ⟨rT,p,_,Ct,Nt,hCt,ht⟩ := hT
  obtain ⟨_,μ,_,Cm,Nm,hCm,hm⟩ := hm
  have vR (G : Fam) : TablaRegular fun n i j => T n i j * mu_S G (w n) i j := by
    refine rT.co_mul (co_tablaSuma univ (T := fun F n i j => if G = F then 0 else w n (ma_Lin n F (i,j)))
      fun F _ => ?_)
    by_cases h : G = F
    · simp only [if_pos h]; exact co_tablaCte 0
    · simp only [if_neg h]; exact hw.co_lectura F
  choose Cv Nv hCv hv using fun G => mu_triple (vR G)
  choose Cu Nu hCu hu using fun G => mu_triple (hw.co_lectura G)
  let C₁ : ℝ := (∑ G, Cv G) + 24*A*Ct + ((∑ G, Cu G) + ∑ G, Cu G) + 2*Cm
  have sv : 0 ≤ ∑ G, Cv G := sum_nonneg fun G _ => hCv G
  have su : 0 ≤ ∑ G, Cu G := sum_nonneg fun G _ => hCu G
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨Cx*C₁,Nx+Na+Nt+Nm+univ.sup Nv+univ.sup Nu,mul_nonneg hr.1 hC₁,fun n hn hp l => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hx2 : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hNv (G : Fam) : n ≥ Nv G := (le_sup (f := Nv) (mem_univ G)).trans (by omega)
  have hNu (G : Fam) : n ≥ Nu G := (le_sup (f := Nu) (mem_univ G)).trans (by omega)
  obtain ⟨e1,X,X1,X2⟩ := hr.2 n (by omega) hp
  obtain ⟨e3,_⟩ := hr.2 (3*n) (by omega) (by omega)
  let u : LinFis n → ℝ := fun l => w (3*n) (mu_linea l)
  have hu0 (l : LinFis n) : |u l| ≤ A := ha (3*n) (by omega) (by omega) _
  have clave (l : LinFis n) :
      |(1 + matH n fun i j => T n i j / n).mulVec (fun l => u l - w n l) l| ≤ C₁/(n:ℝ)^2 := by
    have z0 : (0:ℤ) ∈ Ico (0:ℤ) n := by rw [mem_Ico]; omega
    have z1 : 3*(0:ℤ)+1 ∈ Ico (0:ℤ) (3*n:ℕ) := by rw [mem_Ico]; omega
    have lC : (Fam.C,(0:ℤ)) ∈ todasFis n := enTodas.mpr z0
    have lR : (Fam.R,(0:ℤ)) ∈ todasFis n := enTodas.mpr z0
    have a1 := mu_accion (T n) u z0 z0 l
    have a3 := mu_accion (T (3*n)) (w (3*n)) z1 z1 (mu_linea l)
    rw [e3] at a3
    have a2 := congrFun e1 l
    have b1 := hv l.val.1 n (hNv _) hp l
    have b2 := hu .R n (hNu _) hp ⟨(.C,0),lC⟩
    have b3 := hu .C n (hNu _) hp ⟨(.R,0),lR⟩
    have s1 (G : Fam) (i j : Fin n) : mu_S G (w (3*n)) (mu_hijo i) (mu_hijo j) = mu_S G u i j := by
      unfold mu_S
      exact sum_congr rfl fun F _ => by rw [← mu_lineaCasilla]
    have s2 (G : Fam) (i j : Fin n) :
        w (3*n) (ma_Lin (3*n) G (mu_hijo i,mu_hijo j)) = u (ma_Lin n G (i,j)) := by
      rw [← mu_lineaCasilla]
    simp only [s1] at b1
    simp only [s2] at b2 b3
    have b4 : |ma_Mar n (fun i j => T (3*n) (mu_hijo i) (mu_hijo j) * mu_S l.val.1 u i j) l.val -
        ma_Mar n (fun i j => T n i j * mu_S l.val.1 u i j) l.val| ≤ 3*(2*Ct/(n:ℝ)^2*(4*A)) := by
      refine mu_margenCerca hp (by positivity) (fun i j => ?_) l.val
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (mu_tablaTriple hCt ht (by omega) hp i j) (mu_sCota hA hu0 i j) (abs_nonneg _)
        (by positivity)
    have b5 : |m (3*n) (mu_linea l) - m n l| ≤ 2*Cm/(n:ℝ)^2 := by
      have c1 := hm (3*n) (by omega) (by omega) (mu_linea l)
      have c2 := hm n (by omega) hp l
      rw [mu_lineaCentro] at c1
      have c3 : Cm/((3*n:ℕ):ℝ)^2 ≤ Cm/(n:ℝ)^2 :=
        div_le_div_of_nonneg_left hCm (by positivity) (by gcongr; exact_mod_cast (by omega : n ≤ 3*n))
      rw [abs_sub_comm] at c2
      refine (abs_sub_le _ _ _).trans ((add_le_add (c1.trans c3) c2).trans (le_of_eq ?_))
      ring
    have q1 : Cv l.val.1/(n:ℝ)^2 ≤ (∑ G, Cv G)/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right (single_le_sum (f := Cv) (fun G _ => hCv G) (mem_univ _)) hx2.le
    have q2 (G : Fam) : Cu G/(n:ℝ)^2 ≤ (∑ G, Cu G)/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right (single_le_sum (f := Cu) (fun G _ => hCu G) (mem_univ _)) hx2.le
    have hs : |signoAx l.val.1/2| ≤ 1 := by
      cases l.val.1 <;> simp only [signoAx] <;> norm_num [abs_le]
    have a4 : (1 + matH n fun i j => T n i j / n).mulVec (fun l => u l - w n l) l =
        (1 + matH n fun i j => T n i j / n).mulVec u l - m n l := by
      rw [← a2]
      exact congrFun (Matrix.mulVec_sub _ u (w n)) l
    change |ma_Mar (3*n) (fun i j => T (3*n) i j * mu_S l.val.1 (w (3*n)) i j) (mu_linea l).val - _| ≤ _ at b1
    change |ma_Mar (3*n) (fun i j => w (3*n) (ma_Lin (3*n) .R (i,j))) (.C,3*0+1) - _| ≤ _ at b2
    change |ma_Mar (3*n) (fun i j => w (3*n) (ma_Lin (3*n) .C (i,j))) (.R,3*0+1) - _| ≤ _ at b3
    change m (3*n) (mu_linea l) = u l + ma_Mar (3*n) (fun i j => T (3*n) i j * mu_S l.val.1 (w (3*n)) i j)
      (mu_linea l).val + signoAx l.val.1/2 * _ at a3
    rw [a4,a1]
    rw [a3] at b5
    generalize ma_Mar (3*n) (fun i j => T (3*n) i j * mu_S l.val.1 (w (3*n)) i j) (mu_linea l).val = M3 at b1 b5
    generalize ma_Mar (3*n) (fun i j => w (3*n) (ma_Lin (3*n) .R (i,j))) (.C,3*0+1) = R3 at b2 b5
    generalize ma_Mar (3*n) (fun i j => w (3*n) (ma_Lin (3*n) .C (i,j))) (.R,3*0+1) = C3 at b3 b5
    generalize ma_Mar n (fun i j => T (3*n) (mu_hijo i) (mu_hijo j) * mu_S l.val.1 u i j) l.val = M' at b1 b4
    generalize ma_Mar n (fun i j => T n i j * mu_S l.val.1 u i j) l.val = M1 at b4 ⊢
    generalize ma_Mar n (fun i j => u (ma_Lin n .R (i,j))) (.C,0) = R1 at b2 ⊢
    generalize ma_Mar n (fun i j => u (ma_Lin n .C (i,j))) (.R,0) = C1 at b3 ⊢
    generalize signoAx l.val.1/2 = σ at hs b5 ⊢
    have g1 : |σ*((R1-R3)-(C1-C3))| ≤ |R3-R1| + |C3-C1| := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ((abs_sub _ _).trans (le_of_eq ?_))
      rw [abs_sub_comm R1,abs_sub_comm C1]
    have g2 : u l + M1 + σ*(R1-C1) - m n l = -(M'-M1) + -(M3-M') + σ*((R1-R3)-(C1-C3)) +
        (u l + M3 + σ*(R3-C3) - m n l) := by ring
    have g3 : C₁/(n:ℝ)^2 = 3*(2*Ct/(n:ℝ)^2*(4*A)) + (∑ G, Cv G)/(n:ℝ)^2 +
        ((∑ G, Cu G)/(n:ℝ)^2 + (∑ G, Cu G)/(n:ℝ)^2) + 2*Cm/(n:ℝ)^2 := by simp only [C₁]; ring
    rw [g2,g3]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)) b5)
    · rw [abs_neg]; exact b4
    · rw [abs_neg]; exact b1.trans q1
    · exact g1.trans (add_le_add (b2.trans (q2 .R)) (b3.trans (q2 .C)))
  have := mu_invierte X1 X2 (by positivity : 0 ≤ C₁/(n:ℝ)^2) clave l
  rwa [← mul_div_assoc] at this

end
end ReinasTercero
