import ReinasFormulas.MuestrasH

/-! # Muestras, parte I: la ecuación en las muestras de una función

Para ω lipschitziana en cada tramo, (I + H_n) ω_n − m_n son las muestras de una función lipschitziana E, con
error O(1/n) y constantes que sólo dependen de las de ω (`mu_casiEcuacion`). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {n : ℕ}

/-! ## 1. Funciones de las líneas -/

/-- Lipschitziana y acotada en cada tramo, con constantes comunes. -/
def mu_Buena (K A : ℝ) (ω : Fam → ℝ → ℝ) : Prop :=
  (∀ F, cm_Lip1 (tramoL F) (ω F) K) ∧ ∀ F, ∀ t ∈ tramoL F, |ω F t| ≤ A

/-- Las muestras en los centros. -/
def mu_mues (ω : Fam → ℝ → ℝ) (n : ℕ) (l : LinFis n) : ℝ := ω l.val.1 (centroL l.val/n)

/-- La suma de ω en las líneas de un punto que no son de la familia G. -/
def mu_sP (G : Fam) (ω : Fam → ℝ → ℝ) (x y : ℝ) : ℝ := ∑ F, if G = F then 0 else ω F (cf F 0 * x + cf F 1 * y)

/-- La forma de la línea F de un punto del cuadrado está en su tramo. -/
theorem mu_formaEn (F : Fam) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    cf F 0 * x + cf F 1 * y ∈ tramoL F := by
  cases F <;> simp [cf,tramoL] at * <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- La forma es lipschitziana en el punto. -/
theorem mu_formaLip (F : Fam) (x y x' y' : ℝ) :
    |cf F 0 * x + cf F 1 * y - (cf F 0 * x' + cf F 1 * y')| ≤ |x-x'| + |y-y'| := by
  have c0 : |cf F 0| ≤ 1 := by cases F <;> simp [cf]
  have c1 : |cf F 1| ≤ 1 := by cases F <;> simp [cf]
  have e : cf F 0 * x + cf F 1 * y - (cf F 0 * x' + cf F 1 * y') = cf F 0 * (x-x') + cf F 1 * (y-y') := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_left (abs_nonneg _) c0
  · exact mul_le_of_le_one_left (abs_nonneg _) c1

/-- Son cuatro familias. -/
theorem mu_familias (c : ℝ) : ∑ _F : Fam, c = 4*c := by rw [sum_const,nsmul_eq_mul]; rfl

/-- La suma en las otras líneas es lipschitziana. -/
theorem mu_sPLip {K A : ℝ} (hK : 0 ≤ K) {ω : Fam → ℝ → ℝ} (h : mu_Buena K A ω) (G : Fam) :
    cm_Lip2 (mu_sP G ω) (4*K) := by
  intro x y x' y' hx hy hx' hy'
  unfold mu_sP
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => K*(|x-x'|+|y-y'|)) fun F _ => ?_).trans
    (le_of_eq ?_))
  · split_ifs
    · rw [sub_zero,abs_zero]; positivity
    · exact (h.1 F _ (mu_formaEn F hx hy) _ (mu_formaEn F hx' hy')).trans
        (mul_le_mul_of_nonneg_left (mu_formaLip F x y x' y') hK)
  · rw [mu_familias]; ring

/-- La suma en las otras líneas está acotada. -/
theorem mu_sPCota {K A : ℝ} (hA : 0 ≤ A) {ω : Fam → ℝ → ℝ} (h : mu_Buena K A ω) (G : Fam) {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) : |mu_sP G ω x y| ≤ 4*A := by
  unfold mu_sP
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => A) fun F _ => ?_).trans
    (le_of_eq (mu_familias A)))
  split_ifs
  · rw [abs_zero]; exact hA
  · exact h.2 F _ (mu_formaEn F hx hy)

/-- Leer las muestras en la línea F de una casilla. -/
theorem mu_muesLee (ω : Fam → ℝ → ℝ) (F : Fam) (i j : Fin n) : mu_mues ω n (ma_Lin n F (i,j)) =
    ω F (cf F 0 * ((((i:ℕ):ℝ)+1/2)/n) + cf F 1 * ((((j:ℕ):ℝ)+1/2)/n)) := by
  unfold mu_mues
  have e : centroL (ma_Lin n F (i,j)).val/n = cf F 0 * ((((i:ℕ):ℝ)+1/2)/n) + cf F 1 * ((((j:ℕ):ℝ)+1/2)/n) := by
    rw [show (ma_Lin n F (i,j)).val = lineaC n F (i,j) from rfl,cm_centroLinea]; ring
  rw [e]; rfl

/-- La media de una función en los centros de los ejes. -/
theorem mu_mediaEje {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) {ω : Fam → ℝ → ℝ} (h : mu_Buena K A ω) :
    ∃ J : ℝ, ∀ n, 0 < n →
      |ma_Mar n (fun i j => mu_mues ω n (ma_Lin n .R (i,j))) (.C,0) -
        ma_Mar n (fun i j => mu_mues ω n (ma_Lin n .C (i,j))) (.R,0) - J| ≤ 2*(4*K+A)/n := by
  obtain ⟨ψ,a1,a2⟩ := mu_integral (p := fun x _ => ω .R x) hK hA (fun x y x' y' hx _ hx' _ =>
    (h.1 .R x hx x' hx').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hK))
    fun x hx _ _ => h.2 .R x hx
  obtain ⟨φ,b1,b2⟩ := mu_integral (p := fun _ y => ω .C y) hK hA (fun x y x' y' _ hy _ hy' =>
    (h.1 .C y hy y' hy').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hK))
    fun _ _ y hy => h.2 .C y hy
  refine ⟨ψ .C 0 - φ .R 0,fun n hn => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have z0 : (0:ℤ) ∈ Ico (0:ℤ) n := by rw [mem_Ico]; omega
  have lC : (Fam.C,(0:ℤ)) ∈ todasFis n := enTodas.mpr z0
  have lR : (Fam.R,(0:ℤ)) ∈ todasFis n := enTodas.mpr z0
  have c1 := a2 n hn ⟨_,lC⟩
  have c2 := b2 n hn ⟨_,lR⟩
  have o : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have d1 := a1 .C _ (cm_centroEn hn ⟨_,lC⟩) 0 o
  have d2 := b1 .R _ (cm_centroEn hn ⟨_,lR⟩) 0 o
  have e1 : (fun i j => mu_mues ω n (ma_Lin n .R (i,j))) = fun i _ : Fin n => ω .R ((((i:ℕ):ℝ)+1/2)/n) := by
    funext i j; rw [mu_muesLee]; simp [cf]
  have e2 : (fun i j => mu_mues ω n (ma_Lin n .C (i,j))) = fun _ j : Fin n => ω .C ((((j:ℕ):ℝ)+1/2)/n) := by
    funext i j; rw [mu_muesLee]; simp [cf]
  rw [e1,e2]
  have r : |centroL (Fam.C,(0:ℤ))/(n:ℝ) - 0| ≤ 1/n := by
    simp only [centroL,Int.cast_zero,zero_add,sub_zero]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hx.le
  have r' : |centroL (Fam.R,(0:ℤ))/(n:ℝ) - 0| ≤ 1/n := r
  have k1 := d1.trans (mul_le_mul_of_nonneg_left r (by positivity))
  have k2 := d2.trans (mul_le_mul_of_nonneg_left r' (by positivity))
  rw [abs_le] at c1 c2 k1 k2 ⊢
  have w : 2*(4*K+A)/(n:ℝ) = 2*K/n + 2*K/n + (2*K+A)*(1/n) + (2*K+A)*(1/n) := by ring
  rw [w]
  constructor <;> linarith [c1.1,c1.2,c2.1,c2.2,k1.1,k1.2,k2.1,k2.2]

/-- La ecuación en las muestras de ω, con constantes que sólo dependen de K y A. -/
theorem mu_casiEcuacion {T : ∀ n, Fin n → Fin n → ℝ} (hT : MuestraTabla T) {m : ∀ n, LinFis n → ℝ}
    (hm : MuestraLinea m) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) : ∃ (C₁ K₁ : ℝ) (N₁ : ℕ), 0 ≤ C₁ ∧ 0 ≤ K₁ ∧
    ∀ ω, mu_Buena K A ω → ∃ E : Fam → ℝ → ℝ, (∀ F, cm_Lip1 (tramoL F) (E F) K₁) ∧ ∀ n ≥ N₁, 0 < n →
      ∀ l : LinFis n, |(1 + matH n fun i j => T n i j / n).mulVec (mu_mues ω n) l - m n l -
        E l.val.1 (centroL l.val/n)| ≤ C₁/n := by
  obtain ⟨_,p,⟨L₀,hL₀⟩,Ct,Nt,hCt,ht⟩ := hT
  obtain ⟨_,μ,hμ,Cm,Nm,hCm,hm⟩ := hm
  obtain ⟨Kμ,_,hKμ,_,μ1,_⟩ := cm_cotaLinea hμ
  have hL : 0 ≤ max L₀ 0 := le_max_right _ _
  have lip : cm_Lip2 p (max L₀ 0) := cm_Lip2.sube (p := p) hL₀ (le_max_left _ _)
  generalize max L₀ 0 = L at hL lip
  have cota := lip.cota hL
  have hB : 0 ≤ |p 0 0| + 2*L := by positivity
  generalize |p 0 0| + 2*L = B at hB cota
  let L' : ℝ := B*(4*K)+4*A*L
  have hL' : 0 ≤ L' := by positivity
  refine ⟨12*A*Ct + 2*L' + 2*(4*K+A) + Cm,K + (2*L'+B*(4*A)) + Kμ,max Nt Nm,by positivity,by positivity,
    fun ω hω => ?_⟩
  have pl (G : Fam) : cm_Lip2 (fun x y => p x y * mu_sP G ω x y) L' := fun x y x' y' a b c d =>
    (cm_prod (cota x y a b) (mu_sPCota hA hω G c d) (lip x y x' y' a b c d)
      (mu_sPLip hK hω G x y x' y' a b c d)).trans (le_of_eq (by simp only [L']; ring))
  have pc (G : Fam) : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |p x y * mu_sP G ω x y| ≤ B*(4*A) := by
    intro x hx y hy
    rw [abs_mul]
    exact mul_le_mul (cota x y hx hy) (mu_sPCota hA hω G hx hy) (abs_nonneg _) hB
  choose ψ ψ1 ψ2 using fun G => mu_integral hL' (by positivity : 0 ≤ B*(4*A)) (pl G) (pc G)
  obtain ⟨J,hJ⟩ := mu_mediaEje hK hA hω
  refine ⟨fun G t => ω G t + ψ G G t + signoAx G/2*J - μ G t,fun G s hs t ht => ?_,fun n hn hp l => ?_⟩
  · have h1 := hω.1 G s hs t ht
    have h2 := ψ1 G G s hs t ht
    have h3 : |-(μ G s - μ G t)| ≤ Kμ*|s-t| := by rw [abs_neg]; exact μ1 G s hs t ht
    have e : ω G s + ψ G G s + signoAx G/2*J - μ G s - (ω G t + ψ G G t + signoAx G/2*J - μ G t) =
        (ω G s - ω G t) + (ψ G G s - ψ G G t) + -(μ G s - μ G t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans
      (le_of_eq ?_))
    ring
  · have hx : (0:ℝ) < n := by exact_mod_cast hp
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
    have baja {D : ℝ} (hD : 0 ≤ D) : D/(n:ℝ)^2 ≤ D/n :=
      div_le_div_of_nonneg_left hD hx (le_self_pow₀ h1 two_ne_zero)
    have z0 : (0:ℤ) ∈ Ico (0:ℤ) n := by rw [mem_Ico]; omega
    rw [mu_accion (T n) (mu_mues ω n) z0 z0 l]
    have s (G : Fam) (i j : Fin n) : mu_S G (mu_mues ω n) i j =
        mu_sP G ω ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n) := by
      unfold mu_S mu_sP
      exact sum_congr rfl fun F _ => by rw [mu_muesLee]
    have a1 : |ma_Mar n (fun i j => T n i j * mu_S l.val.1 (mu_mues ω n) i j) l.val -
        ma_Mar n (fun i j => p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n) *
          mu_sP l.val.1 ω ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)) l.val| ≤ 3*(Ct/(n:ℝ)^2*(4*A)) := by
      refine mu_margenCerca hp (by positivity) (fun i j => ?_) l.val
      rw [s,← sub_mul,abs_mul]
      exact mul_le_mul (ht n (le_of_max_le_left hn) hp i j)
        (mu_sPCota hA hω _ (cm_casillaEn hp i) (cm_casillaEn hp j)) (abs_nonneg _) (by positivity)
    have a2 := ψ2 l.val.1 n hp l
    have a3 := hJ n hp
    have a4 := hm n (le_of_max_le_right hn) hp l
    have hs : |signoAx l.val.1/2| ≤ 1 := by
      cases l.val.1 <;> simp only [signoAx] <;> norm_num [abs_le]
    have b1 := baja (by positivity : 0 ≤ 12*A*Ct)
    have b4 := baja hCm
    change |mu_mues ω n l + _ + _ - m n l - (mu_mues ω n l + _ + _ - _)| ≤ _
    generalize ma_Mar n (fun i j => T n i j * mu_S l.val.1 (mu_mues ω n) i j) l.val = M at a1 ⊢
    generalize ma_Mar n (fun i j => p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n) *
          mu_sP l.val.1 ω ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)) l.val = M' at a1 a2
    generalize ma_Mar n (fun i j => mu_mues ω n (ma_Lin n .R (i,j))) (.C,0) -
        ma_Mar n (fun i j => mu_mues ω n (ma_Lin n .C (i,j))) (.R,0) = D at a3 ⊢
    generalize signoAx l.val.1/2 = σ at hs ⊢
    generalize ψ l.val.1 l.val.1 (centroL l.val/n) = q at a2 ⊢
    generalize μ l.val.1 (centroL l.val/n) = r at a4 ⊢
    have g1 : |σ*(D-J)| ≤ 2*(4*K+A)/n := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans a3
    have e : mu_mues ω n l + M + σ*D - m n l - (mu_mues ω n l + q + σ*J - r) =
        (M-M') + (M'-q) + σ*(D-J) + -(m n l - r) := by ring
    have e2 : (12*A*Ct + 2*L' + 2*(4*K+A) + Cm)/(n:ℝ) = 12*A*Ct/n + 2*L'/n + 2*(4*K+A)/n + Cm/n := by ring
    rw [e,e2]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ?_ a2)) g1)) ?_)
    · refine (a1.trans (le_of_eq ?_)).trans b1
      ring
    · rw [abs_neg]; exact a4.trans b4

end
end ReinasTercero
