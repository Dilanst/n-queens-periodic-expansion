import ReinasMalla.MasasB
import ReinasEstabilidad.Fisica
import ReinasEnergia.Segundo

/-! # Los datos del perfil y de la raíz en las líneas físicas, y la contracción. Demostrado. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasTaylor ReinasGanancia ReinasEnergia ReinasEquilibrio
noncomputable section
open scoped Classical

variable {n : ℕ}

/-- Indicador de línea oblicua. -/
def ma_Vac : Fam → ℝ
  | .R => 0
  | .C => 0
  | .D => 1
  | .A => 1

/-- Defecto de los márgenes normalizados del perfil. -/
def ma_Psi (P : Perfil) (n : ℕ) (l : LinFis n) : ℝ :=
  ma_Mar n (peso P) l.val + ma_Vac l.val.1 * ma_Fac P n l.val - 1

/-- Los márgenes por hojas dan los de las líneas físicas. Los índices de relleno no aparecen. -/
theorem ma_margenes (hn : 0 < n) {P : Perfil} {ε : ℝ} (h : Margenes n P ε) (l : LinFis n) :
    |ma_Psi P n l| ≤ ε := by
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hr,hc,hd,ha⟩ := h
  obtain ⟨⟨F,v⟩,hl⟩ := l
  have hv := enTodas.mp hl
  have junta (s : ℝ) (g : Fin n → Fin n → ℝ)
      (e : ∀ i j : Fin n, peso P i j * delta (F,v) (lineaC n F (i,j)) = g i j) (hs : ∑ i, ∑ j, g i j = s) :
      ma_Mar n (peso P) (F,v) = 1/(n:ℝ) * s := by
    unfold ma_Mar
    rw [Fintype.sum_prod_type,← hs]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
  unfold ma_Psi
  cases F
  · have hv := mem_Ico.mp hv
    let i : Fin n := ⟨v.toNat,by omega⟩
    dsimp only
    rw [junta (∑ j, peso P i j) (fun i' j => if i' = i then peso P i' j else 0) (fun i' j => ?_) ?_]
    · simpa [ma_Vac] using hr i
    · rw [sum_comm]; exact sum_congr rfl fun j _ => by simp
    · unfold delta lineaC
      dsimp only
      by_cases a : i' = i
      · subst a; simp [i,idx,hv.1]
      · rw [if_neg a,if_neg fun b => a (Fin.ext ?_),mul_zero]
        have := (Prod.mk.inj b).2
        simp only [idx] at this
        simp only [i]; omega
  · have hv := mem_Ico.mp hv
    let j : Fin n := ⟨v.toNat,by omega⟩
    dsimp only
    rw [junta (∑ i, peso P i j) (fun i j' => if j' = j then peso P i j' else 0) (fun i j' => ?_) ?_]
    · simpa [ma_Vac] using hc j
    · exact sum_congr rfl fun i _ => by simp
    · unfold delta lineaC
      dsimp only
      by_cases a : j' = j
      · subst a; simp [j,idx,hv.1]
      · rw [if_neg a,if_neg fun b => a (Fin.ext ?_),mul_zero]
        have := (Prod.mk.inj b).2
        simp only [idx] at this
        simp only [j]; omega
  · have hv := mem_Ioo.mp hv
    let k : Fin (2*n) := ⟨(v+n).toNat,by omega⟩
    have hk : ((k.val:ℝ)/n-1) = (v:ℝ)/n := by
      have : ((k.val:ℤ):ℝ) = ((v+n:ℤ):ℝ) := by simp only [k]; rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at this
      rw [this]; push_cast; field_simp
    have h1 := hd k
    dsimp only
    rw [junta _ (fun i j => if idD i j = k then peso P i j else 0) (fun i j => ?_) rfl]
    · rw [hk] at h1
      rw [show ma_Fac P n (.D,v) = P.resta ((v:ℝ)/n) from rfl,show ma_Vac .D = 1 from rfl]
      convert h1 using 2; ring
    · have a : (Fam.D,v) = lineaC n .D (i,j) ↔ idD i j = k := by
        simp only [lineaC,idx,Prod.mk.injEq,true_and,Fin.ext_iff,idD,k]; omega
      unfold delta
      dsimp only
      rw [if_congr a rfl rfl]; split_ifs <;> simp
  · have hv := mem_Ico.mp hv
    let k : Fin (2*n) := ⟨(v+1).toNat,by omega⟩
    have hk : ((k.val:ℝ)/n) = ((v:ℝ)+1)/n := by
      have : ((k.val:ℤ):ℝ) = ((v+1:ℤ):ℝ) := by simp only [k]; rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at this
      rw [this]; push_cast; rfl
    have h1 := ha k
    dsimp only
    rw [junta _ (fun i j => if idA i j = k then peso P i j else 0) (fun i j => ?_) rfl]
    · rw [hk] at h1
      rw [show ma_Fac P n (.A,v) = P.suma (((v:ℝ)+1)/n) from rfl,show ma_Vac .A = 1 from rfl]
      convert h1 using 2; ring
    · have a : (Fam.A,v) = lineaC n .A (i,j) ↔ idA i j = k := by
        simp only [lineaC,idx,Prod.mk.injEq,true_and,Fin.ext_iff,idA,k]; omega
      unfold delta
      dsimp only
      rw [if_congr a rfl rfl]; split_ifs <;> simp

/-- `Ajuste` en las líneas físicas. -/
theorem ma_ajuste (hn : 0 < n) {V P : Perfil} {ε : ℝ} (h : Ajuste n V P ε) (l : LinFis n) :
    |ma_Fac V n l.val - ma_Fac P n l.val| ≤ ε := by
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hr,hc,hd,ha⟩ := h
  obtain ⟨⟨F,v⟩,hl⟩ := l
  have hv := enTodas.mp hl
  cases F
  · have hv := mem_Ico.mp hv
    have h1 := hr ⟨v.toNat,by omega⟩
    have hk : medio (n:=n) ⟨v.toNat,by omega⟩ = ((v:ℝ)+1/2)/n := by
      have : ((v.toNat:ℤ):ℝ) = (v:ℝ) := by rw [Int.toNat_of_nonneg hv.1]
      rw [Int.cast_natCast] at this
      unfold medio; simp only [this]
    rw [hk] at h1; exact h1
  · have hv := mem_Ico.mp hv
    have h1 := hc ⟨v.toNat,by omega⟩
    have hk : medio (n:=n) ⟨v.toNat,by omega⟩ = ((v:ℝ)+1/2)/n := by
      have : ((v.toNat:ℤ):ℝ) = (v:ℝ) := by rw [Int.toNat_of_nonneg hv.1]
      rw [Int.cast_natCast] at this
      unfold medio; simp only [this]
    rw [hk] at h1; exact h1
  · have hv := mem_Ioo.mp hv
    have h1 := hd ⟨(v+n).toNat,by omega⟩
    have hk : nd n ⟨(v+n).toNat,by omega⟩ = (v:ℝ)/n := by
      have : (((v+n).toNat:ℤ):ℝ) = ((v+n:ℤ):ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at this
      unfold nd; simp only [this]; push_cast; field_simp
    rw [hk] at h1; exact h1
  · have hv := mem_Ico.mp hv
    have h1 := ha ⟨(v+1).toNat,by omega⟩
    have hk : na n ⟨(v+1).toNat,by omega⟩ = ((v:ℝ)+1)/n := by
      have : (((v+1).toNat:ℤ):ℝ) = ((v+1:ℤ):ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at this
      unfold na; simp only [this]; push_cast; rfl
    rw [hk] at h1; exact h1

/-- El nodo de cada línea está en el dominio de su factor. -/
theorem ma_nodo (hn : 0 < n) (l : LinFis n) : match l.val with
    | (.R,v) => ((v:ℝ)+1/2)/n ∈ Set.Icc (0:ℝ) 1
    | (.C,v) => ((v:ℝ)+1/2)/n ∈ Set.Icc (0:ℝ) 1
    | (.D,v) => (v:ℝ)/n ∈ Set.Icc (-1:ℝ) 1
    | (.A,v) => ((v:ℝ)+1)/n ∈ Set.Icc (0:ℝ) 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨⟨F,v⟩,hl⟩ := l
  have hv := enTodas.mp hl
  cases F <;> simp only [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  · have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ)+1 ≤ n := by exact_mod_cast h.2
    constructor <;> linarith
  · have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ)+1 ≤ n := by exact_mod_cast h.2
    constructor <;> linarith
  · have h := mem_Ioo.mp hv
    have h1 : -(n:ℝ) < v := by exact_mod_cast h.1
    have h2 : (v:ℝ) < n := by exact_mod_cast h.2
    constructor <;> linarith
  · have h := mem_Ico.mp hv
    have h1 : (0:ℝ) ≤ v := by exact_mod_cast h.1
    have h2 : (v:ℝ) < 2*n-1 := by exact_mod_cast h.2
    constructor <;> linarith

/-- Los factores están entre dos constantes positivas. -/
theorem ma_bandas {P : Perfil} (hP : Fisico P) : ∃ α U : ℝ, 0 < α ∧ 0 ≤ U ∧ ∀ n : ℕ, 0 < n → ∀ l : LinFis n,
    α ≤ ma_Fac P n l.val ∧ |ma_Fac P n l.val| ≤ U := by
  obtain ⟨⟨r,hr,er⟩,⟨c,hc,ec⟩,⟨d,hd,ed⟩,⟨a,ha,ea⟩⟩ := bandasPos hP
  obtain ⟨R,hR⟩ := hP.r
  obtain ⟨C,hC⟩ := hP.c
  obtain ⟨D,hD⟩ := hP.d
  obtain ⟨A,hA⟩ := hP.s
  have r0 := hR.1
  have c0 := hC.1
  have d0 := hD.1
  have a0 := hA.1
  refine ⟨min (min r c) (min d a),R+C+D+A,lt_min (lt_min hr hc) (lt_min hd ha),by positivity,fun n hn l => ?_⟩
  have h := ma_nodo hn l
  obtain ⟨⟨F,v⟩,hl⟩ := l
  cases F
  · exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (er _ h),(hR.2.1 _ h).trans (by linarith)⟩
  · exact ⟨((min_le_left _ _).trans (min_le_right _ _)).trans (ec _ h),(hC.2.1 _ h).trans (by linarith)⟩
  · exact ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (ed _ h),(hD.2.1 _ h).trans (by linarith)⟩
  · exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans (ea _ h),(hA.2.1 _ h).trans (by linarith)⟩

theorem ma_cotaPeso {P : Perfil} {U : ℝ} (h : ∀ l : LinFis n, |ma_Fac P n l.val| ≤ U) (i j : Fin n) :
    |peso P i j| ≤ U^4 := by
  rw [ma_peso,abs_prod]
  have : ∀ F ∈ (univ : Finset Fam), |ma_Fac P n (lineaC n F (i,j))| ≤ U := fun F _ => h (ma_Lin n F (i,j))
  exact (prod_le_prod (fun _ _ => abs_nonneg _) this).trans (le_of_eq (by rw [prod_const]; rfl))

/-! ## El polinomio de una casilla -/

theorem ma_tres {r x y z : ℝ} (hr : r ≤ 1) (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r) :
    |(1+x)*(1+y)*(1+z) - 1| ≤ 7*r := by
  have h0 : 0 ≤ r := (abs_nonneg x).trans hx
  have dos {a b : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : |a*b| ≤ r := by
    rw [abs_mul]; exact (mul_le_mul ha (hb.trans hr) (abs_nonneg _) h0).trans (le_of_eq (mul_one r))
  have h1 := dos hx hy
  have h2 := dos hy hz
  have h3 := dos hx hz
  have h4 := dos h1 hz
  have e : (1+x)*(1+y)*(1+z) - 1 = x+y+z+x*y+y*z+x*z+x*y*z := by ring
  rw [e]
  rw [abs_le] at *
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

theorem ma_difQ {u v : LinFis n → ℝ} {r δ : ℝ} (hr : r ≤ 1) (hu : ∀ l, |u l| ≤ r) (hv : ∀ l, |v l| ≤ r)
    (hd : ∀ l, |u l - v l| ≤ δ) (i j : Fin n) : |ma_Q n u i j - ma_Q n v i j| ≤ 28*r*δ := by
  unfold ma_Q
  simp only [ma_prodFam,ma_sumaFam]
  generalize ma_Lin n .R (i,j) = a
  generalize ma_Lin n .C (i,j) = b
  generalize ma_Lin n .D (i,j) = c
  generalize ma_Lin n .A (i,j) = d
  have h1 := ma_tres hr (hu b) (hu c) (hu d)
  have h2 := ma_tres hr (hv a) (hu c) (hu d)
  have h3 := ma_tres hr (hv a) (hv b) (hu d)
  have h4 := ma_tres hr (hv a) (hv b) (hv c)
  have par {s t : ℝ} (hs : |s| ≤ δ) (ht : |t| ≤ 7*r) : |s*t| ≤ δ*(7*r) := by
    rw [abs_mul]; exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)
  have k1 := par (hd a) h1
  have k2 := par (hd b) h2
  have k3 := par (hd c) h3
  have k4 := par (hd d) h4
  have e : (1+u a)*(1+u b)*(1+u c)*(1+u d) - 1 - (u a+u b+u c+u d) -
      ((1+v a)*(1+v b)*(1+v c)*(1+v d) - 1 - (v a+v b+v c+v d)) =
      (u a-v a)*((1+u b)*(1+u c)*(1+u d)-1) + (u b-v b)*((1+v a)*(1+u c)*(1+u d)-1) +
      (u c-v c)*((1+v a)*(1+v b)*(1+u d)-1) + (u d-v d)*((1+v a)*(1+v b)*(1+v c)-1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add k1 k2)) k3)) k4).trans (le_of_eq (by ring)))

theorem ma_difProd {u v : LinFis n → ℝ} {r δ : ℝ} (hr : r ≤ 1) (hu : ∀ l, |u l| ≤ r) (hv : ∀ l, |v l| ≤ r)
    (hd : ∀ l, |u l - v l| ≤ δ) (hδ : 0 ≤ δ) (i j : Fin n) :
    |∏ F, (1 + u (ma_Lin n F (i,j))) - ∏ F, (1 + v (ma_Lin n F (i,j)))| ≤ 32*δ := by
  have h1 := ma_difQ hr hu hv hd i j
  have h2 : |∑ F, (u (ma_Lin n F (i,j)) - v (ma_Lin n F (i,j)))| ≤ 4*δ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ δ fun F _ => hd _).trans (le_of_eq ?_))
    rw [nsmul_eq_mul]; rfl
  have e : ∏ F, (1 + u (ma_Lin n F (i,j))) - ∏ F, (1 + v (ma_Lin n F (i,j))) =
      (ma_Q n u i j - ma_Q n v i j) + ∑ F, (u (ma_Lin n F (i,j)) - v (ma_Lin n F (i,j))) := by
    unfold ma_Q; rw [sum_sub_distrib]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hr hδ]

/-! ## La iteración -/

/-- Un paso del punto fijo. -/
def ma_Teta (P : Perfil) (n : ℕ) (u : LinFis n → ℝ) : LinFis n → ℝ :=
  ((1 + matH n fun i j => peso P i j / n)⁻¹).mulVec fun l =>
    -(ma_Psi P n l * (1 + u l) + ma_Mar n (fun i j => peso P i j * ma_Q n u i j) l.val)

def ma_Iter (P : Perfil) : ℕ → ∀ n, LinFis n → ℝ
  | 0, _ => fun _ => 0
  | s+1, n => ma_Teta P n (ma_Iter P s n)

/-- La diferencia de dos pasos, con todas las constantes a la vista. -/
theorem ma_contrae (hn : 0 < n) {P : Perfil} {c a W r δ : ℝ} (hW : 0 ≤ W) (hr0 : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX : ∀ i, ∑ j, |((1 + matH n fun i j => peso P i j / n)⁻¹) i j| ≤ c) (hψ : ∀ l, |ma_Psi P n l| ≤ a)
    (hw : ∀ i j : Fin n, |peso P i j| ≤ W) {u v : LinFis n → ℝ} (hr : r ≤ 1) (hu : ∀ l, |u l| ≤ r)
    (hv : ∀ l, |v l| ≤ r) (hd : ∀ l, |u l - v l| ≤ δ) (l : LinFis n) :
    |ma_Teta P n u l - ma_Teta P n v l| ≤ c*(a + 84*W*r)*δ := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hψ l)
  have h1 (l : LinFis n) :
      |-(ma_Psi P n l * (1 + u l) + ma_Mar n (fun i j => peso P i j * ma_Q n u i j) l.val) -
        -(ma_Psi P n l * (1 + v l) + ma_Mar n (fun i j => peso P i j * ma_Q n v i j) l.val)| ≤
      (a + 84*W*r)*δ := by
    have e : -(ma_Psi P n l * (1 + u l) + ma_Mar n (fun i j => peso P i j * ma_Q n u i j) l.val) -
        -(ma_Psi P n l * (1 + v l) + ma_Mar n (fun i j => peso P i j * ma_Q n v i j) l.val) =
        -(ma_Psi P n l * (u l - v l) +
          ma_Mar n (fun i j => peso P i j * (ma_Q n u i j - ma_Q n v i j)) l.val) := by
      have : ma_Mar n (fun i j => peso P i j * (ma_Q n u i j - ma_Q n v i j)) l.val =
          ma_Mar n (fun i j => peso P i j * ma_Q n u i j) l.val -
            ma_Mar n (fun i j => peso P i j * ma_Q n v i j) l.val := by
        rw [← ma_menos]; congr 1; funext i j; ring
      rw [this]; ring
    rw [e,abs_neg]
    have k1 : |ma_Psi P n l * (u l - v l)| ≤ a*δ := by
      rw [abs_mul]; exact mul_le_mul (hψ l) (hd l) (abs_nonneg _) ha
    have k2 := ma_cotaMargen hn (c := fun i j => peso P i j * (ma_Q n u i j - ma_Q n v i j)) (B := W*(28*r*δ))
      (by positivity) (fun i j => by
        rw [abs_mul]; exact mul_le_mul (hw i j) (ma_difQ hr hu hv hd i j) (abs_nonneg _) hW) l.val
    exact (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))
  unfold ma_Teta
  rw [← Pi.sub_apply,← Matrix.mulVec_sub]
  calc _ ≤ ∑ j, |((1 + matH n fun i j => peso P i j / n)⁻¹) l j| * ((a + 84*W*r)*δ) := by
        unfold Matrix.mulVec dotProduct
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 j) (abs_nonneg _)
    _ ≤ c*((a + 84*W*r)*δ) := by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hX l) (by positivity)
    _ = _ := by ring

end
end ReinasMalla
