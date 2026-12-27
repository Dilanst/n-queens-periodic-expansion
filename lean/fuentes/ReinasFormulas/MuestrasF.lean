import ReinasFormulas.MuestrasE

/-! # Muestras, parte F: el margen de una tabla muestreada

El margen de las muestras de p en el tablero n dista O(1/n) de la integral de p en la línea; con el lema central
y `mu_gana`, el de una tabla muestreada dista O(1/n²). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical

variable {n : ℕ}

/-- Aritmética entera después de reducir. -/
local macro "mu_om" : tactic => `(tactic| ((try beta_reduce at *); omega))

/-- El margen de unas muestras dista O(1/n) de la integral en la línea. -/
theorem mu_margenIntegral {q : ℝ → ℝ → ℝ} {L B : ℝ} (hq : mu_Plana L B q) (hn : 0 < n) (l : LinFis n) :
    |ma_Mar n (fun i j => q ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)) l.val -
      mu_psi q l.val.1 (centroL l.val/n)| ≤ 2*L/n := by
  obtain ⟨⟨F,v⟩,h⟩ := l
  have h : v ∈ lineasFis n F := enTodas.mp h
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hnz : (n:ℝ) ≠ 0 := hx.ne'
  have hr := mu_eReal F
  unfold mu_psi
  cases F
  · simp only [lineasFis,mem_Ico] at h
    obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    refine mu_lineaIntegral hq hn (N := n) (fun _ => w) (fun k => k) (fun k hk => ⟨by mu_om,hk,rfl⟩)
      (fun k _ k' _ _ a => a) (fun i hi j hj a => ⟨j,hj,?_,rfl⟩) le_rfl (hr false) (hr true) ?_ (fun k _ => ?_)
      fun k _ => ?_
    · simp only [idx] at a; mu_om
    · simp only [mu_lar]; exact div_self hnz
    · simp [mu_al,mu_e,centroL]
    · simp [mu_be,mu_e]
  · simp only [lineasFis,mem_Ico] at h
    obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    refine mu_lineaIntegral hq hn (N := n) (fun k => k) (fun _ => w) (fun k hk => ⟨hk,by mu_om,rfl⟩)
      (fun k _ k' _ a _ => a) (fun i hi j hj a => ⟨i,hi,rfl,?_⟩) le_rfl (hr false) (hr true) ?_ (fun k _ => ?_)
      fun k _ => ?_
    · simp only [idx] at a; mu_om
    · simp only [mu_lar]; exact div_self hnz
    · simp [mu_al,mu_e]
    · simp [mu_be,mu_e,centroL]
  · simp only [lineasFis,mem_Ioo] at h
    rcases le_total 0 v with h0 | h0
    · obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hw : w < n := by mu_om
      have ht : (0:ℝ) ≤ (w:ℝ)/n := by positivity
      refine mu_lineaIntegral hq hn (N := n-w) (fun k => k+w) (fun k => k)
        (fun k hk => ⟨by mu_om,by mu_om,by simp only [idx]; push_cast; ring⟩)
        (fun k _ k' _ _ a => a) (fun i hi j hj a => ?_) (Nat.sub_le _ _) (hr false) (hr true) ?_ (fun k _ => ?_)
        fun k _ => ?_
      · simp only [idx] at a; exact ⟨j,by mu_om,by mu_om,rfl⟩
      · simp only [mu_lar,centroL,Int.cast_natCast]
        rw [abs_of_nonneg ht,Nat.cast_sub hw.le,sub_div,div_self hnz]
      · simp only [mu_al,mu_e,centroL,Int.cast_natCast,max_eq_left ht]; push_cast; ring
      · simp only [mu_be,mu_e,centroL,Int.cast_natCast]
        rw [max_eq_right (by linarith)]; push_cast; ring
    · obtain ⟨w,hw⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg_of_nonpos h0)
      obtain rfl : v = -(w:ℤ) := by mu_om
      have hw : w < n := by mu_om
      have ht : (0:ℝ) ≤ (w:ℝ)/n := by positivity
      have e : ((-(w:ℤ):ℤ):ℝ)/n = -((w:ℝ)/n) := by push_cast; ring
      refine mu_lineaIntegral hq hn (N := n-w) (fun k => k) (fun k => k+w)
        (fun k hk => ⟨by mu_om,by mu_om,by simp only [idx]; push_cast; ring⟩)
        (fun k _ k' _ a _ => a) (fun i hi j hj a => ?_) (Nat.sub_le _ _) (hr false) (hr true) ?_ (fun k _ => ?_)
        fun k _ => ?_
      · simp only [idx] at a; exact ⟨i,by mu_om,rfl,by mu_om⟩
      · simp only [mu_lar,centroL,e]
        rw [abs_neg,abs_of_nonneg ht,Nat.cast_sub hw.le,sub_div,div_self hnz]
      · simp only [mu_al,mu_e,centroL,e]
        rw [max_eq_right (by linarith)]; push_cast; ring
      · simp only [mu_be,mu_e,centroL,e,neg_neg,max_eq_left ht]; push_cast; ring
  · simp only [lineasFis,mem_Ico] at h
    rcases le_or_lt (v+1) n with h0 | h0
    · obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
      have hw : w+1 ≤ n := by mu_om
      have ht : ((w:ℝ)+1)/n ≤ 1 := by rw [div_le_one hx]; exact_mod_cast hw
      refine mu_lineaIntegral hq hn (N := w+1) (fun k => w-k) (fun k => k)
        (fun k hk => ⟨by mu_om,by mu_om,by simp only [idx]; mu_om⟩)
        (fun k _ k' _ _ a => a) (fun i hi j hj a => ?_) hw (hr false) (hr true) ?_ (fun k hk => ?_)
        fun k _ => ?_
      · simp only [idx] at a; exact ⟨j,by mu_om,by mu_om,rfl⟩
      · simp only [mu_lar,centroL,Int.cast_natCast]
        rw [abs_of_nonpos (by linarith)]; push_cast; ring
      · simp only [mu_al,mu_e,centroL,Int.cast_natCast,min_eq_left ht]
        rw [Nat.cast_sub (by mu_om)]; push_cast; ring
      · simp only [mu_be,mu_e,centroL,Int.cast_natCast]
        rw [max_eq_right (by linarith)]; push_cast; ring
    · obtain ⟨w,hw⟩ := Int.eq_ofNat_of_zero_le (by mu_om : 0 ≤ v+1-n)
      obtain rfl : v = n-1+(w:ℤ) := by mu_om
      have hw : w < n := by mu_om
      have ht : (0:ℝ) ≤ (w:ℝ)/n := by positivity
      have e : (((n:ℤ)-1+(w:ℤ):ℤ):ℝ)+1 = n+w := by push_cast; ring
      have e' : ((n:ℝ)+w)/n = 1+(w:ℝ)/n := by rw [add_div,div_self hnz]
      refine mu_lineaIntegral hq hn (N := n-w) (fun k => n-1-k) (fun k => k+w)
        (fun k hk => ⟨by mu_om,by mu_om,by simp only [idx]; mu_om⟩)
        (fun k _ k' _ _ a => by mu_om) (fun i hi j hj a => ?_) (Nat.sub_le _ _) (hr false) (hr true) ?_
        (fun k hk => ?_) fun k _ => ?_
      · simp only [idx] at a; exact ⟨n-1-i,by mu_om,by mu_om,by mu_om⟩
      · simp only [mu_lar,centroL,e,e']
        rw [add_sub_cancel_left,abs_of_nonneg ht,Nat.cast_sub hw.le,sub_div,div_self hnz]
      · simp only [mu_al,mu_e,centroL,e,e']
        have k1 : ((n-1-k:ℕ):ℝ) = n-1-k := by
          rw [Nat.cast_sub (by mu_om),Nat.cast_sub (by mu_om)]; norm_num
        rw [min_eq_right (by linarith),k1]
        push_cast; field_simp; ring
      · simp only [mu_be,mu_e,centroL,e,e',add_sub_cancel_left,max_eq_left ht]; push_cast; ring

/-- La integral en las líneas de una función lipschitziana en el cuadrado, con sus dos constantes. -/
theorem mu_integral {p : ℝ → ℝ → ℝ} {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (h : cm_Lip2 p L)
    (b : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |p x y| ≤ B) : ∃ ψ : Fam → ℝ → ℝ,
      (∀ F, cm_Lip1 (tramoL F) (ψ F) (2*L+B)) ∧ ∀ n, 0 < n → ∀ l : LinFis n,
        |ma_Mar n (fun i j => p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)) l.val -
          ψ l.val.1 (centroL l.val/n)| ≤ 2*L/n := by
  have hq := mu_prolonga hL hB h b
  refine ⟨mu_psi _,mu_psiLip hq,fun n hn l => ?_⟩
  have k := mu_margenIntegral hq hn l
  have e (i : Fin n) := mu_recFijo (cm_casillaEn hn i)
  simp only [e] at k
  exact k

/-! ## La ley -/

/-- Una tabla muestreada casi no cambia de una casilla a su hija. -/
theorem mu_tablaTriple {T : ∀ n, Fin n → Fin n → ℝ} {p : ℝ → ℝ → ℝ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n ≥ N, 0 < n → ∀ i j : Fin n, |T n i j - p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)| ≤ C/(n:ℝ)^2)
    (hn : n ≥ N) (hp : 0 < n) (i j : Fin n) : |T (3*n) (mu_hijo i) (mu_hijo j) - T n i j| ≤ 2*C/(n:ℝ)^2 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have a := h (3*n) (by omega) (by omega) (mu_hijo i) (mu_hijo j)
  have b := h n hn hp i j
  rw [mu_hijoCentro,mu_hijoCentro] at a
  have c : C/((3*n:ℕ):ℝ)^2 ≤ C/(n:ℝ)^2 :=
    div_le_div_of_nonneg_left hC (by positivity) (by gcongr; exact_mod_cast (by omega : n ≤ 3*n))
  rw [abs_sub_comm] at b
  refine (abs_sub_le _ _ _).trans ((add_le_add (a.trans c) b).trans (le_of_eq ?_))
  ring

/-- Dos tablas a distancia ε tienen márgenes a distancia 3 ε. -/
theorem mu_margenCerca (hn : 0 < n) {c d : Fin n → Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, |c i j - d i j| ≤ ε) (l : Fam × ℤ) : |ma_Mar n c l - ma_Mar n d l| ≤ 3*ε := by
  rw [← ma_menos]; exact ma_cotaMargen hn hε h l

/-- El margen de una tabla muestreada cambia O(1/n²) de una línea a su hija. -/
theorem mu_margenTriple {T : ∀ n, Fin n → Fin n → ℝ} (hT : MuestraTabla T) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n ≥ N, 0 < n → ∀ l : LinFis n,
      |ma_Mar (3*n) (T (3*n)) (mu_linea l).val - ma_Mar n (T n) l.val| ≤ C/(n:ℝ)^2 := by
  obtain ⟨r,p,_,C,N,hC,h⟩ := hT
  obtain ⟨D,M,hD,ht⟩ := mu_triple r
  refine ⟨D+6*C,max M N,by positivity,fun n hn hp l => ?_⟩
  have a := ht n (le_of_max_le_left hn) hp l
  have b := mu_margenCerca hp (by positivity) (mu_tablaTriple hC h (le_of_max_le_right hn) hp) l.val
  refine (abs_sub_le _ _ _).trans ((add_le_add a b).trans (le_of_eq ?_))
  ring

/-- El margen normalizado de una tabla muestreada es un vector muestreado. -/
theorem leyMargenMuestra : LeyMargenMuestra := by
  intro T hT
  have h3 := mu_margenTriple hT
  obtain ⟨r,p,⟨L₀,hL₀⟩,C,N,hC,h⟩ := hT
  have hL : 0 ≤ max L₀ 0 := le_max_right _ _
  have lip : cm_Lip2 p (max L₀ 0) := cm_Lip2.sube (p := p) hL₀ (le_max_left _ _)
  generalize max L₀ 0 = L at hL lip
  obtain ⟨ψ,i1,i2⟩ := mu_integral hL (by positivity : 0 ≤ |p 0 0| + 2*L) lip
    fun x hx y hy => lip.cota hL x y hx hy
  refine ⟨leyMargen T r,ψ,fun F => ⟨_,i1 F⟩,mu_gana (u := fun n l => ma_Mar n (T n) l.val) h3
    ⟨3*C+2*L,N,by positivity,fun n hn hp l => ?_⟩⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have a := mu_margenCerca hp (by positivity) (h n hn hp) l.val
  have c : C/(n:ℝ)^2 ≤ C/n := div_le_div_of_nonneg_left hC hx (le_self_pow₀ h1 two_ne_zero)
  refine (abs_sub_le _ _ _).trans ((add_le_add a (i2 n hp l)).trans ?_)
  calc _ ≤ 3*(C/n) + 2*L/n := by linarith
    _ = _ := by ring

end
end ReinasTercero
#print axioms ReinasTercero.leyMargenMuestra
