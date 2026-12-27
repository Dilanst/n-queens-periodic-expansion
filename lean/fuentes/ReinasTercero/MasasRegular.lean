import ReinasTercero.Comun3
import ReinasMalla.Masas

/-! # La tabla de Poisson de la raíz es regular: `ReduccionMasasRegular`. Demostrada.

La tabla de la raíz es w ∏ (1 + ρ), con w la del perfil y ρ la corrección de cada línea, que es punto fijo de
Θ y O(1/n²) (`Masas`, en la malla). El primer iterado desde cero es ϑ = −X_w ψ, con ψ el defecto de los
márgenes, y |ρ − ϑ| = O(1/n⁴). La tabla w es regular porque es el producto de los cuatro factores del perfil
leídos en las líneas de la casilla; ψ lo es por `LeyMargen`, y ϑ por `LeyInversaRegular` aplicada a la tabla w,
que está a distancia cero del perfil. La vacante sólo entra en las oblicuas: en filas y columnas `ma_Vac` es
cero (diseño, 6.2). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasConjunto ReinasMalla ReinasTaylor ReinasGanancia ReinasEnergia ReinasEquilibrio
noncomputable section
open scoped Classical

variable {P : Perfil}

/-! ## 1. El perfil y el defecto de sus márgenes -/

/-- Los factores del perfil, leídos en las líneas. -/
theorem mr_factor (hPer : LeyPerfilRegular) (hP : Fisico P) : LineaRegular fun n l => ma_Fac P n l.val :=
  co_lineaDe (φ := fun F n x => ma_Fac P n (F,x ())) (N := 0) (hPer hP).1 fun _ _ _ _ => rfl

/-- La tabla del perfil. -/
theorem mr_peso (hPer : LeyPerfilRegular) (hP : Fisico P) : TablaRegular fun _ => peso P := by
  have h := co_tablaProd univ fun F _ => (mr_factor hPer hP).co_lectura F
  have e (n : ℕ) (i j : Fin n) : ∏ F, ma_Fac P n (ma_Lin n F (i,j)).val = peso P i j := (ma_peso P i j).symm
  simpa only [e] using h

/-- El defecto de los márgenes, con la vacante sólo en las oblicuas. -/
theorem mr_psi (hM : LeyMargen) (hPer : LeyPerfilRegular) (hP : Fisico P) : LineaRegular (ma_Psi P) :=
  ((hM _ (mr_peso hPer hP)).co_mas ((co_lineaCte ma_Vac).co_mul (mr_factor hPer hP))).co_menos
    (co_lineaCte fun _ => 1)

/-! ## 2. El primer iterado -/

theorem mr_iterVale (P : Perfil) (n : ℕ) : ma_Iter P 1 n =
    (inversaT (fun _ => peso P) n).mulVec fun l => -1 * ma_Psi P n l := by
  have q (i j : Fin n) : ma_Q n (fun _ => (0:ℝ)) i j = 0 := by simp [ma_Q]
  have m (l : LinFis n) : ma_Mar n (fun i j => peso P i j * ma_Q n (fun _ => (0:ℝ)) i j) l.val = 0 := by
    simp only [q,mul_zero]; simp [ma_Mar]
  have e : (fun l => -(ma_Psi P n l * (1 + (0:ℝ)) + ma_Mar n (fun i j => peso P i j * ma_Q n (fun _ => 0) i j)
      l.val)) = fun l => -1 * ma_Psi P n l := funext fun l => by rw [m]; ring
  change ((1 + matH n fun i j => peso P i j / n)⁻¹).mulVec (fun l => -(ma_Psi P n l * (1 + (0:ℝ)) +
    ma_Mar n (fun i j => peso P i j * ma_Q n (fun _ => 0) i j) l.val)) = _
  rw [e]; rfl

/-- ϑ = −X_w ψ es un vector regular. -/
theorem mr_iter (hM : LeyMargen) (hPer : LeyPerfilRegular) (hI : LeyInversaRegular) (hP : Fisico P) :
    LineaRegular (ma_Iter P 1) := by
  have h := hI hP (fun _ => peso P) (mr_peso hPer hP) ⟨0,0,le_rfl,fun n _ _ i j => by simp⟩ _
    ((mr_psi hM hPer hP).co_escala (-1))
  have e : ma_Iter P 1 = fun n => (inversaT (fun _ => peso P) n).mulVec fun l => -1 * ma_Psi P n l :=
    funext fun n => mr_iterVale P n
  rw [e]; exact h

/-! ## 3. La raíz -/

/-- La tabla de la raíz dista O(1/n³) de w ∏ (1 + ϑ). Como en `reduccionMasas`, con un solo paso. -/
theorem mr_raizCerca : ∃ P : Perfil, Fisico P ∧ ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ n ≥ N, 0 < n → ∀ i j,
    |tablaRaiz n i j - peso P i j * ∏ F, (1 + ma_Iter P 1 n (ma_Lin n F (i,j)))| ≤ D/(n:ℝ)^3 := by
  obtain ⟨P,X,C₀,hP,hNor,hC₀,hX⟩ := ReinasEstabilidad.casoFisico
  obtain ⟨_,c,_,_,_,hc,_,_,hdat⟩ := datosL hP
  obtain ⟨n₀,_,_,hdat⟩ := hdat 0 le_rfl
  obtain ⟨A,hA,hmar⟩ := margenesSegundo hP
  obtain ⟨α,U,hα,hU,hban⟩ := ma_bandas hP
  let C := C₀/α
  have hC : 0 ≤ C := div_nonneg hC₀ hα.le
  let W := U^4
  have hW : 0 ≤ W := by positivity
  let κ := c*(A + 84*W*(2*C))
  have hκ : 0 ≤ κ := by positivity
  refine ⟨P,hP,W*(32*(κ*C)),max (max 128 n₀) (max ⌈κ⌉₊ ⌈2*C⌉₊),by positivity,fun n hn hp i j => ?_⟩
  have g1 : 128 ≤ n := (le_max_left _ _).trans (le_of_max_le_left hn)
  have g2 : n₀ ≤ n := (le_max_right _ _).trans (le_of_max_le_left hn)
  have g3 : κ ≤ n := (Nat.le_ceil κ).trans (by exact_mod_cast (le_max_left _ _).trans (le_of_max_le_right hn))
  have g4 : 2*C ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans (le_of_max_le_right hn))
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have h1n : (1:ℝ) ≤ n := by exact_mod_cast hp
  let h := 1/(n:ℝ)^2
  have hh : 0 ≤ h := by positivity
  have chico {t : ℝ} (ht : t ≤ n) : t*h ≤ 1 := by
    simp only [h]
    rw [mul_one_div,div_le_one (by positivity)]
    exact ht.trans (le_self_pow₀ h1n two_ne_zero)
  obtain ⟨hex,hrc,haj,_⟩ := hX n g1
  -- la inversa con las masas del perfil
  obtain ⟨Y,y1,_,y3,_⟩ := hdat n g2 hp (peso P) fun i j => by simp
  have inv : (1 + matH n fun i j => peso P i j / n)⁻¹ = Y := Matrix.inv_eq_left_inv y1
  have hY : ∀ i, ∑ j, |((1 + matH n fun i j => peso P i j / n)⁻¹) i j| ≤ c := by rw [inv]; exact y3
  -- la corrección de la raíz
  let V := tablaPerfil (X n)
  let ρ : LinFis n → ℝ := fun l => ma_Fac V n l.val / ma_Fac P n l.val - 1
  have pos (l : LinFis n) : 0 < ma_Fac P n l.val := hα.trans_le (hban n hp l).1
  have fac (l : LinFis n) : ma_Fac P n l.val * (1 + ρ l) = ma_Fac V n l.val := by
    simp only [ρ]; rw [add_sub_cancel,mul_div_cancel₀ _ (pos l).ne']
  have hρ (l : LinFis n) : |ρ l| ≤ C*h := by
    have e : ρ l = (ma_Fac V n l.val - ma_Fac P n l.val)/ma_Fac P n l.val := by
      simp only [ρ]; rw [sub_div,div_self (pos l).ne']
    rw [e,abs_div,abs_of_pos (pos l)]
    calc _ ≤ (C₀/(n:ℝ)^2)/α := div_le_div₀ (by positivity) (ma_ajuste hp haj l) hα (hban n hp l).1
      _ = _ := by simp only [C,h]; ring
  have pesoV (i j : Fin n) : peso V i j = peso P i j * ∏ F, (1 + ρ (ma_Lin n F (i,j))) := by
    rw [ma_peso,ma_peso,← prod_mul_distrib]
    exact prod_congr rfl fun F _ => (fac (ma_Lin n F (i,j))).symm
  have simet (v : ℤ) (hv : v ∈ lineasFis n .R) :
      ρ ⟨(.R,v),enTodas.mpr hv⟩ = ρ ⟨(.C,v),enTodas.mpr hv⟩ := by
    have h1 : ma_Fac P n (.R,v) = ma_Fac P n (.C,v) := hNor _ (ma_nodo hp ⟨(.R,v),enTodas.mpr hv⟩)
    have h2 : ma_Fac V n (.R,v) = ma_Fac V n (.C,v) := by
      change Function.extend (@medio n) (fun i => Real.exp ((X n).r i)) (fun _ => 0) _ =
        Function.extend (@medio n) (fun i => Real.exp ((X n).c i)) (fun _ => 0) _
      rw [hrc]
    simp only [ρ,h1,h2]
  have fijo : ρ = ma_Teta P n ρ := by
    have m1 (l : LinFis n) : ma_Mar n (fun i j => peso P i j * ∏ F, (1 + ρ (ma_Lin n F (i,j)))) l.val +
        ma_Vac l.val.1 * ma_Fac P n l.val * (1 + ρ l) = 1 := by
      have := abs_nonpos_iff.mp (ma_margenes hp (pasoMargenes hp hex) l)
      unfold ma_Psi at this
      rw [mul_assoc,fac l]
      have e : (fun i j => peso P i j * ∏ F, (1 + ρ (ma_Lin n F (i,j)))) = peso (n:=n) V := by
        funext i j; exact (pesoV i j).symm
      rw [e]; linarith
    have := ma_identidad (peso P) (fun l => ma_Vac l.val.1 * ma_Fac P n l.val) simet m1
    unfold ma_Teta ma_Psi
    rw [← this,Matrix.mulVec_mulVec,inv,y1,Matrix.one_mulVec]
  -- la aproximación
  have k := ma_acerca hp hA hW hC hh hc hY (fun l => (ma_margenes hp (hmar n hp) l).trans_eq (by
    simp only [h]; ring)) (ma_cotaPeso fun l => (hban n hp l).2) hρ fijo (chico g3) (chico g4) 1
  have hCh : 0 ≤ C*h := mul_nonneg hC hh
  have hδ : 0 ≤ (κ*h)^1*(C*h) := by positivity
  have casi : (κ*h)^1*(C*h) ≤ κ*C/(n:ℝ)^3 := by
    have e1 : h*h = 1/(n:ℝ)^4 := by simp only [h]; rw [div_mul_div_comm,one_mul,← pow_add]
    have e2 : 1/(n:ℝ)^4 ≤ 1/(n:ℝ)^3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1n (by norm_num))
    calc (κ*h)^1*(C*h) = κ*C*(1/(n:ℝ)^4) := by rw [← e1]; ring
      _ ≤ κ*C*(1/(n:ℝ)^3) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  have e : tablaRaiz n i j = peso V i j := by
    rw [ReinasPuente.tablaDeExacta hp (X n) hex i j,pasoPeso hp]
  rw [e,pesoV,← mul_sub,abs_mul]
  have d := ma_difProd (chico g4) (fun l => (hρ l).trans (by linarith)) (fun l => (k l).2)
    (fun l => (k l).1) hδ i j
  calc _ ≤ W*(32*((κ*h)^1*(C*h))) :=
        mul_le_mul (ma_cotaPeso (fun l => (hban n hp l).2) i j) d (abs_nonneg _) hW
    _ ≤ W*(32*(κ*C/(n:ℝ)^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left casi (by norm_num)) hW
    _ = _ := by ring

theorem reduccionMasasRegular : ReduccionMasasRegular := by
  intro hM hPer hI
  obtain ⟨P,hP,D,N,hD,h⟩ := mr_raizCerca
  have hθ := mr_iter hM hPer hI hP
  have hu : LineaRegular fun n l => 1 + ma_Iter P 1 n l := (co_lineaCte fun _ => 1).co_mas hθ
  exact ((mr_peso hPer hP).co_mul (co_tablaProd univ fun F _ => hu.co_lectura F)).co_error hD (N := N) h

end
end ReinasTercero
#print axioms ReinasTercero.reduccionMasasRegular
