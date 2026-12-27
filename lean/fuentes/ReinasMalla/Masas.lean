import ReinasMalla.MasasC
import ReinasPuente.TablasX

/-! # La tabla de Poisson de la raíz es mansa: `ReduccionMasas`. Demostrada.

La corrección ρ de la raíz respecto del perfil es punto fijo de Θ. Los iterados desde cero cumplen
|ρ − ϑ_s| ≤ (κ h²)^s C h², sin pedir que Θ conserve ninguna bola, y cada uno es manso de todo nivel. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasConjunto ReinasTaylor ReinasGanancia ReinasEnergia ReinasEquilibrio
noncomputable section
open scoped Classical

/-- Cada iterado es manso de todo nivel. -/
theorem ma_iterManso (hS : LeySuma) {P : Perfil} (hf : ∀ F, MansaN (factorZ P F))
    (hR : ∀ F F', MansaN (nucleoZ (restoFis fun _ => peso P) F F')) (S s : ℕ) : ma_NV S (ma_Iter P s) := by
  have hw := ma_pesoManso hf S
  have hψ : ma_NV S fun n l => ma_Psi P n l := by
    have h1 : ma_NV S fun n (l : LinFis n) => ma_Vac l.val.1 :=
      ma_NV.de (g := fun F _ _ => ma_Vac F) (fun F => mansaCte _) fun _ _ _ => rfl
    have := ((ma_margenManso hS hw).mas (h1.por (ma_factorManso hf S))).mas (ma_NV.cte (-1))
    exact fun F => (this F).igual fun n _ x => by
      unfold ma_Vec ma_Psi; split_ifs <;> simp [sub_eq_add_neg]
  induction s with
  | zero => exact ma_NV.cte 0
  | succ s ih =>
    have h1 : ma_NV S fun n l => -(ma_Psi P n l * (1 + ma_Iter P s n l) +
        ma_Mar n (fun i j => peso P i j * ma_Q n (ma_Iter P s n) i j) l.val) := by
      have := ((hψ.por ((ma_NV.cte 1).mas ih)).mas (ma_margenManso hS (ma_cuadratico hw ih))).escala (-1)
      exact fun F => (this F).igual fun n _ x => by unfold ma_Vec; split_ifs <;> simp
    have h2 := h1.mas (ma_nucleoVector hS (fun F F' => hR F F' S) h1)
    refine fun F => (h2 F).igual fun n hn x => ?_
    have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold ma_Vec
    split_ifs with h
    · change ma_Teta P n (ma_Iter P s n) _ = _
      unfold ma_Teta
      dsimp only
      rw [Matrix.smul_mulVec_assoc,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
        ← mul_assoc,one_div,inv_mul_cancel₀ hx,one_mul]
      ring
    · rfl

/-- Desde una corrección pequeña que es punto fijo, los iterados se acercan con cualquier orden. -/
theorem ma_acerca {n : ℕ} (hn : 0 < n) {P : Perfil} {c A W C h : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hX : ∀ i, ∑ j, |((1 + matH n fun i j => peso P i j / n)⁻¹) i j| ≤ c) (hψ : ∀ l, |ma_Psi P n l| ≤ A*h)
    (hw : ∀ i j : Fin n, |peso P i j| ≤ W) {ρ : LinFis n → ℝ} (hρ : ∀ l, |ρ l| ≤ C*h) (hf : ρ = ma_Teta P n ρ)
    (h1 : c*(A + 84*W*(2*C))*h ≤ 1) (h2 : 2*C*h ≤ 1) (s : ℕ) :
    ∀ l, |ρ l - ma_Iter P s n l| ≤ (c*(A + 84*W*(2*C))*h)^s * (C*h) ∧ |ma_Iter P s n l| ≤ 2*C*h := by
  have hκ : 0 ≤ c*(A + 84*W*(2*C))*h := by positivity
  have hCh : 0 ≤ C*h := mul_nonneg hC hh
  have baja (s : ℕ) (H : ∀ l, |ρ l - ma_Iter P s n l| ≤ (c*(A + 84*W*(2*C))*h)^s * (C*h)) (l) :
      |ma_Iter P s n l| ≤ 2*C*h := by
    have h3 := (H l).trans (mul_le_of_le_one_left hCh (pow_le_one₀ hκ h1))
    have h4 := hρ l
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1,h3.2,h4.1,h4.2]
  suffices H : ∀ s l, |ρ l - ma_Iter P s n l| ≤ (c*(A + 84*W*(2*C))*h)^s * (C*h) from
    fun l => ⟨H s l,baja s (H s) l⟩
  intro s
  induction s with
  | zero => intro l; simpa [ma_Iter] using hρ l
  | succ s ih =>
    intro l
    have k := ma_contrae hn hW (by positivity : 0 ≤ 2*C*h) (by positivity) hX hψ hw h2
      (fun l => (hρ l).trans (by linarith)) (baja s ih) ih l
    rw [← hf] at k
    refine k.trans (le_of_eq ?_)
    rw [pow_succ]; ring

theorem reduccionMasas : ReduccionMasas := by
  intro hS hPer hInv
  obtain ⟨P,X,C₀,hP,hNor,hC₀,hX⟩ := ReinasEstabilidad.casoFisico
  have hf := fun F => hPer hP F
  have hw := ma_pesoManso hf
  have hR := hInv hP (fun _ => peso P) hw ⟨0,0,le_rfl,fun n _ _ i j => by simp⟩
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
  intro S
  refine (ma_producto (hw S) (ma_iterManso hS hf hR S S)).aprox fun K =>
    ⟨W*(32*(κ^S*C)),max (max 128 n₀) (max ⌈κ⌉₊ ⌈2*C⌉₊),by positivity,fun n hn hp x _ => ?_⟩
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
    simp only [h]; ring)) (ma_cotaPeso fun l => (hban n hp l).2) hρ fijo (chico g3) (chico g4) S
  have hCh : 0 ≤ C*h := mul_nonneg hC hh
  have hδ : 0 ≤ (κ*h)^S*(C*h) := by positivity
  have casi : (κ*h)^S*(C*h) ≤ κ^S*C/(n:ℝ)^S := by
    have e1 : h ≤ 1 := by simpa using chico h1n
    have e2 : h ≤ 1/(n:ℝ) := one_div_le_one_div_of_le hx (le_self_pow₀ h1n two_ne_zero)
    calc (κ*h)^S*(C*h) = κ^S*C*(h^S*h) := by rw [mul_pow]; ring
      _ ≤ κ^S*C*((1/(n:ℝ))^S*1) := mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hh e2 S) e1 hh (by positivity)) (by positivity)
      _ = _ := by rw [mul_one,one_div,inv_pow]; rfl
  have base : 0 ≤ W*(32*(κ^S*C))/(n:ℝ)^S := by positivity
  unfold tablaZ
  split_ifs with hcaja
  · generalize (⟨(x false).toNat,_⟩ : Fin n) = i
    generalize (⟨(x true).toNat,_⟩ : Fin n) = j
    have e : tablaRaiz n i j = peso V i j := by
      rw [ReinasPuente.tablaDeExacta hp (X n) hex i j,pasoPeso hp]
    rw [e,pesoV,← mul_sub,abs_mul]
    have d := ma_difProd (chico g4) (fun l => (hρ l).trans (by linarith)) (fun l => (k l).2)
      (fun l => (k l).1) hδ i j
    calc _ ≤ W*(32*((κ*h)^S*(C*h))) :=
          mul_le_mul (ma_cotaPeso (fun l => (hban n hp l).2) i j) d (abs_nonneg _) hW
      _ ≤ W*(32*(κ^S*C/(n:ℝ)^S)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left casi (by norm_num)) hW
      _ = _ := by ring
  · simpa using base

end
end ReinasMalla
#print axioms ReinasMalla.reduccionMasas
