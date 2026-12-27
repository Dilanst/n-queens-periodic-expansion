import ReinasTercero.InversaRegularB
import ReinasTercero.PerfilRegularC
import ReinasTercero.PerfilRegularE

/-! # La inversa conserva los vectores regulares, parte C: el residuo. Demostrado.

(h R u)(ℓ) = ⟨Φ_ℓ, L V_n⟩ con V_n = h Σ_p u(p) Φ_p. V_n es una sucesión regular por `LeySumaLineas`. En las
oblicuas Φ_ℓ cambia de hoja con cada paso impar. Si Ψ_ℓ es la columna leída en la hoja de las etiquetas pares,
Φ_ℓ es Ψ_ℓ con ℓ par y σ Ψ_ℓ con ℓ impar, y σ conmuta con L. Por eso (h R u)(ℓ) = ⟨Ψ_ℓ, L V_n⟩, más
⟨Ψ_ℓ, L (σ V_n − V_n)⟩ en las etiquetas impares. Lo primero es regular con todo paso. Lo segundo es O(1/n²),
porque σ V_n − V_n es h por una suma alternada de un peso que se anula en las líneas extremas (diseño, 6.1,
puntos 3 y 4). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {P : Perfil} {S : ℕ} {F : Fam} {n : ℕ} {u : ∀ n, LinFis n → ℝ}

/-! ## 1. Las dos hojas -/

/-- La columna suavizada en el nodo de la etiqueta v, leída en la hoja de la etiqueta e. -/
def ir_Hoja (hp : Fisico P) (S : ℕ) (F : Fam) (e : ℤ) (n : ℕ) (v : ℤ) : Espacio :=
  co_Fi hp S (hojaL F e,(nodoL n (F,v)).2)

theorem ir_cambiaHoja (F : Fam) (v : ℤ) : cambia (hojaL F v) = hojaL F (v+1) := by
  cases F with
  | R => rfl
  | C => rfl
  | D =>
    simp only [hojaL]
    by_cases h : v % 2 = 0
    · rw [if_pos h,if_neg (by omega)]; rfl
    · rw [if_neg h,if_pos (by omega)]; rfl
  | A =>
    simp only [hojaL]
    by_cases h : (v+1) % 2 = 0
    · rw [if_pos h,if_neg (by omega)]; rfl
    · rw [if_neg h,if_pos (by omega)]; rfl

/-- σ lleva una hoja en la otra. -/
theorem ir_sigmaHoja (hp : Fisico P) (S : ℕ) (F : Fam) (e : ℤ) (n : ℕ) (v : ℤ) :
    sigma (ir_Hoja hp S F e n v) = ir_Hoja hp S F (e+1) n v := by
  unfold ir_Hoja co_Fi
  rw [sigmaPotencia,otraHoja,ir_cambiaHoja]

/-- La hoja sólo ve la paridad de su etiqueta. -/
theorem ir_mismaHoja (hp : Fisico P) {e e' : ℤ} (h : (2:ℤ) ∣ e+e') (v : ℤ) :
    ir_Hoja hp S F e n v = ir_Hoja hp S F e' n v := by
  unfold ir_Hoja; rw [hojaPar (F := F) (e := e') (v := e) fun _ => h]

/-- Lo que cambia la columna de una línea al pasarla a la otra hoja. -/
theorem ir_otra (hp : Fisico P) (v : ℤ) : sigma (co_Fi hp S (nodoL n (F,v))) - co_Fi hp S (nodoL n (F,v)) =
    ir_sig v • (ir_Hoja hp S F 1 n v - ir_Hoja hp S F 0 n v) := by
  change sigma (ir_Hoja hp S F v n v) - ir_Hoja hp S F v n v = _
  rw [ir_sigmaHoja]
  unfold ir_sig
  by_cases h : (2:ℤ) ∣ v
  · rw [if_pos h,one_smul,ir_mismaHoja hp (e := v+1) (e' := 1) (by omega),
      ir_mismaHoja hp (e := v) (e' := 0) (by omega)]
  · rw [if_neg h,ir_mismaHoja hp (e := v+1) (e' := 0) (by omega),
      ir_mismaHoja hp (e := v) (e' := 1) (by omega)]
    module

/-- Las columnas suavizadas se anulan en los dos extremos de las oblicuas, y crecen linealmente desde ellos. -/
theorem ir_extremos (hp : Fisico P) (hS : 1 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ F, Oblicua F → ∀ (e : ℤ) (n : ℕ), 0 < n →
    ∀ v ∈ lineasFis n F, ‖ir_Hoja hp S F e n v‖ ≤ C*((v - ir_bajo F n:ℤ):ℝ)/n ∧
      ‖ir_Hoja hp S F e n v‖ ≤ C*((ir_alto F n - v:ℤ):ℝ)/n := by
  obtain ⟨T,rfl⟩ : ∃ T, S = T+1 := ⟨S-1,by omega⟩
  obtain ⟨C,hC,_,lip,_⟩ := pr_columnas hp T
  refine ⟨C,hC,fun F hF e n hn v hv => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨d1,d2⟩ := pr_nodoDentro hn hv e
  obtain ⟨⟨a0,a1,a2,a3,a4,a5⟩,b0,b1,b2,b3,b4,b5⟩ := tablaHojas
  have cero : co_Fi hp (T+1) (hojaL F e,(iniZ (hojaL F e):ℝ)) = 0 ∧
      co_Fi hp (T+1) (hojaL F e,(finZ (hojaL F e):ℝ)) = 0 := by
    constructor <;> refine potenciaExtrema hp _ ?_ <;> rcases hF with rfl | rfl <;> simp only [hojaL] <;>
      split_ifs <;> simp [extrema,a2,a3,a4,a5,b2,b3,b4,b5]
  have hs : (nodoL n (F,v)).2 = pr_nodo F n v := rfl
  have k1 := lip (hojaL F e) (iniZ (hojaL F e)) ⟨le_rfl,d1.trans d2.le⟩ (pr_nodo F n v) ⟨d1,d2.le⟩
  have k2 := lip (hojaL F e) (finZ (hojaL F e)) ⟨d1.trans d2.le,le_rfl⟩ (pr_nodo F n v) ⟨d1,d2.le⟩
  change ‖co_Fi hp (T+1) _ - co_Fi hp (T+1) _‖ ≤ _ at k1 k2
  rw [cero.1,sub_zero,abs_of_nonneg (by linarith)] at k1
  rw [cero.2,sub_zero,abs_of_nonpos (by linarith)] at k2
  unfold ir_Hoja
  rw [hs]
  have e1 : pr_nodo F n v - (iniZ (hojaL F e):ℝ) = ((v - ir_bajo F n:ℤ):ℝ)/n := by
    rcases hF with rfl | rfl
    · have : iniZ (hojaL .D e) = -1 := by simp only [hojaL]; split_ifs <;> assumption
      rw [this]
      simp only [pr_nodo,ReinasMalla.paso,ir_bajo]; push_cast; field_simp
    · have : iniZ (hojaL .A e) = 0 := by simp only [hojaL]; split_ifs <;> assumption
      rw [this]
      simp only [pr_nodo,ReinasMalla.paso,ir_bajo]; push_cast; field_simp
  have e2 : -(pr_nodo F n v - (finZ (hojaL F e):ℝ)) = ((ir_alto F n - v:ℤ):ℝ)/n := by
    rcases hF with rfl | rfl
    · have : finZ (hojaL .D e) = 1 := by simp only [hojaL]; split_ifs <;> assumption
      rw [this]
      simp only [pr_nodo,ReinasMalla.paso,ir_alto]; push_cast; field_simp
    · have : finZ (hojaL .A e) = 2 := by simp only [hojaL]; split_ifs <;> assumption
      rw [this]
      simp only [pr_nodo,ReinasMalla.paso,ir_alto]; push_cast; field_simp; ring
  rw [e1] at k1
  rw [e2] at k2
  exact ⟨k1.trans (le_of_eq (mul_div_assoc _ _ _).symm),k2.trans (le_of_eq (mul_div_assoc _ _ _).symm)⟩

/-! ## 2. La suma en todas las líneas -/

/-- V_n = h Σ u(p) Φ_p. -/
def ir_V (hp : Fisico P) (S : ℕ) (u : ∀ n, LinFis n → ℝ) (n : ℕ) : Espacio :=
  (1/(n:ℝ)) • ∑ b : LinFis n, u n b • co_Fi hp S (nodoL n b.val)

theorem ir_VFamilias (hp : Fisico P) (S : ℕ) (u : ∀ n, LinFis n → ℝ) (n : ℕ) : ir_V hp S u n =
    ∑ F, (1/(n:ℝ)) • ∑ v ∈ lineasFis n F, (ma_Vec u F n fun _ => v) • co_Fi hp S (nodoL n (F,v)) := by
  have e : ∑ b : LinFis n, u n b • co_Fi hp S (nodoL n b.val) = ∑ b : LinFis n,
      (fun l : Fam × ℤ => (ma_Vec u l.1 n fun _ => l.2) • co_Fi hp S (nodoL n l)) b.val :=
    sum_congr rfl fun b _ => by dsimp only; rw [ir_vec u b]
  unfold ir_V
  rw [e,ir_sumaLineas fun l : Fam × ℤ => (ma_Vec u l.1 n fun _ => l.2) • co_Fi hp S (nodoL n l),smul_sum]

/-- V_n es una sucesión regular, familia a familia y paridad a paridad. -/
theorem ir_VRegular (hL : LeySumaLineas) (hPer : LeyPerfilRegular) (hp : Fisico P) (hS : 3 ≤ S)
    (hu : LineaRegular u) : Regular (⟨[],[],[],[]⟩ : Red Empty) fun n _ => ir_V hp S u n := by
  simp only [ir_VFamilias]
  refine co_regularSuma univ fun F _ => ir_sumaFamilia hL F
    (g := fun n x => ma_Vec u F n x • co_Fi hp S (nodoL n (F,x ()))) fun e => ?_
  obtain ⟨L₁,h₁,r₁⟩ := hu F
  obtain ⟨L₂,h₂,r₂⟩ := columnasNodo hPer hp hS F e
  refine ⟨L₁++L₂,co_noCero h₁ h₂,Regular.co_smul ?_ ?_⟩
  · exact r₁.co_sube (List.Subset.refl _) (by simp [redLinea]) (List.Subset.refl _)
      (List.subset_append_left _ _)
  · exact r₂.co_sube (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
      (List.subset_append_right _ _)

/-- La suma alternada de cada familia. -/
theorem ir_saltoFamilia (hPer : LeyPerfilRegular) (hp : Fisico P) (hS : 3 ≤ S) (hu : LineaRegular u) (F : Fam) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ‖∑ v ∈ lineasFis n F, ir_sig v • (ma_Vec u F n fun _ => v) •
      (ir_Hoja hp S F 1 n v - ir_Hoja hp S F 0 n v)‖ ≤ C/n := by
  by_cases o : Oblicua F
  · obtain ⟨B,N,hB,hb⟩ := ir_acotado hu
    obtain ⟨C,hC,hc⟩ := ir_extremos hp (S := S) (by omega)
    obtain ⟨L₀,_,r₀⟩ := (hPer hp).2 S hS F 0
    obtain ⟨L₁,_,r₁⟩ := (hPer hp).2 S hS F 1
    obtain ⟨L₂,_,r₂⟩ := hu F
    have r : Regular (redLinea F (L₂++(L₁++L₀))) fun n x =>
        ma_Vec u F n x • (ir_Hoja hp S F 1 n (x ()) - ir_Hoja hp S F 0 n (x ())) :=
      (co_redLinea (List.subset_append_left _ _) r₂).co_smul
        ((co_redLinea ((List.subset_append_left _ _).trans (List.subset_append_right _ _)) r₁).co_menos
          (co_redLinea ((List.subset_append_right _ _).trans (List.subset_append_right _ _)) r₀))
    refine ir_alternaLinea o r (C₀ := B*(2*C)) (N₀ := N) (by positivity) fun n hn hp' v hv => ?_
    have hx : (0:ℝ) < n := by exact_mod_cast hp'
    have b1 : |ma_Vec u F n fun _ => v| ≤ B := by
      rw [co_vecVale (x := fun _ => v) hv]; exact hb n hn hp' _
    obtain ⟨p1,p2⟩ := hc F o 1 n hp' v hv
    obtain ⟨q1,q2⟩ := hc F o 0 n hp' v hv
    have junta {t : ℝ} (h1 : ‖ir_Hoja hp S F 1 n v‖ ≤ C*t/n) (h0 : ‖ir_Hoja hp S F 0 n v‖ ≤ C*t/n) :
        ‖(ma_Vec u F n fun _ => v) • (ir_Hoja hp S F 1 n v - ir_Hoja hp S F 0 n v)‖ ≤ B*(2*C)*t/n := by
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_mul b1 ((norm_sub_le _ _).trans (add_le_add h1 h0)) (norm_nonneg _) hB).trans
        (le_of_eq (by ring))
    exact ⟨junta p1 q1,junta p2 q2⟩
  · refine ⟨0,0,le_rfl,fun n _ _ => ?_⟩
    have e (v : ℤ) : ir_Hoja hp S F 1 n v - ir_Hoja hp S F 0 n v = 0 := by
      unfold ir_Hoja; rw [hojaPar (F := F) (e := 0) (v := 1) fun a => absurd a o,sub_self]
    simp [e]

/-- V_n y su imagen por el intercambio de hojas están a distancia O(1/n²). -/
theorem ir_salto (hPer : LeyPerfilRegular) (hp : Fisico P) (hS : 3 ≤ S) (hu : LineaRegular u) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ‖sigma (ir_V hp S u n) - ir_V hp S u n‖ ≤ C/(n:ℝ)^2 := by
  choose C N hC h using fun F => ir_saltoFamilia hPer hp hS hu F
  refine ⟨∑ F, C F,∑ F, N F,sum_nonneg fun F _ => hC F,fun n hn hp' => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp'
  have e : sigma (ir_V hp S u n) - ir_V hp S u n = ∑ F, (1/(n:ℝ)) • ∑ v ∈ lineasFis n F,
      ir_sig v • (ma_Vec u F n fun _ => v) • (ir_Hoja hp S F 1 n v - ir_Hoja hp S F 0 n v) := by
    rw [ir_VFamilias]
    simp only [map_sum,map_smul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun F _ => ?_
    rw [← smul_sub,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [← smul_sub,ir_otra,smul_comm]
  rw [e,sum_div]
  refine norm_sum_le_of_le _ fun F _ => ?_
  have hN : N F ≤ ∑ F, N F := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
  refine (mul_le_mul_of_nonneg_left (h F n (hN.trans hn) hp') (by positivity)).trans (le_of_eq ?_)
  rw [div_mul_div_comm,one_mul,pow_two]

/-! ## 3. El residuo -/

/-- El producto escalar como forma bilineal continua. -/
def ir_escalar : Espacio →L[ℝ] Espacio →L[ℝ] ℝ :=
  (innerₗ Espacio).mkContinuous₂ 1 fun x y => by
    rw [innerₗ_apply,one_mul]; exact norm_inner_le_norm _ _

theorem ir_escalarVale (x y : Espacio) : ir_escalar x y = innerₗ Espacio x y := rfl

/-- σ es simétrica. -/
theorem ir_escalarSigma (x y : Espacio) : ir_escalar (sigma x) y = ir_escalar x (sigma y) := by
  rw [ir_escalarVale,ir_escalarVale,innerₗ_apply,innerₗ_apply,← sigma.inner_map_map (sigma x) y,sigmaDos]

/-- La inversa de I + K conmuta con el intercambio de hojas. -/
theorem ir_sigmaL {hp : Fisico P} {L : Espacio →L[ℝ] Espacio} (h1 : ∀ v, L v + operador hp (L v) = v)
    (h2 : ∀ v, L (v + operador hp v) = v) (v : Espacio) : L (sigma v) = sigma (L v) := by
  conv_lhs => rw [← h1 v,map_add,← sigmaConmuta]
  exact h2 _

theorem ir_accionR (hp : Fisico P) (L : Espacio →L[ℝ] Espacio) (S n : ℕ) (l : LinFis n) :
    (1/(n:ℝ)) * (co_R hp L S n).mulVec (u n) l =
      ir_escalar (co_Fi hp S (nodoL n l.val)) (L (ir_V hp S u n)) := by
  have e : ∑ b : LinFis n, co_R hp L S n l b * u n b =
      ir_escalar (co_Fi hp S (nodoL n l.val)) (L (∑ b : LinFis n, u n b • co_Fi hp S (nodoL n b.val))) := by
    rw [map_sum,map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,mul_comm]
    rfl
  unfold ir_V
  rw [map_smul,map_smul,smul_eq_mul,← e]
  rfl

/-- El residuo conserva los vectores de líneas regulares, con todo paso. -/
theorem ir_residuo (hL : LeySumaLineas) (hPer : LeyPerfilRegular) {hp : Fisico P} (hS : 3 ≤ S)
    {L : Espacio →L[ℝ] Espacio} (h1 : ∀ v, L v + operador hp (L v) = v) (h2 : ∀ v, L (v + operador hp v) = v) :
    ir_Conserva (co_R hp L S) := by
  intro u hu
  have hV := ir_VRegular hL hPer hp hS hu
  have hW : Regular (⟨[],[],[],[]⟩ : Red Empty) fun n _ => sigma (ir_V hp S u n) - ir_V hp S u n :=
    (hV.co_lineal sigma.toContinuousLinearMap).co_menos hV
  obtain ⟨C,N,hC,hc⟩ := ir_salto hPer hp hS hu
  obtain ⟨q,hq,hF⟩ := co_cotaFi hp S
  let χ (x : Unit → ℤ) : ℝ := if (2:ℤ) ∣ x () then 0 else 1
  have hχ (x : Unit → ℤ) : |χ x| ≤ 1 := by simp only [χ]; split_ifs <;> simp
  refine co_lineaDe (φ := fun G n x => ir_escalar (ir_Hoja hp S G 0 n (x ())) (L (ir_V hp S u n)) +
    χ x * ir_escalar (ir_Hoja hp S G 0 n (x ())) (L (sigma (ir_V hp S u n) - ir_V hp S u n))) (N := 0)
    (fun G => ?_) fun n _ hn l => ?_
  · obtain ⟨M,hM,r⟩ := (hPer hp).2 S hS G 0
    refine ⟨M,hM,(Regular.co_por ir_escalar r ((ir_constante hV _).co_lineal L)).co_mas
      (ir_quieto (Regular.co_por ir_escalar r ((ir_constante hW _).co_lineal L)) hχ (C₀ := q*(‖L‖*C)) (N₀ := N)
        (by positivity) fun n hn hp' x _ => ?_)⟩
    rw [ir_escalarVale,innerₗ_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ q*(‖L‖*(C/(n:ℝ)^2)) := mul_le_mul (hF _)
          ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc n hn hp') (norm_nonneg _))) (norm_nonneg _) hq
      _ = _ := by ring
  · obtain ⟨⟨G,v⟩,hl⟩ := l
    rw [ir_accionR]
    change ir_escalar (ir_Hoja hp S G v n v) _ = ir_escalar (ir_Hoja hp S G 0 n v) _ +
      (if (2:ℤ) ∣ v then (0:ℝ) else 1) * _
    by_cases h : (2:ℤ) ∣ v
    · rw [if_pos h,zero_mul,add_zero,ir_mismaHoja hp (e := v) (e' := 0) (by omega)]
    · rw [if_neg h,one_mul,ir_mismaHoja hp (e := v) (e' := 0+1) (by omega),← ir_sigmaHoja,ir_escalarSigma,
        ← ir_sigmaL h1 h2,map_sub,map_sub,add_sub_cancel]

end
end ReinasTercero
#print axioms ReinasTercero.ir_residuo
