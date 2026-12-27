import ReinasPuente.Coste
import ReinasContinuacion.FisicoB3

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {n t : ℕ}

/-- El producto de las entradas pequeñas por el máximo número de líneas.
Se fija antes de elegir el radio, la partición y el tamaño. -/
def costeInversaLocal (κ H : ℝ) :=
  2 + 4*(6*H) + 4*(6*H)*(6*H)/κ

/-- La inversa local de B3 se usa como norma de filas, y únicamente
sobre W − I. De esta manera se conserva el factor 1/n también en la diagonal. -/
theorem entradasInversaLocal {r : ℕ} {W : Matrix (Fin r) (Fin r) ℝ} {κ H : ℝ}
    (hn : 0 < n) (hr : r ≤ 6*n) (hκ : 0 < κ) (hH : 0 ≤ H)
    (hs : ∀ i j, W i j = W j i)
    (hc : ∀ v : Fin r → ℝ, κ * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * W i j * v j)
    (hd : ∀ i, 1/2 ≤ W i i ∧ W i i ≤ 2)
    (hw : ∀ i j, |(W - 1) i j| ≤ H / n) :
    ∀ i j, |(1 - W⁻¹) i j| ≤ costeInversaLocal κ H * (H / n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 ≤ H / (n:ℝ) := by positivity
  have hβ : 0 ≤ 6*H := by positivity
  have hrτ : (r:ℝ) * (H / n) ≤ 6 * H := by
    calc
      _ ≤ (6*(n:ℝ)) * (H/n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hτ
      _ = _ := by field_simp; ring
  have hoff (i j) (h : i ≠ j) : |W i j| ≤ H/n := by
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero] using hw i j
  have hsum (i) : ∑ j ∈ univ.erase i, |W i j| ≤ 6*H := by
    calc
      _ ≤ ∑ _j ∈ (univ : Finset (Fin r)).erase i, H/n :=
        sum_le_sum fun j hj => hoff i j (mem_erase.mp hj).1.symm
      _ ≤ ∑ _j : Fin r, H/n := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => hτ)
      _ ≤ _ := by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hrτ
  obtain ⟨Y,hYW,_,hfil⟩ := inversaLocal hκ hτ hβ hs hc hd hoff hsum
  have hy : 1 - W⁻¹ = Y * (W - 1) := by
    rw [Matrix.inv_eq_left_inv hYW,mul_sub,hYW,mul_one]
  have hrt : Real.sqrt ((r:ℝ)*(H/n)*(6*H)) ≤ 6*H := by
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrτ hβ)).trans_eq
      (by rw [← sq,Real.sqrt_sq hβ])
  have hcost (i) : ∑ k, |Y i k| ≤ costeInversaLocal κ H := by
    exact (hfil i).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrt (by positivity)) hκ.le))
  intro i j
  rw [hy,Matrix.mul_apply]
  calc
    _ ≤ ∑ k, |Y i k * (W-1) k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |Y i k| * (H/n) := sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hw k j) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hcost i) hτ

/-- Al pasar del peso de un átomo a la etiqueta elegida por Poisson
no se pierde ni el exponente ni el equilibrio. -/
theorem comparaPoisson {L : Finset ℕ} {q : Ind n L → ℝ} {ε δ γ : ℝ}
    (hδ : 0 ≤ δ) (hε : ε ≤ 1/2)
    (hpos : ∀ a, 0 < q a)
    (hB : ReinasMascara.Banda (inc n L) univ univ q (polar n L) δ γ)
    (hC : ReinasMascara.Control (inc n L) q (polar n L) ε) :
    let p := puntoEscala n L 0
    EsPunto n L 0 p ∧ (∀ a, p a ≤ 2*q a) ∧
      ReinasMascara.Banda (inc n L) univ univ p (polar n L) (2*δ) (γ/2) := by
  obtain ⟨p,w,heq,he,hc,_⟩ := hC
  have hp : EsPunto n L 0 p := by
    refine ⟨fun a => (heq a).symm ▸ Real.exp_pos _,he,fun a _ => by simp,⟨w,fun a => ?_⟩⟩
    simp [heq]
  have hcomp (a) : q a/2 ≤ p a ∧ p a ≤ 2*q a := by
    have h := abs_le.mp ((hc a).trans hε)
    have h1 := (le_div_iff₀ (hpos a)).mp (show 1/2 ≤ p a/q a by linarith only [h.1])
    have h2 := (div_le_iff₀ (hpos a)).mp (show p a/q a ≤ 2 by linarith only [h.2])
    exact ⟨by linarith only [h1],h2⟩
  dsimp only
  rw [puntoUnico (puntoElegido ⟨p,hp⟩) hp]
  exact ⟨hp,fun a => (hcomp a).2,repone hδ hB he hcomp⟩

/-- Las sumas de cada línea valen uno. En la diagonal, W − I se
reduce exactamente a Π. Fuera de ella, el cruce está controlado por Banda. -/
theorem campoDesdeBanda {π : OrdenFila n} {z : Posicion n} (ht : t < n)
    (hz : ParcialLegal π t z) {γ δ H : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ)
    (hτ : δ + 1/(2*((n-t : ℕ):ℝ)) ≤ H/n)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hB : ReinasMascara.Banda (inc n (vivas π t z)) univ univ (puntoEscala n (vivas π t z) 0)
      (polar n (vivas π t z)) δ γ) :
    ∀ i j, |matrizCampo n (vivas π t z) (masaPoisson n (vivas π t z)) i j| ≤
      (costeInversaLocal (min γ 1) H + 1) * H / n := by
  let L := vivas π t z
  let p := puntoEscala n L 0
  let W := matrizW n L (masaPoisson n L)
  let E := matrizPi n L
  have hn := Nat.zero_lt_of_lt ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : (1:ℝ) ≤ ((n-t : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-t by omega)
  have hsp : (0:ℝ) < ((n-t : ℕ):ℝ) := by linarith
  have hH : 0 ≤ H := by
    have h := (show 0 ≤ δ + 1/(2*((n-t : ℕ):ℝ)) by positivity).trans hτ
    have hx := mul_nonneg h hn'.le
    rwa [div_mul_cancel₀ _ hn'.ne'] at hx
  have hS : ∑ k, polar n L k ^ 2 = 2*((n-t : ℕ):ℝ) := fq_polarCuad ht.le hz
  have hSpos : 0 < ∑ k, polar n L k ^ 2 := by rw [hS]; positivity
  have he (i j) : |E i j| ≤ 1/(2*((n-t : ℕ):ℝ)) := by
    change |polar n L i * polar n L j / (∑ k, polar n L k ^ 2)| ≤ _
    rw [hS,abs_div,abs_mul,abs_of_pos (show 0 < 2*((n-t:ℕ):ℝ) by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul (fq_polarVal n L i).1 (fq_polarVal n L j).1 (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hw (i j) : W i j = corregida (inc n L) p (polar n L) i j := by
    simp only [W,matrizW,masaPoisson,fp_pesoEnumera,Matrix.of_apply,p]
  have heq (i j) : W i j = ReinasMascara.cruce (inc n L) univ p i j + E i j := hw i j
  have hdiag (i) : W i i = 1 + E i i := by
    rw [heq]
    have h : ReinasMascara.cruce (inc n L) univ p i i = 1 := by
      have h' : ReinasMascara.margen (inc n L) univ p i = 1 := hp.eq i (mem_univ i)
      simpa only [ReinasMascara.cruce,ReinasMascara.margen,and_self] using h'
    rw [h]
  have hc := coercivaBrecha hγ (fq_nula n L) hSpos.ne' hB.gap
  have hcW : ∀ v : Fin L.card → ℝ, min γ 1 * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * W i j * v j := by
    intro v
    simp only [hw]
    exact hc v
  have hsym (i j) : W i j = W j i := by rw [hw,hw];exact fp_simetrica _ _ _ i j
  have hd (i) : 1/2 ≤ W i i ∧ W i i ≤ 2 := by
    rw [hdiag]
    have e := abs_le.mp ((he i i).trans (show 1/(2*((n-t:ℕ):ℝ)) ≤ 1/2 by
      rw [div_le_iff₀ (by positivity)]; linarith only [hs]))
    constructor <;> linarith
  have hdiff (i j) : |(W-1) i j| ≤ H/n := by
    by_cases h : i = j
    · subst j
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hdiag, add_sub_cancel_left]
      exact (he i i).trans ((le_add_of_nonneg_left hδ).trans hτ)
    · rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero, heq]
      refine (abs_add _ _).trans ((add_le_add ?_ (he i j)).trans hτ)
      rw [abs_of_nonneg (show 0 ≤ ReinasMascara.cruce (inc n L) univ p i j from
        sum_nonneg fun a _ => (hp.pos a).le)]
      exact hB.dos i (mem_univ _) j (mem_univ _) h
  have hi := entradasInversaLocal hn (seis π t z) (lt_min hγ one_pos) hH hsym hcW hd hdiff
  intro i j
  change |(1-W⁻¹+E) i j| ≤ _
  rw [Matrix.add_apply]
  exact (abs_add _ _).trans ((add_le_add (hi i j)
    ((he i j).trans ((le_add_of_nonneg_left hδ).trans hτ))).trans_eq (by ring))

/-- De la reconstrucción de Bethe y el control de máscara se deducen
simultáneamente las dos cotas. Todas las constantes se eligen antes
del radio, la partición y la altura de la trayectoria. -/
theorem campoResidual : CampoResidual := by
  intro b hb hb1
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ1,h⟩ := reconstruccionFisica
  obtain ⟨ρ₀,hρ₀,hρ⟩ := h b hb hb1
  let γ₀ := ReinasMascara.pleno ι γ / 2
  let H := 2*(M/b) + 1/b
  let A := (costeInversaLocal (min γ₀ 1) H + 1) * H
  let K := max (2*M) A
  have hg : 0 < γ₀ := by unfold γ₀ ReinasMascara.pleno; positivity
  have hH : 0 < H := by unfold H; positivity
  have hA : 0 ≤ A := by
    have hk := lt_min hg one_pos
    unfold A costeInversaLocal
    positivity
  refine ⟨K,ρ₀,hρ₀,?_⟩
  intro ρ hρ0 hρρ
  obtain ⟨m₀,hm₀⟩ := hρ ρ hρ0 hρρ
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₀ m hm
  obtain ⟨ε,N₂,_,hN₂⟩ := ReinasMascara.epsilonUniforme hM hb hι hγ hγ1
  obtain ⟨N₃,hN₃⟩ := ReinasTrayecto.corte hb hb1
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro n hn hn0 π t ht z hz hd
  have hR := hN₁ n (by omega) hn0 π t ht z hz hd
  obtain ⟨_,hlt,hbn⟩ := hN₃ n (by omega) hn0
  have htn := ht.trans_lt hlt
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs : 0 < ((n-t:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htn
  have hsmall := hbn t ht
  have hpre := padreReal htn.le hz hsmall (reconstruyeTC hR)
  have hreg := ReinasMascara.puente hn0 hM hb hγ hγ1 hpre
  have hδ : 0 ≤ (M/b)/(n:ℝ) := by positivity
  have hband := ReinasMascara.bandaPadre hδ hι hγ hreg
  obtain ⟨_,hε,hctrl⟩ := hN₂ n (by omega) hn0
  have hcontrol := (hctrl (seis π t z) hpre).1
  obtain ⟨hp,hp2,hBp⟩ := comparaPoisson hδ hε hreg.pos hband hcontrol
  let L := vivas π t z
  constructor
  · intro i j hij
    obtain ⟨a,ha⟩ := enum_ex ((ReinasTrayecto.celda i j).mpr hij)
    have hq : (inc n L a).card = 4 := (soporte n L a).2.2.mpr ⟨i,j,ha⟩
    change |pesoAtomos n L (puntoEscala n L 0) (cuatro i j)| ≤ _
    rw [← ha,fp_pesoEnumera,abs_of_pos (hp.pos a)]
    calc
      _ ≤ _ := hp2 a
      _ ≤ 2 * (M / ((n-t:ℕ):ℝ)) := mul_le_mul_of_nonneg_left (hpre.dif a hq) (by norm_num)
      _ = (2*M) / ((n-t:ℕ):ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (show 2*M ≤ K from le_max_left _ _) hs.le
  · have hτ : 2*((M/b)/(n:ℝ)) + 1/(2*((n-t:ℕ):ℝ)) ≤ H/n := by
      unfold H
      rw [add_div, mul_div_assoc]
      have h' : 1/(2*((n-t:ℕ):ℝ)) ≤ (1/b)/n := by
        rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hsmall,hs]
      exact add_le_add le_rfl h'
    have hv := campoDesdeBanda htn hz hg (mul_nonneg (by norm_num) hδ) hτ hp hBp
    intro i j
    calc
      _ ≤ A / (n:ℝ) := hv i j
      _ ≤ A / ((n-t:ℕ):ℝ) := div_le_div_of_nonneg_left hA hs
        (by exact_mod_cast Nat.sub_le n t)
      _ ≤ _ := div_le_div_of_nonneg_right (show A ≤ K from le_max_right _ _) hs.le

/-- B4: la misma constante controla todos los costes 1..J, sin premisas físicas. -/
theorem cotaLazos : LeyCotaLazos Λlazos := cotaLazosDesdeCampo campoResidual

end
end ReinasPuente
