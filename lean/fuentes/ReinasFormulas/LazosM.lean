import ReinasFormulas.LazosMF
import ReinasFormulas.LazosMG

/-! # Las trazas de palabras con la inversa de la raíz tienen límite con error o(1/n)

`reduccionLazosMuestra`: si la tabla de la raíz está muestreada y las trazas de palabras de eslabones
muestreados sin inversas tienen límite con error o(1/n), también lo tienen con la inversa de la raíz delante de
cada eslabón. La inversa se trunca en S términos (`lz_fPlano`), las capas son sumables y cambian en O(1/n) del
lado n al lado 2n con constantes sumables (`lz_capas`), y la suma diádica y la convergencia dominada dan el
límite (`lz_union`). -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasExistencia
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-! ## 1. La unión de las capas -/

/-- Si cada f S tiene límite con error o(1/n), las capas f (S+1) − f S están acotadas por M S y cambian en M
S/n del lado n al lado 2n, con M sumable, y f S n tiende a F n cuando S crece, entonces F tiene límite con
error o(1/n). -/
theorem lz_union {f : ℕ → ℕ → ℝ} {F : ℕ → ℝ} {M : ℕ → ℝ} {N : ℕ} (hpl : ∀ S, ∃ t, Plano (f S) t)
    (hM : Summable M) (hb : ∀ S n, N ≤ n → 0 < n → |f (S+1) n - f S n| ≤ M S)
    (hd : ∀ S n, N ≤ n → 0 < n →
      (n:ℝ) * |(f (S+1) n - f S n) - (f (S+1) (2*n) - f S (2*n))| ≤ M S)
    (hc : ∀ n, N ≤ n → 0 < n → Tendsto (fun S => f S n) atTop (𝓝 (F n))) : ∃ t, Plano F t := by
  choose ℓ hℓ using hpl
  let g : ℕ → ℕ → ℝ := fun S n => f (S+1) n - f S n
  let δ : ℕ → ℝ := fun S => ℓ (S+1) - ℓ S
  have hg (S : ℕ) : Plano (g S) (δ S) := fc_plano_sub (hℓ (S+1)) (hℓ S)
  have hdi (S n : ℕ) (hn : N ≤ n) (hp : 0 < n) : (n:ℝ) * |g S n - δ S| ≤ 2 * M S :=
    fc_diadica (fc_plano_tendsto (hg S)) (fun m hm hm0 => hd S m hm hm0) n hn hp
  have hM2 : Summable fun S => 2 * M S := hM.mul_left 2
  have hN1 : N ≤ max N 1 := le_max_left _ _
  have hp1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ : Summable δ := by
    refine Summable.of_norm_bounded (fun S => M S + 2 * M S) (hM.add hM2) fun S => ?_
    have e1 := hb S _ hN1 hp1
    have e2 := hdi S _ hN1 hp1
    have e3 : |g S (max N 1) - δ S| ≤ 2 * M S :=
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hp1)).trans e2
    rw [Real.norm_eq_abs]
    calc |δ S| = |g S (max N 1) - (g S (max N 1) - δ S)| := by ring_nf
      _ ≤ |g S (max N 1)| + |g S (max N 1) - δ S| := abs_sub _ _
      _ ≤ M S + 2 * M S := add_le_add e1 e3
  refine ⟨ℓ 0 + ∑' S, δ S,(fc_plano_iff _ _).mpr ?_⟩
  have hT : Tendsto (fun n : ℕ => ∑' S, (n:ℝ) * (g S n - δ S)) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun (n S : ℕ) => (n:ℝ) * (g S n - δ S))
      (g := fun _ => (0:ℝ)) hM2 (fun S => (fc_plano_iff _ _).mp (hg S)) ?_
    · rwa [tsum_zero] at this
    · filter_upwards [eventually_ge_atTop (max N 1)] with n hn S
      rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast]
      exact hdi S n (hN1.trans hn) (lt_of_lt_of_le hp1 hn)
  have hs := ((fc_plano_iff _ _).mp (hℓ 0)).add hT
  rw [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn0 := hN1.trans hn
  have hp := lt_of_lt_of_le hp1 hn
  have hsum : Summable fun S => g S n :=
    Summable.of_norm_bounded M hM fun S => by rw [Real.norm_eq_abs]; exact hb S n hn0 hp
  rw [fc_suma_capas (f := fun S => f S n) (g := fun S => g S n) hM (fun S => rfl) (fun S => hb S n hn0 hp)
    (hc n hn0 hp),tsum_mul_left,hsum.tsum_sub hδ]
  ring

/-! ## 2. La raíz -/

/-- Desde un tamaño, la tabla de Poisson de la raíz cumple las hipótesis de la comparación entre los lados n y
2n, con unas constantes que no dependen de n. -/
theorem lz_raiz : ∃ (c K Lp A : ℝ) (p : ℝ → ℝ → ℝ) (N : ℕ), 0 < c ∧ c ≤ 1 ∧ ∀ n ≥ N, 0 < n →
    md_Dos n (2*n) (tablaRaiz n) (tablaRaiz (2*n)) p K Lp 1 ∧
      md_Ana n (2*n) (tablaRaiz n) (tablaRaiz (2*n)) c (1/5) A := by
  obtain ⟨c,K,p,⟨N₂,hT⟩,⟨L,hL⟩,hs⟩ := ReinasPuente.tablasRaiz
  obtain ⟨c',hc',hB⟩ := brechaFis c K
  obtain ⟨N₁,hN₁⟩ := hs 1 one_pos
  have h0 : 0 < min c' 1 := lt_min hc' one_pos
  refine ⟨min c' 1,K,max L 0,max 4 (K+1/2),p,max N₁ N₂,h0,min_le_right _ _,fun n hn hp => ?_⟩
  have h1 : N₁ ≤ n := le_of_max_le_left hn
  have hp2 : 0 < 2*n := by omega
  have hTn := hT n (le_of_max_le_right hn) hp
  have hT2 := hT (2*n) (by have := le_of_max_le_right hn; omega) hp2
  have hK : 0 ≤ K := (hTn.1.le.trans (hTn.2.1 ⟨0,hp⟩ ⟨0,hp⟩).1).trans (hTn.2.1 ⟨0,hp⟩ ⟨0,hp⟩).2
  obtain ⟨r1,e1⟩ := fa_cotasH hp hTn
  obtain ⟨r2,e2⟩ := fa_cotasH hp2 hT2
  exact ⟨⟨rfl,hp,hK,le_max_right _ _,zero_le_one,
      fun i j => ⟨hTn.1.le.trans (hTn.2.1 i j).1,(hTn.2.1 i j).2⟩,
      fun i j => ⟨hT2.1.le.trans (hT2.2.1 i j).1,(hT2.2.1 i j).2⟩,
      fun i j => md_muestra hN₁ hp h1 i j,fun i j => md_muestra hN₁ hp2 (by omega) i j,
      fun x y x' y' hx hy hx' hy' => (hL x y x' y' hx hy hx' hy').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩,
    ⟨md_brecha_mono (hB n _ hp hTn) h0 (min_le_left _ _),
      md_brecha_mono (hB (2*n) _ hp2 hT2) h0 (min_le_left _ _),min_le_right _ _,by norm_num,le_rfl,r1,e1,r2,e2⟩⟩

/-! ## 3. La reducción -/

/-- Las trazas de palabras no vacías con la inversa de la raíz delante de cada eslabón tienen límite con error
o(1/n), desde la ley de la raíz y la de las palabras sin inversas. -/
theorem reduccionLazosMuestra : ReduccionLazosMuestra := by
  intro hR hW L hL0 hL
  obtain ⟨c,K,Lp,A,p,N₁,hc,hc1,h1⟩ := lz_raiz
  obtain ⟨y,N₂,hy,h2⟩ := lz_eslabones hL
  have hρ : 0 ≤ 1-1/5*c := by linarith
  have hρ1 : 1-1/5*c < 1 := by linarith
  refine lz_union (f := lz_f tablaRaiz (1/5) L) (M := lz_M K Lp 1 c (1/5) A y L.length) (N := max N₁ N₂)
    (lz_fPlano hR hW hL0 hL (1/5)) (lz_MSuma hρ hρ1 K Lp 1 A y _) (fun S n hn hp => ?_) (fun S n hn hp => ?_)
    fun n hn hp => ?_
  · obtain ⟨H,G⟩ := h1 n (le_of_max_le_left hn) hp
    exact (lz_capas H G hy (h2 n (le_of_max_le_right hn) hp) S).1
  · obtain ⟨H,G⟩ := h1 n (le_of_max_le_left hn) hp
    exact (lz_capas H G hy (h2 n (le_of_max_le_right hn) hp) S).2
  · obtain ⟨H,G⟩ := h1 n (le_of_max_le_left hn) hp
    exact lz_converge hp G.bn G.c1 G.t0 G.t5 G.rn G.en L

end
end ReinasTercero
#print axioms ReinasTercero.reduccionLazosMuestra
