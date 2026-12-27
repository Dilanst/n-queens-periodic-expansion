import ReinasCoste.FilasDesdeMeta
import ReinasCoste.Malla
import ReinasCoste.Diadica

/-!
# Pruebas: las leyes de `FilasDesdeMeta`, con las tablas físicas desde un tamaño N

Se rehacen sólo los teoremas de nivel superior que usaban la hipótesis vacía: las capas (`fa_capas`), la
mayorante diádica (`mayoranteDiadica`) y las reducciones de `FilasC`, con la misma cadena que `FilasCierre` y
`FilasFinal`. Las constantes se toman en un tamaño n ≥ N y los umbrales suben a max(N₀, N); los lemas de
cada tamaño se reutilizan sin cambios. Las identidades de L4 para cada n > 0 son algebraicas
(`fc_terminos_suma`) y no usan las tablas.
-/

namespace ReinasCoste

/-! ## 1. Las capas acotadas -/

section Capas

open Finset Filter Topology Matrix Diagrama

/-- Las capas de la serie, acotadas desde la brecha, B.6 y sus cotas y el recuento de lem:cost, con las tablas
desde un tamaño N. Como `fa_capas`, con c₀ ≤ 5 leída en el tamaño max N 1 y el umbral max N 1. -/
theorem fds_capas (hB : LeyBrechaFis) : LeyCapasAcotadasDesde := by
  intro c K P hT
  obtain ⟨N, hT⟩ := hT
  refine ⟨1 / 5, by norm_num, fun θ hθ hθ5 D hv hcx => ?_⟩
  obtain ⟨c₀, hc₀, hBr⟩ := hB c K
  -- c₀ ≤ 5 se lee en el tamaño max N 1, que tiene tabla
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc₀5 : c₀ ≤ 5 := (hBr (max N 1) (P (max N 1)) hN1 (hT _ (le_max_left _ _) hN1)).2.1
  set A := max 4 (K + 1 / 2) with hA
  set K₁ := 1 / 2 + A + A ^ 2 / c₀ with hK₁
  set K₂ := max (max 2 K) K₁ with hK₂
  have hK₂1 : 1 ≤ K₂ := le_trans (by norm_num) (le_trans (le_max_left 2 K) (le_max_left _ _))
  have hρ0 : 0 ≤ 1 - θ * c₀ := by nlinarith
  have hρ1 : 1 - θ * c₀ < 1 := by nlinarith
  have hcoste := (costeCeroFinal D hv hcx).1
  refine ⟨fun S => fa_cte D K₂ * (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S) / K₂), max N 1, ?_, ?_, ?_⟩
  · have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (fa_cte D K₂ * D.k * θ * A ^ 2 / K₂)
    convert h using 1
    funext S
    ring
  · intro S n hNn hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hTn := hT n (le_trans (le_max_left _ _) hNn) hn
    obtain ⟨hrow, hent⟩ := fa_cotasH hn hTn
    obtain ⟨h1, h2, -, -⟩ := fa_campo_cotas hn (hBr n (P n) hn hTn) hθ hθ5 hrow hent
    have hK₁₂ : K₁ / n ≤ K₂ / n := div_le_div_of_nonneg_right (le_max_right _ _) hn'.le
    have hAc : Acotado K₂ (tableroDe n (lineasFis n) (P n)
        (campoTrunc n (fun i j => P n i j / n) θ (S + 1)) n) := by
      refine ⟨?_, ?_, fun F => ?_, fun i j => ?_, fun l l' => (h1 _ l l').trans hK₁₂⟩
      · show (1 : ℝ) ≤ n
        exact_mod_cast hn
      · show (n : ℝ) ≤ K₂ * n
        nlinarith
      · show ((lineasFis n F).card : ℝ) ≤ K₂ * n
        have h' : ((lineasFis n F).card : ℝ) ≤ 2 * n := by exact_mod_cast fa_card_le n F
        have : (2 : ℝ) ≤ K₂ := le_trans (le_max_left 2 K) (le_max_left _ _)
        nlinarith
      · show |P n i j / n| ≤ K₂ / n
        have hP := hTn.2.1 i j
        rw [abs_of_nonneg (div_nonneg (hTn.1.le.trans hP.1) hn'.le)]
        exact div_le_div_of_nonneg_right (hP.2.trans (le_trans (le_max_right 2 K) (le_max_left _ _)))
          hn'.le
    have hd := fa_dif_valor hv hK₂1 hAc (by positivity) (fun l l' => (h1 S l l').trans hK₁₂)
      (fun l l' => h2 S l l')
    have hpot : (n : ℝ) ^ D.coste.toNat * (n : ℝ) ^ (-D.coste) = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hcoste, zpow_neg, mul_inv_cancel₀]
      exact zpow_ne_zero _ hn'.ne'
    show |(n : ℝ) ^ D.coste.toNat * (valor (tableroDe n (lineasFis n) (P n)
        (campoTrunc n (fun i j => P n i j / n) θ (S + 1)) n) D - valor (tableroDe n (lineasFis n) (P n)
          (campoTrunc n (fun i j => P n i j / n) θ S) n) D)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (n : ℝ) ^ D.coste.toNat * |valor (tableroDe n (lineasFis n) (P n)
          (campoTrunc n (fun i j => P n i j / n) θ (S + 1)) n) D - valor (tableroDe n (lineasFis n) (P n)
            (campoTrunc n (fun i j => P n i j / n) θ S) n) D|
        ≤ (n : ℝ) ^ D.coste.toNat * (fa_cte D K₂ * (n : ℝ) ^ (-D.coste) *
            (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S / n) / (K₂ / n))) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = fa_cte D K₂ * ((n : ℝ) ^ D.coste.toNat * (n : ℝ) ^ (-D.coste)) *
            (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S / n) / (K₂ / n)) := by ring
      _ = fa_cte D K₂ * (D.k * (θ * A ^ 2 * (1 - θ * c₀) ^ S) / K₂) := by
          rw [hpot]
          field_simp
  · intro n hNn hn
    have hTn := hT n (le_trans (le_max_left _ _) hNn) hn
    obtain ⟨hrow, hent⟩ := fa_cotasH hn hTn
    obtain ⟨-, -, -, h4⟩ := fa_campo_cotas hn (hBr n (P n) hn hTn) hθ hθ5 hrow hent
    exact fa_valor_tendsto D n (lineasFis n) (P n) n _ _ h4

end Capas

/-! ## 2. La mayorante diádica -/

section Diadica

open Finset Diagrama

/-- La mayorante (B.10) en forma diádica, con las tablas desde un tamaño N. Como `mayoranteDiadica`, con el
umbral max (max N₁ 1) N para tener las tablas en n y en 2n. -/
theorem mayoranteDiadicaDesde : LeyMayoranteDiadicaDesde := by
  intro c K p P hT hP
  obtain ⟨Nt, hT⟩ := hT
  obtain ⟨c₀', hc₀', hBr⟩ := brechaFis c K
  have hc0 : 0 < min c₀' 1 := lt_min hc₀' one_pos
  set c₀ := min c₀' 1 with hc₀
  have hc1 : c₀ ≤ 1 := min_le_right _ _
  obtain ⟨⟨Lp, hLip⟩, hsamp⟩ := hP
  obtain ⟨N₁, hN₁⟩ := hsamp 1 one_pos
  refine ⟨1 / 5, by norm_num, fun θ hθ hθ5 D hv hcx => ?_⟩
  -- la red entera de los sitios
  obtain ⟨r, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.q × Fin 2)) (md_Lat D)
  set b : Fin r → Fin D.q × Fin 2 → ℤ := fun i => ((bas i : md_Lat D) : Fin D.q × Fin 2 → ℤ) with hbdef
  have hbmem : ∀ i, b i ∈ md_Lat D := fun i => (bas i).2
  have hbind : LinearIndependent ℤ b :=
    bas.linearIndependent.map' (md_Lat D).subtype (Submodule.ker_subtype _)
  have hBsum : ∀ y : Fin r → ℤ, md_zb b y = ∑ i, y i • b i := by
    intro y
    funext κ
    simp [md_zb, Finset.sum_apply, smul_eq_mul]
  have hmem : ∀ y : Fin r → ℤ, md_zb b y ∈ md_Lat D := by
    intro y
    rw [hBsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbmem i)
  have hspan : ∀ z ∈ md_Lat D, ∃ y : Fin r → ℤ, z = md_zb b y := by
    intro z hz
    refine ⟨fun i => bas.repr ⟨z, hz⟩ i, ?_⟩
    rw [hBsum]
    have := congrArg Subtype.val (bas.sum_repr ⟨z, hz⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  have huniq : ∀ y y' : Fin r → ℤ, md_zb b y = md_zb b y' → y = y' := by
    intro y y' h
    rw [hBsum, hBsum] at h
    have h2 : ∑ i, (y - y') i • b i = 0 := by
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self]
    funext i
    have := Fintype.linearIndependent_iff.mp hbind (y - y') h2 i
    rwa [Pi.sub_apply, sub_eq_zero] at this
  have hdim : r ≤ 2 * D.q - D.rango := md_dim D b hbind hbmem
  obtain ⟨y₁, hy₁⟩ := hspan _ (md_uno_mem D)
  obtain ⟨M₀, -, hM₀⟩ := fc_caja_cota b (fc_indep_real b hbind)
  set M := max M₀ 2 with hMdef
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM : ∀ (m : ℕ) (y : Fin r → ℤ), (∀ κ, 0 ≤ md_zb b y κ ∧ md_zb b y κ ≤ (m : ℤ) - 1) →
      ∀ k, |y k| ≤ ((M * m : ℕ) : ℤ) := by
    intro m y h k
    have h1 := hM₀ m y h k
    refine h1.trans ?_
    have : M₀ * m ≤ M * m := Nat.mul_le_mul_right m (le_max_left _ _)
    exact_mod_cast this
  set β₁ : ℕ := ∑ κ : Fin D.q × Fin 2, ∑ k, 2 * (b k κ).natAbs with hβ₁def
  have hβ₁ : ∀ κ, ∑ k, 2 * |b k κ| ≤ β₁ := by
    intro κ
    have h1 : ∑ k, 2 * |b k κ| = ((∑ k, 2 * (b k κ).natAbs : ℕ) : ℤ) := by
      simp [Int.natCast_natAbs, Nat.cast_sum, Nat.cast_mul]
    rw [h1]
    have h2 := single_le_sum (f := fun κ : Fin D.q × Fin 2 => ∑ k, 2 * (b k κ).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ κ)
    exact_mod_cast h2
  -- la envolvente
  set ρ := 1 - θ * c₀ with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; nlinarith
  have hρ1 : ρ < 1 := by rw [hρ]; nlinarith
  have hsum := md_env_sum hρ0 hρ1
  set T := ∑' s : ℕ, (1 + (s : ℝ)) ^ 3 * ρ ^ s with hTdef
  have hTb : ∀ S', ∑ s ∈ range S', (1 + (s : ℝ)) ^ 3 * ρ ^ s ≤ T :=
    fun S' => hsum.sum_le_tsum _ (fun s _ => by positivity)
  set A := max 4 (K + 1 / 2) with hAdef
  set Lp' := max Lp 0 with hLp'
  have hLip' : ∀ x y x' y' : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x' ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 → |p x y - p x' y'| ≤ Lp' * (|x - x'| + |y - y'|) := by
    intro x y x' y' hx hy hx' hy'
    exact (hLip x y x' y' hx hy hx' hy').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set C := (2 * M + 3 : ℝ) ^ Fintype.card (Fin r ⊕ (fb_base D 1).τ) *
    (3 + 4 * Fintype.card (md_W D) * (2 * ((4 * (2 * β₁ + 2) + β₁ + 3 : ℕ) : ℝ) + 1)) with hCdef
  refine ⟨fun S => C * (md_Xg D K Lp' 1 β₁ c₀ θ A T S + md_Ag D K c₀ θ A S),
    max (max N₁ 1) Nt, ?_, ?_⟩
  · -- sumabilidad
    exact ((md_Xg_sum D K Lp' 1 β₁ A T hρ0 hρ1).add (md_Ag_sum D K A hρ0 hρ1)).mul_left C
  · intro S n hn hn0
    have hnN : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnT : Nt ≤ n := le_trans (le_max_right _ _) hn
    have h2n0 : 0 < 2 * n := by omega
    have h2nN : N₁ ≤ 2 * n := by omega
    have h2nT : Nt ≤ 2 * n := by omega
    have hTn := hT n hnT hn0
    have hT2n := hT (2 * n) h2nT h2n0
    have hK0 : 0 ≤ K := by
      have := hTn.2.1 ⟨0, hn0⟩ ⟨0, hn0⟩
      linarith [hTn.1]
    have hbn : ∀ i j, 0 ≤ P n i j ∧ P n i j ≤ K := fun i j =>
      ⟨le_trans hTn.1.le (hTn.2.1 i j).1, (hTn.2.1 i j).2⟩
    have hbN : ∀ i j, 0 ≤ P (2 * n) i j ∧ P (2 * n) i j ≤ K := fun i j =>
      ⟨le_trans hT2n.1.le (hT2n.2.1 i j).1, (hT2n.2.1 i j).2⟩
    have H : md_Dos n (2 * n) (P n) (P (2 * n)) p K Lp' 1 :=
      ⟨rfl, hn0, hK0, le_max_right _ _, zero_le_one, hbn, hbN,
        fun i j => md_muestra hN₁ hn0 hnN i j, fun i j => md_muestra hN₁ h2n0 h2nN i j, hLip'⟩
    obtain ⟨hrn, hen⟩ := fa_cotasH hn0 hTn
    obtain ⟨hrN, heN⟩ := fa_cotasH h2n0 hT2n
    have G : md_Ana n (2 * n) (P n) (P (2 * n)) c₀ θ A :=
      ⟨md_brecha_mono (hBr n (P n) hn0 hTn) hc0 (min_le_left _ _),
        md_brecha_mono (hBr (2 * n) (P (2 * n)) h2n0 hT2n) hc0 (min_le_left _ _),
        hc1, hθ, hθ5, hrn, hen, hrN, heN⟩
    exact md_paso b hv hcx hmem hspan huniq M hM2 hM hy₁.symm hdim β₁ hβ₁ H G hc0 T hTb S

end Diadica

/-! ## 3. Las reducciones con las tablas desde un tamaño N -/

section Reducciones

open Finset Filter Topology ReinasExistencia

/-- La mayorante continua desde la diádica (como `reduccionMayorante`). -/
theorem fds_reduccionMayorante (hC : LeyCampoEnCasillas) (hM : LeyMallaCasillas)
    (hDi : LeyMayoranteDiadicaDesde) : LeyMayoranteCampoDesde := by
  intro c K p P hT hP
  obtain ⟨θ₀, hθ₀, hd⟩ := hDi c K p P hT hP
  refine ⟨θ₀, hθ₀, fun θ hθ hθle D hv hc => ?_⟩
  obtain ⟨M, N₀, hMs, hMb⟩ := hd θ hθ hθle D hv hc
  have hpl : ∀ S, ∃ t, Plano (fc_tr P θ D S) t := fun S => fc_tr_plano hC hM hP hv hc θ S
  choose ℓ hℓ using hpl
  refine ⟨fun S => ℓ (S + 1) - ℓ S, fun S => 2 * M S, N₀, hMs.mul_left 2, fun S n hn hn0 => ?_⟩
  have hlim : Tendsto (fc_capa P θ D S) atTop (𝓝 (ℓ (S + 1) - ℓ S)) := by
    refine ((fc_plano_tendsto (hℓ (S + 1))).sub (fc_plano_tendsto (hℓ S))).congr (fun m => ?_)
    exact (fc_capa_eq P θ D S m).symm
  exact fc_diadica hlim (fun m hm hm0 => hMb S m hm hm0) n hn hn0

/-- L4 con límite ordinario para un diagrama, por Tannery (como `reduccionL4DiagramaLimite`). -/
theorem fds_reduccionL4DiagramaLimite (hC : LeyCampoEnCasillas) (hL : LeyLimiteCasillas)
    (hK : LeyCapasAcotadasDesde) : LeyL4DiagramaLimiteDesde := by
  intro c K p P hT hP D hv hc
  obtain ⟨θ, hθ, hcap⟩ := hK c K P hT
  obtain ⟨M, N₀, hMs, hMb, hconv⟩ := hcap θ hθ le_rfl D hv hc
  have hlim : ∀ S, ∃ t, Tendsto (fc_tr P θ D S) atTop (𝓝 t) :=
    fun S => fc_tr_limite hC hL hP hv hc θ S
  choose ℓ hℓ using hlim
  refine ⟨ℓ 0 + ∑' S, (ℓ (S + 1) - ℓ S), ?_⟩
  have hTa : Tendsto (fun n => ∑' S, fc_capa P θ D S n) atTop (𝓝 (∑' S, (ℓ (S + 1) - ℓ S))) := by
    apply tendsto_tsum_of_dominated_convergence (f := fun n S => fc_capa P θ D S n) hMs
    · intro S
      refine ((hℓ (S + 1)).sub (hℓ S)).congr (fun n => ?_)
      exact (fc_capa_eq P θ D S n).symm
    · filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn S
      rw [Real.norm_eq_abs]
      exact hMb S n (le_trans (le_max_left _ _) hn)
        (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn))
  refine ((hℓ 0).add hTa).congr' ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
  exact (fc_fis_eq hMs (fun S => hMb S n hn0 hn1) (hconv n hn0 hn1)).symm

/-- L4 con error o(1/n) para un diagrama, por Tannery con la mayorante (como `reduccionL4Diagrama`). -/
theorem fds_reduccionL4Diagrama (hC : LeyCampoEnCasillas) (hM : LeyMallaCasillas)
    (hK : LeyCapasAcotadasDesde) (hMay : LeyMayoranteCampoDesde) : LeyL4DiagramaDesde := by
  intro c K p P hT hP D hv hc
  obtain ⟨θ₁, hθ₁, hcap⟩ := hK c K P hT
  obtain ⟨θ₂, hθ₂, hmay⟩ := hMay c K p P hT hP
  have hθ : 0 < min θ₁ θ₂ := lt_min hθ₁ hθ₂
  obtain ⟨M, N₀, hMs, hMb, hconv⟩ := hcap (min θ₁ θ₂) hθ (min_le_left _ _) D hv hc
  obtain ⟨δ, M', N₁, hM's, hM'b⟩ := hmay (min θ₁ θ₂) hθ (min_le_right _ _) D hv hc
  set θ := min θ₁ θ₂ with hθdef
  have hpl : ∀ S, ∃ t, Plano (fc_tr P θ D S) t := fun S => fc_tr_plano hC hM hP hv hc θ S
  choose ℓ hℓ using hpl
  -- cada capa tiene límite δ S con error o(1/n)
  have hcapa : ∀ S, Plano (fc_capa P θ D S) (δ S) := by
    intro S
    have h1 : Plano (fc_capa P θ D S) (ℓ (S + 1) - ℓ S) :=
      fc_plano_congr (fun n _ => (fc_capa_eq P θ D S n).symm) (fc_plano_sub (hℓ (S + 1)) (hℓ S))
    have h2 : Tendsto (fc_capa P θ D S) atTop (𝓝 (δ S)) :=
      fc_tendsto_de_cota (N := N₁) (fun n hn hn0 => hM'b S n hn hn0)
    rwa [tendsto_nhds_unique (fc_plano_tendsto h1) h2] at h1
  set n₁ := max (max N₀ N₁) 1 with hn₁
  have hn₁0 : N₀ ≤ n₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn₁1 : N₁ ≤ n₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn₁p : 0 < n₁ := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hn₁r : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁p
  -- δ es sumable
  have hδ : Summable δ := by
    refine Summable.of_norm_bounded (fun S => M S + M' S) (hMs.add hM's) (fun S => ?_)
    rw [Real.norm_eq_abs]
    have e1 := hMb S n₁ hn₁0 hn₁p
    have e2 := hM'b S n₁ hn₁1 hn₁p
    have e3 : |fc_capa P θ D S n₁ - δ S| ≤ M' S := by
      refine le_trans ?_ e2
      exact le_mul_of_one_le_left (abs_nonneg _) hn₁r
    calc |δ S| = |fc_capa P θ D S n₁ - (fc_capa P θ D S n₁ - δ S)| := by ring_nf
      _ ≤ |fc_capa P θ D S n₁| + |fc_capa P θ D S n₁ - δ S| := abs_sub _ _
      _ ≤ M S + M' S := add_le_add e1 e3
  refine ⟨ℓ 0 + ∑' S, δ S, ?_⟩
  rw [fc_plano_iff]
  have hTa : Tendsto (fun n : ℕ => ∑' S, (n : ℝ) * (fc_capa P θ D S n - δ S)) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun (n : ℕ) S => (n : ℝ) * (fc_capa P θ D S n - δ S))
      (g := fun _ => (0 : ℝ)) hM's (fun S => (fc_plano_iff _ _).mp (hcapa S)) ?_
    · rwa [tsum_zero] at this
    · filter_upwards [eventually_ge_atTop (max N₁ 1)] with n hn S
      have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      exact hM'b S n (le_trans (le_max_left _ _) hn) hn1
  have h0 := (fc_plano_iff _ _).mp (hℓ 0)
  have hsum := h0.add hTa
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop n₁] with n hn
  have hn0 : N₀ ≤ n := le_trans hn₁0 hn
  have hn1 : 0 < n := lt_of_lt_of_le hn₁p hn
  have hs : Summable (fun S => fc_capa P θ D S n) :=
    Summable.of_norm_bounded M hMs (fun S => by rw [Real.norm_eq_abs]; exact hMb S n hn0 hn1)
  rw [fc_fis_eq hMs (fun S => hMb S n hn0 hn1) (hconv n hn0 hn1), tsum_mul_left, hs.tsum_sub hδ]
  ring

/-- L4 desde L4 para cada diagrama, con error o(1/n) (como `reduccionL4`). -/
theorem fds_reduccionL4 (hL4 : LeyL4DiagramaDesde) : LeyL4Desde := by
  intro c K p P hT hP j _
  have hD : ∀ D : Diagrama, D.Valido ∧ D.Conexo → ∃ τ,
      Plano (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) τ :=
    fun D h => hL4 c K p P hT hP D h.1 h.2
  choose! τD hτD using hD
  set l := fc_terminos j with hl
  have hprop := fc_terminos_prop j
  have hterm : ∀ t : Fin l.length, Plano (fun n : ℕ => (l[t.1]).1 *
      ((l[t.1]).2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)
      ((l[t.1]).1 * ((l[t.1]).2.map τD).prod) := fun t =>
    fc_plano_mul (fc_plano_const _)
      (fc_plano_prod _ fun D hD => hτD D ((hprop _ (List.getElem_mem _)).1 D hD))
  refine ⟨l.length, fun t => (l[t.1]).1, fun t => (l[t.1]).2,
    fun t => (l[t.1]).1 * ((l[t.1]).2.map τD).prod, fun t => (hprop _ (List.getElem_mem _)).1,
    fun t => (hprop _ (List.getElem_mem _)).2, fun n _ => ?_, hterm, ?_⟩
  · rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact (Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)).symm
  · refine fc_plano_congr (fun n _ => ?_) (fc_plano_sum univ fun t _ => hterm t)
    rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)

/-- L4 desde L4 para cada diagrama, con límite ordinario (como `reduccionL4Limite`). -/
theorem fds_reduccionL4Limite (hL4 : LeyL4DiagramaLimiteDesde) : LeyL4LimiteDesde := by
  intro c K p P hT hP j _
  have hD : ∀ D : Diagrama, D.Valido ∧ D.Conexo → ∃ τ,
      Tendsto (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) atTop (𝓝 τ) :=
    fun D h => hL4 c K p P hT hP D h.1 h.2
  choose! τD hτD using hD
  set l := fc_terminos j with hl
  have hprop := fc_terminos_prop j
  have hterm : ∀ t : Fin l.length, Tendsto (fun n : ℕ => (l[t.1]).1 *
      ((l[t.1]).2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) atTop
      (𝓝 ((l[t.1]).1 * ((l[t.1]).2.map τD).prod)) := fun t =>
    (tendsto_list_prod _ fun D hD => hτD D ((hprop _ (List.getElem_mem _)).1 D hD)).const_mul _
  refine ⟨l.length, fun t => (l[t.1]).1, fun t => (l[t.1]).2,
    fun t => (l[t.1]).1 * ((l[t.1]).2.map τD).prod, fun t => (hprop _ (List.getElem_mem _)).1,
    fun t => (hprop _ (List.getElem_mem _)).2, fun n _ => ?_, hterm, ?_⟩
  · rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact (Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)).symm
  · refine (tendsto_finset_sum univ fun t _ => hterm t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    rw [fc_terminos_suma j (n : ℝ) (tableroFis n (P n)), ← hl]
    exact Fin.sum_univ_fun_getElem l (fun tm : ℝ × List Diagrama => tm.1 *
      (tm.2.map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod)

/-- Las dos filas que pide `LeyC2Partes` (como `reduccionFilasC2`). -/
theorem fds_reduccionFilasC2 (hL4 : LeyL4Desde) (hL4L : LeyL4LimiteDesde) : LeyFilasC2Desde := by
  intro c K p P hT hP
  obtain ⟨_, _, _, _, -, -, -, -, h1⟩ := hL4 c K p P hT hP 1 le_rfl
  obtain ⟨_, _, _, _, -, -, -, -, h2⟩ := hL4L c K p P hT hP 2 (by norm_num)
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

end Reducciones

/-! ## 4. Las ocho leyes -/

/-- Las capas acotadas. -/
theorem capasAcotadasDesde : LeyCapasAcotadasDesde := fds_capas brechaFis

/-- La mayorante continua (B.10). -/
theorem mayoranteCampoDesde : LeyMayoranteCampoDesde :=
  fds_reduccionMayorante campoEnCasillas mallaCasillas mayoranteDiadicaDesde

/-- L4 para un diagrama con error o(1/n). -/
theorem l4DiagramaDesde : LeyL4DiagramaDesde :=
  fds_reduccionL4Diagrama campoEnCasillas mallaCasillas capasAcotadasDesde mayoranteCampoDesde

/-- L4 para un diagrama con límite ordinario. -/
theorem l4DiagramaLimiteDesde : LeyL4DiagramaLimiteDesde :=
  fds_reduccionL4DiagramaLimite campoEnCasillas limiteCasillas capasAcotadasDesde

/-- L4: para todo j ≥ 1, n^j 𝓑_j tiene límite con error o(1/n). -/
theorem l4Desde : LeyL4Desde := fds_reduccionL4 l4DiagramaDesde

/-- L4 con límite ordinario. -/
theorem l4LimiteDesde : LeyL4LimiteDesde := fds_reduccionL4Limite l4DiagramaLimiteDesde

/-- Las dos entradas de c₂: n𝓑₁ = τ₂ + o(1/n) y n²𝓑₂ → τ₃. -/
theorem filasC2Desde : LeyFilasC2Desde := fds_reduccionFilasC2 l4Desde l4LimiteDesde

end ReinasCoste
