import ReinasFormulas.MuestrasJ

/-! # Muestras, parte K: el límite de las respuestas y la ley

Cada solución w_n, prolongada a los tramos, casi resuelve la ecuación en cualquier otro tablero. Por la cota de
la inversa, las prolongaciones Ω_n forman una sucesión de Cauchy con error C (1/n + 1/m), y su límite ω es
lipschitziano y cumple |w_n − ω| ≤ C/n en los centros. Con el paso de n a 3n y `mu_gana` queda O(1/n²). -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-- Prolongaciones lipschitzianas Ω_n de las soluciones, a distancia C (1/n + 1/m) unas de otras. -/
theorem mu_cauchy {T : ∀ n, Fin n → Fin n → ℝ} (hT : MuestraTabla T) {m w : ∀ n, LinFis n → ℝ}
    (hm : MuestraLinea m) (hw : LineaRegular w) {Cx : ℝ} {Nx : ℕ} (hr : mu_Resuelve T m w Cx Nx) :
    ∃ (Ω : ℕ → Fam → ℝ → ℝ) (K C : ℝ) (N : ℕ), 0 ≤ C ∧ 0 < N ∧
      (∀ n ≥ N, ∀ F, cm_Lip1 (tramoL F) (Ω n F) K) ∧
      (∀ n ≥ N, ∀ l : LinFis n, Ω n l.val.1 (centroL l.val/n) = w n l) ∧
      ∀ n ≥ N, ∀ k ≥ N, ∀ F, ∀ t ∈ tramoL F, |Ω n F t - Ω k F t| ≤ C/n + C/k := by
  obtain ⟨A₀,Na,hA₀,ha⟩ := mu_cotaRegular hw
  obtain ⟨K,Nk,hK,hk⟩ := mu_lipRegular hw
  have hA : 0 ≤ A₀+2*K := by positivity
  obtain ⟨C₁,K₁,N₁,hC₁,hK₁,casi⟩ := mu_casiEcuacion hT hm hK hA
  have ex (n : ℕ) : ∃ ω, n ≥ Na+Nk+1 → mu_Buena K (A₀+2*K) ω ∧
      ∀ l : LinFis n, ω l.val.1 (centroL l.val/n) = w n l := by
    by_cases h : n ≥ Na+Nk+1
    · obtain ⟨ω,h1,h2⟩ := mu_extiende (by omega : 0 < n) hK (ha n (by omega) (by omega))
        (hk n (by omega) (by omega))
      exact ⟨ω,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨fun _ _ => 0,fun a => absurd a h⟩
  choose Ω hΩ using ex
  let N := Na+Nk+1+N₁+Nx
  let C : ℝ := Cx*(C₁+K₁)+2*K
  have hCx := hr.1
  have hC : 0 ≤ C := by positivity
  refine ⟨Ω,K,C,N,hC,by omega,fun n hn => (hΩ n (by omega)).1.1,fun n hn => (hΩ n (by omega)).2,
    fun n hn k hk F t ht => ?_⟩
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hx : (0:ℝ) < n := by exact_mod_cast hn0
  have hy : (0:ℝ) < k := by exact_mod_cast hk0
  obtain ⟨b1,v1⟩ := hΩ n (by omega)
  obtain ⟨b2,v2⟩ := hΩ k (by omega)
  obtain ⟨E,e1,e2⟩ := casi (Ω n) b1
  -- el defecto de Ω n es pequeño en todos los puntos
  have defecto (G : Fam) (s : ℝ) (hs : s ∈ tramoL G) : |E G s| ≤ (C₁+K₁)/n := by
    obtain ⟨l,rfl,hl⟩ := mu_densa hn0 G hs
    have a := e2 n (by omega) hn0 l
    have q : mu_mues (Ω n) n = w n := funext v1
    rw [q,(hr.2 n (by omega) hn0).1,sub_self,zero_sub,abs_neg] at a
    have b := (e1 l.val.1 s hs _ (cm_centroEn hn0 l)).trans (mul_le_mul_of_nonneg_left hl hK₁)
    have c := abs_sub_abs_le_abs_sub (E l.val.1 s) (E l.val.1 (centroL l.val/n))
    have d : (C₁+K₁)/(n:ℝ) = C₁/n + K₁*(1/n) := by ring
    rw [d]; linarith
  -- en los centros del tablero k
  have centros (l : LinFis k) : |mu_mues (Ω n) k l - w k l| ≤ Cx*(C₁/k + (C₁+K₁)/n) := by
    obtain ⟨r1,X,r2,r3⟩ := hr.2 k (by omega) hk0
    refine mu_invierte r2 r3 (z := fun l => mu_mues (Ω n) k l - w k l) (by positivity) (fun l => ?_) l
    have q : (1 + matH k fun i j => T k i j / k).mulVec (fun l => mu_mues (Ω n) k l - w k l) l =
        (1 + matH k fun i j => T k i j / k).mulVec (mu_mues (Ω n) k) l - m k l := by
      rw [← r1]; exact congrFun (Matrix.mulVec_sub _ (mu_mues (Ω n) k) (w k)) l
    rw [q]
    have a := e2 k (by omega) hk0 l
    have b := defecto l.val.1 _ (cm_centroEn hk0 l)
    have c := abs_sub_abs_le_abs_sub ((1 + matH k fun i j => T k i j / k).mulVec (mu_mues (Ω n) k) l - m k l)
      (E l.val.1 (centroL l.val/k))
    linarith
  -- en todo el tramo
  obtain ⟨l,rfl,hl⟩ := mu_densa hk0 F ht
  have a1 := (b1.1 l.val.1 t ht _ (cm_centroEn hk0 l)).trans (mul_le_mul_of_nonneg_left hl hK)
  have a2 := (b2.1 l.val.1 t ht _ (cm_centroEn hk0 l)).trans (mul_le_mul_of_nonneg_left hl hK)
  have a3 := centros l
  change |Ω n l.val.1 (centroL l.val/k) - w k l| ≤ _ at a3
  rw [← v2 l] at a3
  have p1 : 0 ≤ 2*K/(n:ℝ) := by positivity
  have p2 : 0 ≤ Cx*K₁/(k:ℝ) := by positivity
  have p3 : C/(n:ℝ) + C/k = Cx*(C₁/k + (C₁+K₁)/n) + 2*K/n + Cx*K₁/k + 2*(K*(1/k)) := by simp only [C]; ring
  rw [p3]
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]

/-- Primera aproximación: las soluciones siguen a una función lipschitziana con error O(1/n). -/
theorem mu_primera {T : ∀ n, Fin n → Fin n → ℝ} (hT : MuestraTabla T) {m w : ∀ n, LinFis n → ℝ}
    (hm : MuestraLinea m) (hw : LineaRegular w) {Cx : ℝ} {Nx : ℕ} (hr : mu_Resuelve T m w Cx Nx) :
    ∃ ω : Fam → ℝ → ℝ, (∀ F, ∃ L : ℝ, ∀ s ∈ tramoL F, ∀ t ∈ tramoL F, |ω F s - ω F t| ≤ L * |s-t|) ∧
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l : LinFis n,
        |w n l - ω l.val.1 (centroL l.val/n)| ≤ C/n := by
  obtain ⟨Ω,K,C,N,hC,hN,h1,h2,h3⟩ := mu_cauchy hT hm hw hr
  have cero : Tendsto (fun k : ℕ => C/((k+N:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
  have lim (F : Fam) (t : ℝ) : ∃ a, t ∈ tramoL F → Tendsto (fun k => Ω (k+N) F t) atTop (𝓝 a) := by
    by_cases ht : t ∈ tramoL F
    · have hc : CauchySeq fun k => Ω (k+N) F t := by
        refine cauchySeq_of_le_tendsto_0 (fun k : ℕ => C/((k+N:ℕ):ℝ) + C/((k+N:ℕ):ℝ)) (fun i j k hi hj => ?_)
          (by simpa using cero.add cero)
        have baja (i : ℕ) (hi : k ≤ i) : C/((i+N:ℕ):ℝ) ≤ C/((k+N:ℕ):ℝ) :=
          div_le_div_of_nonneg_left hC (by exact_mod_cast (by omega : 0 < k+N))
            (by exact_mod_cast (by omega : k+N ≤ i+N))
        rw [Real.dist_eq]
        exact (h3 _ (by omega) _ (by omega) F t ht).trans (add_le_add (baja i hi) (baja j hj))
      obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => absurd h ht⟩
  choose ω hω using lim
  refine ⟨ω,fun F => ⟨K,fun s hs t ht => ?_⟩,C,N,hC,fun n hn hp l => ?_⟩
  · exact le_of_tendsto' ((hω F s hs).sub (hω F t ht)).abs fun k => h1 (k+N) (by omega) F s hs t ht
  · have hc := cm_centroEn hp l
    rw [← h2 n hn l]
    refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := Ω n l.val.1 (centroL l.val/n))).sub
      (hω l.val.1 _ hc)).abs ?_ fun k => h3 n hn (k+N) (by omega) l.val.1 _ hc
    simpa using cero.const_add (C/(n:ℝ))

/-! ## La ley -/

/-- La inversa de la raíz resuelve la ecuación desde un tamaño, con filas acotadas. -/
theorem mu_raizResuelve (m : ∀ n, LinFis n → ℝ) :
    ∃ (C : ℝ) (N : ℕ), mu_Resuelve tablaRaiz m (fun n => (inversaT tablaRaiz n).mulVec (m n)) C N := by
  obtain ⟨P,hP,_,h⟩ := co_raizCerca
  obtain ⟨L,_,_,hL⟩ := co_inversa hP
  obtain ⟨C,N,hC,hD⟩ := hL 0 tablaRaiz h
  refine ⟨C,N,hC,fun n hn hp => ⟨?_,inversaT tablaRaiz n,(hD n hn hp).izquierda,(hD n hn hp).filas⟩⟩
  rw [Matrix.mulVec_mulVec,(hD n hn hp).derecha,Matrix.one_mulVec]

/-- La ley, para una tabla muestreada cuya ecuación se resuelve con cotas. -/
theorem mu_ley {T : ∀ n, Fin n → Fin n → ℝ} (hT : MuestraTabla T) {m w : ∀ n, LinFis n → ℝ}
    (hm : MuestraLinea m) (hw : LineaRegular w) (hr : ∃ C N, mu_Resuelve T m w C N) : MuestraLinea w := by
  obtain ⟨C,N,hr⟩ := hr
  obtain ⟨ω,h1,h2⟩ := mu_primera hT hm hw hr
  exact ⟨hw,ω,h1,mu_gana (mu_respuestaTriple hT hm hw hr) h2⟩

/-- La inversa de la raíz aplicada a un vector muestreado da otro. -/
theorem leyRespuestaMuestra : LeyRespuestaMuestra := fun m hm =>
  mu_ley (T := tablaRaiz) (m := m) (w := fun n => (inversaT tablaRaiz n).mulVec (m n)) leyRaizMuestra hm
    (fi_responde leyInversaRegular leyMasasRegular hm.1) (mu_raizResuelve m)

end
end ReinasTercero
#print axioms ReinasTercero.leyRespuestaMuestra
