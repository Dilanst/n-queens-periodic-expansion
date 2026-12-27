import ReinasCorrespondencia.Segunda
namespace ReinasCorrespondencia
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000

variable {n : ℕ}

theorem precioMarcaW (hn : 128 ≤ n) {L C : ℝ} (hl : 0 ≤ L) (hc : 0 ≤ C)
    (he : ∀ a, |campoJota n a| ≤ L)
    {w y : VectorR n} (hd : RelJ (w-y) (C/(n:ℝ)^2)) :
    |marcaW n w - marcaW n y| ≤ (2*L*C)/(n:ℝ)^2 := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  let q := familiaRaiz n 0
  have hq (a) : 0 ≤ q a := ((perfilOrigen hn).pos a).le
  have hm : ∑ a ∈ interiorT n, q a ≤ 6*(n:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hq i)).trans (sumaMasaJota hn)
  have est (a) (ha : a ∈ interiorT n) : q a ≤ L/(3*n) := by
    have h := (le_abs_self _).trans (he a)
    rw [campoJota,if_pos (mem_filter.mp ha).2] at h
    exact (le_div_iff₀ (by positivity : 0 < (3:ℝ)*n)).mpr (by unfold q; linarith)
  unfold marcaW
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ interiorT n, (L/(3*n)*(C/(n:ℝ)^2))*q a := by
      refine sum_le_sum fun a ha => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (hq a),mul_assoc]
      exact mul_le_mul (est a ha) (hd a) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ L/(3*n)*(C/(n:ℝ)^2))).trans_eq ?_
      field_simp
      ring

def bloqueDosJ (J : Linea → Linea → ℝ) (n : ℕ) :=
  let v := vM n
  let b := ∑ i, pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i)
  mediaSegunda n v 0 + (dFija n v 0).dos/(12*(n:ℝ)) + 5/2*marcaW n (wCorta J n) +
    (b + pares n (restoGram n) (kDos n) - pares n (normalUno n) (normalUno n))/4

def comunJ (J : Linea → Linea → ℝ) (n : ℕ) :=
  bloqueDosJ J n + bloqueUno n (vCorta J n) (corta J 1 n) (kCorta J n)

theorem diferenciaComun (hn : 0 < n) (J : Linea → Linea → ℝ) :
    respuestaJ J n - comunJ J n = 5/2*(marcaW n (wM n) - marcaW n (wCorta J n)) := by
  have h := reunionLocal hn (vM n) (wM n)
  have eq : mediaFija polDos n = mediaSegunda n (vM n) (wM n) := rfl
  unfold respuestaJ comunJ bloqueDos bloqueDosJ
  dsimp only
  rw [eq,h]
  ring

theorem cotaComun {J : Linea → Linea → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (he : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta J 1 n) (D*(1/(n:ℝ))^3)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |respuestaJ J n - comunJ J n| ≤ A/(n:ℝ)^2 := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  obtain ⟨C,hc,hC⟩ := errorWPorAtomo hd he
  refine ⟨5*L*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 128,hL,hC] with n hn h₁ h₂
  rw [diferenciaComun (by omega : 0 < n),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/2)]
  exact (mul_le_mul_of_nonneg_left (precioMarcaW hn hl hc h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 5/2)).trans_eq (by ring)

theorem criterioComun :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio),
      nucleoFisicoJ P N ∧
      Tendsto (fun n => sumaPares n - comunJ N.J n) atTop (𝓝 0) ∧
      (MallaPares ↔ ∃ a b : ℝ, Tendsto (fun n : ℕ => comunJ N.J n - n*a) atTop (𝓝 b)) := by
  obtain ⟨P,N,C,m,hp,he⟩ := inversaDeRaiz
  have ht : ∀ᶠ n : ℕ in atTop, Entradas (restoGram n - corta N.J 1 n)
      (|C 1| * (1/(n:ℝ))^3) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    exact he n hn 1 le_rfl
  obtain ⟨A,_,hA⟩ := cotaComun (abs_nonneg _) ht
  have h0 : Tendsto (fun n : ℕ => A/(n:ℝ)^2) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    refine tendsto_atTop_mono' _ ?_ (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_self_pow₀ (by exact_mod_cast hn) (by decide : 2 ≠ 0)
  have h1 : Tendsto (fun n => respuestaJ N.J n - comunJ N.J n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    simpa only [Real.norm_eq_abs] using hA
  have hl := (sustituyeRespuesta (abs_nonneg _) ht).1.add h1
  rw [add_zero] at hl
  have hlim : Tendsto (fun n => sumaPares n - comunJ N.J n) atTop (𝓝 0) :=
    hl.congr' (Eventually.of_forall (by intro n; ring))
  refine ⟨P,N,hp,hlim,?_⟩
  unfold MallaPares
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  constructor
  · intro h
    have h' := h.sub hlim
    rw [sub_zero] at h'
    exact h'.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have h' := h.add hlim
    rw [add_zero] at h'
    exact h'.congr' (Eventually.of_forall (by intro n; ring))

end
end ReinasCorrespondencia
