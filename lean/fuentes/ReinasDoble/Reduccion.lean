import ReinasDoble.Cubo
import ReinasDoble.Inversa
import ReinasMetas

namespace ReinasDoble.Reduccion
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasDoble.Inversa
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


/-- El mismo núcleo continuo controla la tabla física y la segunda respuesta.
El cambio de núcleo cuesta orden 1/n después de sumar todos los contactos. -/
theorem simplifica :
    ∃ (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio), nucleoFisicoJ P N ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        |cuboSegundoV (corta nucleoV.J 1 n) - cuboSegundoV (muestraJ N.J n)| ≤ C/n := by
  obtain ⟨P,N,a,D,hN,_,hd,h⟩ := nucleoMuestreadoV
  obtain ⟨B,hb,hB⟩ := controlNucleoV.2
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  obtain ⟨A,ha,hA⟩ := precioDiferencia hN
  refine ⟨P,N,hN,Cubo.precio (X:=corta nucleoV.J 1) (Y:=muestraJ N.J)
    (Cubo.amplifica (A:=T+B) (B:=B+D+A) (by positivity) (by positivity) ?_)⟩
  filter_upwards [h,hB,hT,hA,eventually_ge_atTop 1] with n hn he ht' hₐ h₀
  refine ⟨cotaCorta (by omega) hb ht' he,fun i j => ?_⟩
  have h' := abs_sub ((restoGram n - cortaPerfilV P N.J n) i j)
    ((restoGram n - corta nucleoV.J 1 n) i j)
  rw [Matrix.sub_apply,Matrix.sub_apply,sub_sub_sub_cancel_left] at h'
  have ht₀ := h'.trans (add_le_add (hn.2 i j) (he i j))
  have ha' := hₐ i j
  rw [Matrix.sub_apply] at ha'
  rw [Matrix.sub_apply, ← sub_add_sub_cancel (corta nucleoV.J 1 n i j)
    (cortaPerfilV P N.J n i j) (muestraJ N.J n i j)]
  refine (abs_add_le _ _).trans ((add_le_add ht₀ ha').trans ?_)
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le p
  have u : (n:ℝ)^2 ≤ (n:ℝ)^3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) p
  rw [← add_mul,one_div,inv_pow,← div_eq_mul_inv,add_comm D B,add_div (B+D) A]
  exact add_le_add (div_le_div_of_nonneg_left (add_nonneg hb hd) (by positivity) u) le_rfl

def segundaBase (n : ℕ) := cuboSegundoV (muestraJ simplifica.choose_spec.choose.J n)

theorem restoSegunda :
    Tendsto (fun n : ℕ => cuboSegundoV (corta nucleoV.J 1 n) - segundaBase n)
      atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := simplifica.choose_spec.choose_spec.2
  have h0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs]
  exact hn

def limpia (n : ℕ) :=
  (n:ℝ)*mediaBase perfilIntegradoC nucleoIntegradoC.J n +
  variacion perfilIntegradoC nucleoIntegradoC.J n + segundaBase n

def doble (n : ℕ) := dobleLineal n + (2*segundaBase n - segundaBase (2*n))

theorem identidad (n : ℕ) : doble n = 2*limpia n - limpia (2*n) := by
  simp only [limpia,dobleLineal,doble,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem resto :
    Tendsto (fun n : ℕ => ReinasMetas.F n - limpia n) atTop (𝓝 0) := by
  have h := (restoLineal fisicoIntegradoC).add restoSegunda
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold ReinasMetas.F juntaExterior limpia
  ring

theorem restoDoble :
    Tendsto (fun n : ℕ => diferenciaDoble n - doble n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have h := (resto.const_mul 2).sub (resto.comp hd)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [identidad]
  simp only [Function.comp_apply,diferenciaDoble]
  ring

theorem mismaMeta {f g : ℕ → ℝ} {b : ℝ}
    (h : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 b) ↔ Tendsto g atTop (𝓝 b) := by
  constructor
  · intro hf
    have t := hf.sub h
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards with n
    ring
  · intro hg
    have t := hg.add h
    rw [add_zero] at t
    apply t.congr'
    filter_upwards with n
    ring

/-- Equivalencia por una sola duplicación, dado el primer orden del artículo 5. -/
theorem conCanonico (hf : FilaCuarta 3) (hl : LlegaTres 2) {x : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ) * residuoLog Q predictorCanonico n) atTop (𝓝 x))
    (b : ℝ) :
    ConcluyeDos predictorFis x (b+corrDos) ↔ Tendsto doble atTop (𝓝 b) :=
  (desdeCanonico hf hl h b).trans (mismaMeta restoDoble)

/-- En la vía sin primer orden importado se conservan los dos tamaños y la
uniformidad sobre los múltiplos vecinos que exige Defecto. -/
theorem sinCanonico (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b, Empalme.Defecto limpia b := by
  rw [metaSinPendiente hf hl]
  apply exists_congr
  intro b
  rw [Empalme.defectoIff,Empalme.defectoIff]
  apply exists_congr
  intro a
  apply mismaMeta
  apply resto.congr'
  filter_upwards with n
  change ReinasMetas.F n - limpia n = (ReinasMetas.F n - n*a) - (limpia n - n*a)
  ring

end
end ReinasDoble.Reduccion
