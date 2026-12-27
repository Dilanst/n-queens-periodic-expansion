import ReinasPuente.Neto
import ReinasGanancia.Orden
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

theorem sumaNeta (K n : ℕ) (hp : 0 < n) :
    raizFis 0 n + parcial neto K n = raizFis K n := by
  induction K with
  | zero => simp [parcial]
  | succ k ih =>
    have he : parcial neto (k+1) n = parcial neto k n +
        (sumaFis (k+1) n - torresB (k+1) n) := by
      unfold parcial
      rw [sum_range_succ]
      simp only [neto,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)^(k+1) ≠ 0)]
    rw [he,← add_assoc,ih]
    unfold raizFis inicial
    rw [sum_range_succ _ (k+1),add_assoc]

/-- Se paga sólo el resto de la raíz entre J y K. Ninguna expansión de
malla aparece en esta prueba y el índice K se fija antes de hacer crecer n. -/
theorem localNeto (ht : Trayectorias) : ReinasExistencia.Local (raizFis 0) neto := by
  obtain ⟨a,ρ,m,h⟩ := ht
  let D := motorReal a ρ m
  intro K hK
  obtain ⟨J,C,A,c,b,N,hJ,hC,hA,hc,hb,hN⟩ := h K hK
  obtain ⟨L,P,hL,hP⟩ := colaFis hJ
  obtain ⟨Q₀,hQ⟩ := exists_nat_gt (2*C)
  refine ⟨4*C+L,A,c,b,N+P+Q₀,by positivity,hA,hc,hb,?_⟩
  intro n hn hp
  obtain ⟨hav,hpath⟩ := hN n (by omega) hp
  obtain ⟨i,hi,hi',hr⟩ := OrdenSeleccion (D J n) hav
  obtain ⟨_,hs,hw,hg,hm⟩ := hpath i hi hi'
  let r := (D J n).ruta i
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hp
  have hsmall : C / (n:ℝ)^(K+1) ≤ 1/2 := by
    have l : (n:ℝ) ≤ (n:ℝ)^(K+1) := by simpa using
      (pow_le_pow_right₀ h₁ (show 1 ≤ K+1 by omega))
    have e : (Q₀:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show Q₀ ≤ n by omega)
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^(K+1))]
    linarith
  let X := C / (n:ℝ)^(K+1) * (n:ℝ)^3
  have e : X/(n:ℝ)^3 = C/(n:ℝ)^(K+1) := mul_div_cancel_right₀ _ (by positivity)
  have e' : X/(n:ℝ)^4 = C/(n:ℝ)^(K+2) := by
    rw [show K+2 = K+1+1 by rfl,pow_succ]
    unfold X
    field_simp
    ring
  have ctl := ReinasPaso.controlDos (r:=r) (C:=X) (by unfold X; positivity) hs
    (e.le.trans hsmall) (by rw [e']; exact hw) (by rw [e]; exact hg) hr hm
  have le : 4*X/(n:ℝ)^3 ≤ (4*C+L)/(n:ℝ)^(K+1) := by
    rw [mul_div_assoc,e,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hL) (by positivity)
  refine ⟨r,⟨?_,?_,hr,hm⟩,?_⟩
  · intro t ht j hj
    exact (ctl.filas t ht j hj).trans (div_le_div_of_nonneg_right le (by positivity))
  · intro j hj hx
    exact (ctl.buenas j hj hx).trans le
  · have ep : r.p = raizFis J n := ((D J n).raiz i hi).trans
      (origenFisico Λlazos (m J) J n hp interfazLazos costeUniversalLazos)
    rw [ep,sub_sub,sumaNeta K n hp]
    exact (hP n (by omega) hp).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))

theorem transfiereK (h : Trayectorias) :
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧
      ∀ K : ℕ, 1 ≤ K → ErrorO (K+1) (fun n => Real.log (Q n) - raizFis K n) := by
  obtain ⟨hq,ht⟩ := ReinasExistencia.transferencia _ _ (localNeto h)
  refine ⟨hq,?_⟩
  intro K hk
  obtain ⟨C,N,hC,hN⟩ := ht K hk
  refine ⟨C,N,hC,?_⟩
  intro n hn hp
  have ha := hN n hn hp
  change |Real.log (Q n) - raizFis 0 n - parcial neto K n| ≤ _ at ha
  rw [sub_sub,sumaNeta K n hp] at ha
  exact ha

end
end ReinasPuente
