import ReinasC2Articulo.Corte
import ReinasC2Articulo.Escalar

namespace ReinasC2Articulo.Corte
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000


def costeFijo (b B : ℝ) := caja B + caja B / ((radio-1)*b^5)

theorem grande {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B) : caja B ≤ costeFijo b B := by
  have hR := sub_pos.mpr radioArticulo.1
  have := caja_pos hB
  exact le_add_of_nonneg_right (by positivity)

/-- En el resto de Cauchy el tamaño es el de la máscara, no el del tablero.
Sólo aquí se usa b n ≤ m para el factor del contorno. -/
theorem contorno {n m d : ℕ} {b B : ℝ} (hn : 0 < n) (hb : 0 < b) (hB : 0 ≤ B)
    (hm : b*(n:ℝ) ≤ m) (hd : (m:ℝ)^5 ≤ radio^d) :
    (caja B*(n:ℝ)^2/(radio-1))/radio^d ≤ costeFijo b B*(n:ℝ)^2/(n:ℝ)^5 := by
  have hR := sub_pos.mpr radioArticulo.1
  have hc := caja_pos hB
  have h₁ : (b*(n:ℝ))^5 ≤ radio^d := (pow_le_pow_left₀ (by positivity) hm _).trans hd
  calc
    _ ≤ (caja B*(n:ℝ)^2/(radio-1))/(b*(n:ℝ))^5 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
    _ = (caja B/((radio-1)*b^5))*(n:ℝ)^2/(n:ℝ)^5 := by rw [mul_pow]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity)) (by positivity)

/-- Ecuaciones scalar, budgets y arrived. El grado es exactamente
⌈5 log_R m⌉ y la constante absorbe 1/(R−1). -/
theorem llegada {n m J p : ℕ} {b B lam η Z V : ℝ}
    (hn : 0 < n) (hm : m ≤ n) (hm2 : 1 < m) (hb : 0 < b) (hm' : b*(n:ℝ) ≤ m)
    (he : 0 < η) (he' : η ≤ 1) (hB : 0 ≤ B)
    (ha : caja B*ReinasInserta.pesoOrden n J (tasa p) ≤ 1/2)
    (h : DatosSitios n m J p B lam η radio Z V) :
    Encierra Z V ((2*(4*Real.exp 1/η)+1)*costeFijo b B *
      costeLlegada 2 J n lam (tasa p) (perdida η) (decae b η)) := by
  obtain ⟨F,P,hF,hP,hZ,hg,hc,hv⟩ := datosDeSitios h
  have hC := caja_pos hB
  have hCC := grande hb hB
  have hC' := hC.trans hCC
  have hD : 0 ≤ precioPequeno n J lam (tasa p) := by
    unfold precioPequeno ReinasInserta.pesoOrden
    positivity
  obtain ⟨hr,hr',_⟩ := radioArticulo
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast hm2
  let d : ℕ := ⌈5 * Real.log m / Real.log radio⌉₊
  have hd : 0 < d :=
    Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (Real.log_pos hm1)) (Real.log_pos hr))
  have hp : (4*Real.exp 1/η)^d ≤ (4*Real.exp 1/η)*(m:ℝ)^(perdida η) ∧
      (m:ℝ)^5 ≤ radio^d := by
    have h0 := potenciasActiva (baseGrande he he') hr 2 (show 0 < m by omega)
    norm_num [d,perdida] at h0 ⊢
    exact h0
  have hi := ReinasC2Articulo.Escalar.escalar (E := fun Y => Real.log (F Y) - P Y)
    (S := univ) (B := caja B*(n:ℝ)^2) (D := 2*caja B * precioPequeno n J lam (tasa p))
    he he' hr hr' (by positivity) (by positivity) (fun Y _ => hg Y) (by
      intro Y _ hy
      have hu : Y.card ≤ n := (show Y.card ≤ m by simpa using card_le_univ Y).trans hm
      exact (caraPequena hC hu ha (aCara hn hB (hc Y (by simpa using hy)))).2) hv hd
  simp only [hF,hP,card_univ,Fintype.card_fin] at hi
  apply encierraIff.mpr
  refine ⟨hZ, hi.trans ?_⟩
  have heq : -((Real.log 2-1/2)*η)*(m:ℝ) ≤ -(decae b η)*(n:ℝ) := by
    unfold decae
    have hu := mul_le_mul_of_nonneg_left hm'
      (mul_nonneg (show 0 ≤ Real.log 2-1/2 by linarith [Real.log_two_gt_d9]) he.le)
    linarith only [hu]
  refine le_trans ?_ (presupuestoComun (K:=2) (decae_pos hb he) hC' (by positivity) hn)
  refine add_le_add ?_ (contorno hn hb hB hm' hp.2)
  apply mul_le_mul (hp.1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (show (m:ℝ) ≤ n by exact_mod_cast hm)
      (perdidaNN he he')) (by positivity))) _ (by positivity) (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hCC]) hD)
    (mul_le_mul (mul_le_mul_of_nonneg_right hCC (by positivity))
      (Real.exp_le_exp.mpr heq) (by positivity) (by positivity))

/-- En este enunciado M es la difusión y m es el índice de partición del proceso.
La máscara discreta de llegada tiene n − parada b n filas. -/
def SitiosJ (J p m : ℕ) (b ρ α lam η M : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z,
      ParcialLegal π (parada b n) z →
      (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
      Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
      DatosSitios n (n-parada b n) J p B lam η radio (terminan (filasRuta π (parada b n)) z)
        (ReinasTasas.P J m b ρ π (parada b n) z)

theorem fisica {J p m : ℕ} {b ρ α lam η M fuera : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (he : 0 < η) (he' : η ≤ 1)
    (hj : Suficiente 2 J lam (tasa p) fuera (perdida η))
    (h : SitiosJ J p m b ρ α lam η M) :
    ∃ C : ℝ, 0 ≤ C ∧ LlegadaFisica Λlazos J m b ρ α M
      (fun n => C * costeLlegada 2 J n lam (tasa p) (perdida η) (decae b η)) := by
  obtain ⟨B,hB,N,hN⟩ := h
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb1
  obtain ⟨K,hK⟩ := exists_nat_gt (2*caja B)
  obtain ⟨L,hL⟩ := exists_nat_gt (1/b)
  have hC := caja_pos hB
  have hC' := hC.trans (grande hb hB)
  refine ⟨(2*(4*Real.exp 1/η)+1)*costeFijo b B,by positivity,N+N₀+K+L,?_⟩
  intro n hn hp π z hz hd hc ha
  have hu : b*(n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) :=
    (hN₀ n (by omega) hp).2.2 (parada b n) le_rfl
  have hm : 1 < n - parada b n := by
    have ht : 1/b < (n:ℝ) := hL.trans_le (by exact_mod_cast (show L ≤ n by omega))
    have hmn := ((div_lt_iff₀ hb).mp ht).trans_le (le_of_eq_of_le (mul_comm _ _) hu)
    exact_mod_cast hmn
  have hsmall : caja B * ReinasInserta.pesoOrden n J (tasa p) ≤ 1/2 := by
    have hσ := perdidaNN he he'
    have hv := hj.2.2.2.1
    norm_num at hv
    have hKn : 2*caja B ≤ n := hK.le.trans (by exact_mod_cast (show K ≤ n by omega))
    unfold ReinasInserta.pesoOrden
    refine (mul_le_mul_of_nonneg_left (bajaPotencia n 1 hp ?_) hC).trans ?_
    · push_cast; linarith only [hv,hσ]
    rw [pow_one, ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [hKn]
  exact llegada hp (Nat.sub_le n (parada b n)) hm hb hu he he' hB hsmall
    (hN n (by omega) hp π z hz hd hc ha)

def Entradas : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (α lam η : ℝ) (p q : ℕ),
    0 < α ∧ α ≤ 1/2 ∧ 0 < lam ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ J, Suficiente 2 J lam (tasa p) (tasa q) (perdida η) →
    ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ m₀ : ℕ, ∃ m ≥ m₀,
      ExteriorJ J q m (α/8) ρ ∧ SitiosJ J p m (α/8) ρ α lam η M

theorem transferencia (h : Entradas) : T := by
  apply deUnCorte
  intro M hM
  obtain ⟨α,lam,η,p,q,ha,ha',hl,he,he',h⟩ := h M hM
  refine ⟨α,lam,η,p,q,ha,ha',hl,he,?_⟩
  intro J hJ r hr
  obtain ⟨ρ,hρ,hρ',h⟩ := h J hJ r hr
  refine ⟨ρ,hρ,hρ',?_⟩
  intro m₀
  obtain ⟨m,hm,hx,hi⟩ := h m₀
  exact ⟨m,hm,hx,fisica (by positivity) (by linarith) he he' hJ hi⟩

end
end ReinasC2Articulo.Corte
