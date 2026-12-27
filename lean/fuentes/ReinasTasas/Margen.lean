import ReinasTasas.Llegada
import ReinasTasas.Escalas

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- El peso comparador en el espacio de los márgenes. La acción se
cancela. Sólo quedan torres, gaussianas, contacto y los dos grados. -/
def logRef (n s : ℕ) (L : Finset ℕ) : ℝ :=
    baseTorres s - Real.log (detPoisson n L / 2) / 2 -
      (3/2) * casillasDos (inc n L) (puntoEscala n L 0) +
      ∑ i : Fin 2, (Λlazos.F (i.val + 1) (Λlazos.residual n L (masaPoisson n L)) -
        Λlazos.F (i.val + 1) (Λlazos.torres s))

def cociente (n s : ℕ) (L : Finset ℕ) : ℝ :=
  masaUnos n L (puntoEscala n L 0) * Real.exp ((L.card:ℝ) - logRef n s L)

theorem identidadCorte {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
    (hz : ParcialLegal π t z)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (m : ℕ) (b ρ : ℝ) :
    cociente n (n-t) (vivas π t z) =
      terminan (filasRuta π t) z * Real.exp (-P 2 m b ρ π t z) := by
  unfold cociente
  rw [masaUnos_fisica hz hp,mul_assoc,← Real.exp_add,P,fe_pot]
  congr 2
  unfold potencialMascara logRef
  ring

/-- El punto a escala cero se obtiene en el mismo tubo del control
físico de la silla, antes de fijar los umbrales de la máscara. -/
theorem origenInterior {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r → ∃ a : ℕ, ∀ m ≥ a, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ →
        EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0) := by
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ',h⟩ := reconstruccionFisica
  obtain ⟨r,hr,h⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨N₁,hN₁⟩ := poissonMascara hM hι hγ hγ' hb
  refine ⟨r,hr,fun ρ hp hp' => ?_⟩
  obtain ⟨a,h⟩ := h ρ hp hp'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := h m hm
  refine ⟨N+N₀+N₁,?_⟩
  intro n hn h0 π t ht z hz hd
  obtain ⟨_,htn,hbₙ⟩ := hN₀ n (by omega) h0
  have hR := hN n (by omega) h0 π t ht z hz hd
  exact (hN₁ n (by omega) h0 π t (ht.trans_lt htn) (hbₙ t ht) z hz _
    (reconstruyeTC hR)).1

/-- Comparación multiplicativa local, obtenida antes de usar cualquier logaritmo de
la masa. También cubre el caso en que la masa pueda valer cero. -/
theorem anchoRelativo {x y δ : ℝ} (hδ : δ ≤ 1/2)
    (h : |x * Real.exp (-y) - 1| ≤ δ) :
    Real.exp (y-2*δ) ≤ x ∧ x ≤ Real.exp (y+2*δ) := by
  have hd := (abs_nonneg _).trans h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have he : Real.exp (-(2*δ)) ≤ 1-δ := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*δ))
      (show 0 ≤ 1-δ by linarith)
    nlinarith [mul_nonneg hd (show 0 ≤ 1-2*δ by linarith)]
  constructor
  · apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (-y))).mp
    rw [←Real.exp_add,show y-2*δ + -y = -(2*δ) by ring]
    linarith
  · apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (-y))).mp
    rw [←Real.exp_add,show y+2*δ + -y = 2*δ by ring]
    linarith [Real.add_one_le_exp (2*δ)]

theorem deAncho {x y δ D : ℝ} (hd : 0 ≤ δ) (hD : δ ≤ D)
    (h : Real.exp (y-δ) ≤ x ∧ x ≤ Real.exp (y+δ)) :
    |x * Real.exp (-y) - 1| ≤ Real.exp D * δ := by
  have hv := mul_le_mul_of_nonneg_right h.1 (Real.exp_pos (-y)).le
  have hw := mul_le_mul_of_nonneg_right h.2 (Real.exp_pos (-y)).le
  rw [← Real.exp_add,show y-δ + -y = -δ by ring] at hv
  rw [← Real.exp_add,show y+δ + -y = δ by ring] at hw
  have hu := expLineal (show |δ| ≤ D by rwa [abs_of_nonneg hd])
  rw [abs_of_nonneg hd] at hu
  have hl : δ ≤ Real.exp D * δ :=
    le_mul_of_one_le_left hd (Real.one_le_exp (hd.trans hD))
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-δ)],by linarith [(abs_le.mp hu).2]⟩

/-- El test de llegada usa únicamente la máscara y la función de masa de
márgenes uno. No supone positividad del recuento de terminaciones. -/
def MargenTres : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧
      ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z,
        ParcialLegal π (parada b n) z → totalTC (Dfis m n) π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z (masaBethe n (vivas π (parada b n) z)) (M*α) →
        |cociente n (n-parada b n) (vivas π (parada b n) z) - 1| ≤ C / (n:ℝ)^3

theorem margenIff : LlegaTres 2 ↔ MargenTres := by
  constructor
  · intro hf M hM
    obtain ⟨a,ha,h⟩ := hf M hM
    refine ⟨a,ha,fun α hα ha' b hb hb' => ?_⟩
    obtain ⟨r,hr,h⟩ := h α hα ha' b hb hb'
    obtain ⟨r',hr',h'⟩ := origenInterior hb hb'
    refine ⟨min r r',lt_min hr hr',fun ρ hρ hr'' hs => ?_⟩
    obtain ⟨m₀,hm₀⟩ := h ρ hρ (le_min_iff.mp hr'').1 hs
    obtain ⟨m₁,hm₁⟩ := h' ρ hρ (le_min_iff.mp hr'').2
    refine ⟨max m₀ m₁,fun m hm => ?_⟩
    obtain ⟨C,hC,N,hN⟩ := hm₀ m (by omega)
    obtain ⟨K,hK⟩ := hm₁ m (by omega)
    refine ⟨Real.exp C*C,by positivity,max N K,?_⟩
    intro n hn h0 π z hz hd hco hba
    have hp := hK n (by omega) h0 π (parada b n) le_rfl z hz (by linarith only [hd,hρ])
    rw [identidadCorte hz hp m b ρ,mul_div_assoc]
    have he := hN n (by omega) h0 π z hz hd hco hba
    exact deAncho (show 0 ≤ C/(n:ℝ)^3 by positivity)
      (div_le_self hC (one_le_pow₀ (by exact_mod_cast h0))) he
  · intro hf M hM
    obtain ⟨a,ha,h⟩ := hf M hM
    refine ⟨a,ha,fun α hα ha' b hb hb' => ?_⟩
    obtain ⟨r,hr,h⟩ := h α hα ha' b hb hb'
    obtain ⟨r',hr',h'⟩ := origenInterior hb hb'
    refine ⟨min r r',lt_min hr hr',fun ρ hρ hr'' hs => ?_⟩
    obtain ⟨m₀,hm₀⟩ := h ρ hρ (le_min_iff.mp hr'').1 hs
    obtain ⟨m₁,hm₁⟩ := h' ρ hρ (le_min_iff.mp hr'').2
    refine ⟨max m₀ m₁,fun m hm => ?_⟩
    obtain ⟨C,hC,N,hN⟩ := hm₀ m (by omega)
    obtain ⟨K,hK⟩ := hm₁ m (by omega)
    obtain ⟨K',hK'⟩ := exists_nat_gt (2*C)
    refine ⟨2*C,by positivity,N+K+K',?_⟩
    intro n hn h0 π z hz hd hco hba
    have hd' : totalTC (Dfis m n) π (parada b n) z < ρ := hd
    have hp := hK n (by omega) h0 π (parada b n) le_rfl z hz (by linarith only [hd',hρ])
    have he := hN n (by omega) h0 π z hz hd' hco hba
    rw [identidadCorte hz hp m b ρ] at he
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast h0
    have he' : C / (n:ℝ)^3 ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      have hu : (K':ℝ) ≤ (n:ℝ) := by exact_mod_cast (show K' ≤ n by omega)
      linarith only [hK', hu,
        le_self_pow₀ h1 (by decide : 3 ≠ 0)]
    have hv := anchoRelativo he' he
    rw [← mul_div_assoc] at hv
    exact hv

end
end ReinasTasas
