import ReinasPuente.Tramo

/-!
# Salida en una máscara

La única hipótesis de conteo se enuncia para un padre legal con perfil interior,
sin hacer referencia al corte de la trayectoria, a su desviación o a los lazos.
El fondo factorial se controla con el límite de Stirling ya demostrado.
-/

namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000

def Estatica : Prop :=
  ∀ C c γ b : ℝ, 0 < C → 0 < c → 0 < γ → γ ≤ 1 → 0 < b → b < 1 →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t < n → b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) →
        ∀ z, ParcialLegal π t z → ∀ q, ReinasTrayecto.Perfil π t z q C c γ →
          terminan (filasRuta π t) z ≤ Real.exp (accion π t z + A*(n:ℝ)^(2/3:ℝ))

/-- Basta una cota inferior, y la misma vale para todas las alturas hasta el corte. -/
theorem sueloTorres {b : ℝ} (hb : 0 < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ t : ℕ, b*(n:ℝ) ≤ ((n-t:ℕ):ℝ) → -L ≤ baseTorres (n-t) := by
  obtain ⟨a,ha⟩ := constanteStirling
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually (Ioi_mem_nhds (by linarith : a-1<a)))
  refine ⟨|a-1| + 1/b, by positivity, N, ?_⟩
  intro n hn hp t ht
  have hl : a-1 < baseTorres n - Real.log n / 2 := hN n hn
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hp)
  have hh := (abs_le.mp (torreAcotada hb hp (Nat.sub_le n t) ht)).1
  linarith only [hl,hlog,hh,neg_le_abs (a-1)]

/-- Incorpora el cambio de acción a potencial, incluso cuando no hay terminaciones. -/
theorem salida (h : Estatica) : LeySalidaFis Λlazos := by
  intro J b hb hb1
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ1,hI⟩ :=
    interiorFisico Λlazos reconstruccionFisica cotaLazos
  obtain ⟨U,ρ₀,hρ₀,hI⟩ := hI J b hb hb1
  obtain ⟨A,hA,N,hN⟩ := h M ι γ b hM hι hγ hγ1 hb hb1
  obtain ⟨L,hL,N₁,hL'⟩ := sueloTorres hb
  obtain ⟨N₂,h₂⟩ := corte hb hb1
  have hg : 0 < pleno ι γ := by unfold pleno; positivity
  obtain ⟨N₃,h₃⟩ := umbral (div_pos hM hb) hg
  let P := recargo J (M/b) (pleno ι γ) U
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₀,hm⟩ := hI ρ hρ hρ'
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨N₄,h₄⟩ := hm m hm'
  refine ⟨A+L+|P|,by positivity,N+N₁+N₂+N₃+N₄,?_⟩
  intro n hn hp π t ht z hz _ hδ
  obtain ⟨_,hs,hb'⟩ := h₂ n (by omega) hp
  obtain ⟨hR,hF⟩ := h₄ n (by omega) hp π t ht z hz hδ
  have hq := ReinasDiscrepancia.reconstruyeTC hR
  have hd := extremo hM hb hι hγ hγ1 (h₃ n (by omega)) (ht.trans_lt hs) hz (hb' t ht) hq hF
  apply (hN n (by omega) hp π t (ht.trans_lt hs) (hb' t ht) z hz _ hq).trans
  apply Real.exp_le_exp.mpr
  have hl := hL' n (by omega) hp t (hb' t ht)
  have hr := (abs_le.mp hd).1
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have ha : 0 ≤ (L+|P|)*(n:ℝ)^(2/3:ℝ) := by positivity
  unfold P at *
  linarith only [hr,hl,hlog,ha,hA,le_abs_self (recargo J (M/b) (pleno ι γ) U)]

end
end ReinasTramo
