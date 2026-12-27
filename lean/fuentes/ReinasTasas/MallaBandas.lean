import ReinasTasas.MallaFilas
namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}


def EnBanda (u : ℕ → ℝ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ m ≥ n, m ≤ 2*n → (n:ℝ) * |u m - u n| ≤ C

def EnCola (u : ℕ → ℝ) (ε : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ m ≥ n, |u m - u n| ≤ ε

def MallaBandas : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
    EnBanda estaticaUno ε N ∧ EnCola estaticaDos ε N

variable {u : ℕ → ℝ} {N : ℕ} {C : ℝ}

/-- El coste de prolongar el control desde [n,2n] a [n,∞)
es como máximo dos. La prueba dobla el extremo inferior y hace
inducción sobre la distancia entre los tamaños. -/
theorem prolongaBanda (hN : 0 < N) (hC : 0 ≤ C) (hb : EnBanda u C N) :
    ∀ n ≥ N, ∀ m ≥ n, (n:ℝ)*|u m-u n| ≤ 2*C := by
  have paso (d : ℕ) : ∀ n ≥ N, ∀ m ≥ n, m-n ≤ d → (n:ℝ)*|u m-u n| ≤ 2*C := by
    induction d with
    | zero =>
      intro n hn m hm hd
      rw [show m = n by omega,sub_self,abs_zero,mul_zero]
      positivity
    | succ d ih =>
      intro n hn m hm hd
      by_cases h : m ≤ 2*n
      · exact (hb n hn m hm h).trans (by linarith only [hC])
      have h₁ := hb n hn (2*n) (by omega) le_rfl
      have h₂ := ih (2*n) (by omega) m (by omega) (by omega)
      push_cast at h₂
      have he : |u m-u n| ≤ |u m-u (2*n)| + |u (2*n)-u n| := by
        simpa only [Real.dist_eq] using dist_triangle (u m) (u (2*n)) (u n)
      have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)
      linarith only [h₁,h₂,hh]
  exact fun n hn m hm => paso (m-n) n hn m hm le_rfl

theorem colaDeBanda (hN : 0 < N) (hC : 0 ≤ C) (hb : EnBanda u C N)
    {ε : ℝ} (he : 0 < ε) : ∃ M, EnCola u ε M := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C/ε)
  refine ⟨max N M,?_⟩
  intro n hn m hm
  have hp : 0 < (n:ℝ) := by exact_mod_cast hN.trans_le (le_of_max_le_left hn)
  have h : 2*C/ε < (n:ℝ) := hM.trans_le (Nat.cast_le.mpr (le_of_max_le_right hn))
  apply le_of_mul_le_mul_left _ hp
  exact (prolongaBanda hN hC hb n (le_of_max_le_left hn) m hm).trans ((div_lt_iff₀ he).mp h).le

theorem limitePorCola (hc : ∀ ε : ℝ, 0 < ε → ∃ N, EnCola u ε N) :
    ∃ d : ℝ, Tendsto u atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
  refine ⟨N,fun m hm => ?_⟩
  rw [Real.dist_eq]
  exact (hN N le_rfl m hm).trans_lt (half_lt_self hε)

theorem precioBanda (hN : 0 < N) (hC : 0 ≤ C) (hb : EnBanda u C N)
    {d : ℝ} (hd : Tendsto u atTop (𝓝 d)) :
    ∀ n ≥ N, |(n:ℝ)*(u n-d)| ≤ 2*C := by
  intro n hn
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_sub_comm]
  have ht : Tendsto (fun m => (n:ℝ)*|u m - u n|) atTop (𝓝 ((n:ℝ)*|d-u n|)) :=
    tendsto_const_nhds.mul (hd.sub_const (u n)).abs
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  exact prolongaBanda hN hC hb n hn m hm

theorem bandaPlanoIff :
    (∃ d : ℝ, Plano u d) ↔ ∀ ε : ℝ, 0 < ε → ∃ N, 0 < N ∧ EnBanda u ε N := by
  constructor
  · rintro ⟨d,hd⟩ ε hε
    obtain ⟨N,hN⟩ := hd (ε/2) (half_pos hε)
    refine ⟨max 1 N,by omega,?_⟩
    intro n hn m hm _
    have h₁ := hN n (by omega) (by omega)
    have h₂ := hN m (by omega) (by omega)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at h₁
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at h₂
    have h₃ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (n:ℝ) ≤ m)
      (abs_nonneg (u m - d))).trans h₂
    have h₄ : |u m - u n| ≤ |u m - d| + |u n - d| := by
      rw [abs_sub_comm (u n) d]
      simpa only [Real.dist_eq] using dist_triangle (u m) d (u n)
    have h := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h₁,h₃,h]
  · intro h
    obtain ⟨N,hN,hb⟩ := h 1 zero_lt_one
    obtain ⟨d,hd⟩ := limitePorCola (u:=u) (fun _ hε =>
      colaDeBanda hN zero_le_one hb hε)
    refine ⟨d,?_⟩
    intro ε hε
    obtain ⟨M,hM,hm⟩ := h (ε/2) (half_pos hε)
    refine ⟨M,fun n hn _ => ?_⟩
    exact (precioBanda hM (half_pos hε).le hm hd n hn).trans_eq (by ring)

/-- Se conservan las cancelaciones entre el promedio por casillas,
la diagonal y el determinante. Sólo la primera fila necesita tasa. -/
theorem mallaBandasIff : LeyFilasEstacionarias ↔ MallaBandas := by
  rw [mallaFijaIff]
  constructor
  · rintro ⟨a,b,ha,hb⟩ ε hε
    obtain ⟨N,hN,hn⟩ := (bandaPlanoIff (u:=estaticaUno)).mp ⟨a,ha⟩ ε hε
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq ε hε
    refine ⟨max N M, hN.trans_le (le_max_left _ _),?_,?_⟩
    · exact fun n h => hn n (le_of_max_le_left h)
    · intro n h m hm
      rw [← Real.dist_eq]
      exact (hM m (by omega) n (by omega)).le
  · intro h
    obtain ⟨a,ha⟩ := (bandaPlanoIff (u:=estaticaUno)).mpr (by
      intro ε hε
      obtain ⟨N,hN,hb,_⟩ := h ε hε
      exact ⟨N,hN,hb⟩)
    obtain ⟨b,hb⟩ := limitePorCola (u:=estaticaDos) (by
      intro ε hε
      obtain ⟨N,_,_,hg⟩ := h ε hε
      exact ⟨N,hg⟩)
    exact ⟨a,b,ha,hb⟩

/-- Un test suficiente con las dos comparaciones restringidas a
[n,2n]. Para la segunda fila basta una sola constante independiente
de la precisión exigida en la primera. -/
theorem bastaBandaDoble
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ N, 0 < N ∧ EnBanda estaticaUno ε N)
    (h₂ : ∃ C : ℝ, 0 ≤ C ∧ ∃ N, 0 < N ∧ EnBanda estaticaDos C N) :
    LeyFilasEstacionarias := by
  obtain ⟨a,ha⟩ := bandaPlanoIff.mpr h₁
  obtain ⟨C,hC,N,hN,hb⟩ := h₂
  obtain ⟨b,hd⟩ := limitePorCola (u:=estaticaDos) (fun _ hε => colaDeBanda hN hC hb hε)
  exact mallaFijaIff.mpr ⟨a,b,ha,hd⟩

end
end ReinasTasas

