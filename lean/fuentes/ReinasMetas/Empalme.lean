import ReinasMetas.MallaPerfil
import ReinasTasas.MallaBandas

namespace ReinasMetas.Empalme
open Filter Topology ReinasTasas ReinasPaso ReinasTramo ReinasPuente ReinasFila ReinasFila.Fisico ReinasConjunto ReinasExistencia
noncomputable section
set_option maxHeartbeats 1600000

/-- Límite uniforme al juntar i y j bloques iguales con j igual a i o a i+1. No se ha elegido una pendiente. -/
def Defecto (F : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i ≥ 1, ∀ j ≥ i, j ≤ i+1 →
    |F (i*n) + F (j*n) - F (i*n+j*n) - b| ≤ ε

theorem multiplos {f : ℕ → ℝ} {N : ℕ} {ε : ℝ} (_he : 0 ≤ ε)
    (h : ∀ n ≥ N, ∀ i ≥ 1, ∀ j ≥ i, j ≤ i+1 →
      |f (i*n) + f (j*n) - f (i*n+j*n)| ≤ ε)
    {n : ℕ} (hn : N ≤ n) (k : ℕ) (hk : 0 < k) :
    |f (k*n) - (k:ℝ)*f n| ≤ ((k:ℝ)-1)*ε := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      simp
    let i := k / 2
    let j := k - i
    have hi : 1 ≤ i := by unfold i; omega
    have hj : i ≤ j := by unfold j i; omega
    have hs : j ≤ i+1 := by unfold j i; omega
    have eq : k = i+j := by unfold j i; omega
    have c := h n hn i hi j hj hs
    have p := ih i (by omega) hi
    have q := ih j (by omega) (by omega)
    rw [eq,Nat.add_mul,Nat.cast_add]
    let X := f (i*n) - i*f n
    let Y := f (j*n) - j*f n
    let Z := f (i*n) + f (j*n) - f (i*n+j*n)
    have e : |X + Y - Z| ≤ ((i:ℝ)-1)*ε + ((j:ℝ)-1)*ε + ε :=
      (abs_sub _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add p q)) c)
    rw [show f (i*n+j*n) - ((i:ℝ)+j)*f n = X + Y - Z by unfold X Y Z; ring]
    exact e.trans_eq (by ring)

/-- El múltiplo común evita estimar una diferencia de derivadas. -/
theorem compara {f : ℕ → ℝ} {N : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n ≥ N, ∀ i ≥ 1, ∀ j ≥ i, j ≤ i+1 →
      |f (i*n) + f (j*n) - f (i*n+j*n)| ≤ ε)
    {n m : ℕ} (hn : N ≤ n) (hp : 0 < n) (hm : n ≤ m) :
    (n:ℝ)*|f m/m - f n/n| ≤ 2*ε := by
  have h1 : |f (m*n) - m*f n| ≤ (m:ℝ)*ε :=
    (multiplos he h hn m (hp.trans_le hm)).trans (mul_le_mul_of_nonneg_right (by linarith) he)
  have h2 : |f (n*m) - n*f m| ≤ (n:ℝ)*ε :=
    (multiplos he h (hn.trans hm) n hp).trans (mul_le_mul_of_nonneg_right (by linarith) he)
  rw [Nat.mul_comm n m] at h2
  have ht : |(n:ℝ)*f m - m*f n| ≤ m*ε + n*ε := by
    calc
      _ = |(f (m*n) - m*f n) - (f (m*n) - n*f m)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h2)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hp.trans_le hm
  have eq : (n:ℝ)*(f m/m - f n/n) = (n*f m - m*f n)/m := by
    field_simp
    ring
  have hh := congrArg (fun t : ℝ => |t|) eq
  simp only [abs_mul,abs_div,abs_of_pos hn',abs_of_pos hm'] at hh
  rw [hh,div_le_iff₀ hm']
  linarith only [ht,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (n:ℝ) ≤ m) he]

theorem defectoIff (F : ℕ → ℝ) (b : ℝ) :
    Defecto F b ↔ ∃ a : ℝ, Tendsto (fun n : ℕ => F n - n*a) atTop (𝓝 b) := by
  constructor
  · intro hd
    let f := fun n => F n - b
    have ha : ∃ a : ℝ, Plano (fun n : ℕ => f n/n) a := by
      apply bandaPlanoIff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := hd (ε/2) (half_pos hε)
      have hh : ∀ n ≥ N, ∀ i ≥ 1, ∀ j ≥ i, j ≤ i+1 →
      |f (i*n) + f (j*n) - f (i*n+j*n)| ≤ ε/2 := by
        intro n hn i hi j hj hs
        have v := hN n hn i hi j hj hs
        unfold f
        rw [show F (i*n) - b + (F (j*n) - b) - (F (i*n+j*n) - b) = F (i*n) + F (j*n) - F (i*n+j*n) - b by ring]
        exact v
      refine ⟨N+1,by omega,?_⟩
      intro n hn m hm _
      exact (compara (half_pos hε).le hh (show N ≤ n by omega) (by omega) hm).trans_eq (by ring)
    obtain ⟨a,ha⟩ := ha
    have t := (limitePlano ha).add_const b
    rw [zero_add] at t
    refine ⟨a,t.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    change (n:ℝ)*((F n-b)/n-a) + b = F n - n*a
    field_simp
    ring
  · rintro ⟨a,ha⟩ ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ha (ε/3) (by positivity))
    refine ⟨N,?_⟩
    intro n hn i hi j hj _
    have p : N ≤ i*n := hn.trans (Nat.le_mul_of_pos_left n hi)
    have q : N ≤ j*n := hn.trans (Nat.le_mul_of_pos_left n (hi.trans hj))
    have h1 := hN (i*n) p
    have h2 := hN (j*n) q
    have h3 := hN (i*n+j*n) (by omega)
    simp only [Real.dist_eq, Nat.cast_add, abs_lt] at h1 h2 h3
    rw [abs_le]
    constructor <;> linarith

theorem empalmeIff (b : ℝ) :
    Defecto (Malla.juntaExterior 0) b ↔ ∃ a, Tendsto (Malla.juntaExterior a) atTop (𝓝 b) := by
  rw [defectoIff]
  refine exists_congr fun a => ?_
  rw [show (fun n : ℕ => Malla.juntaExterior 0 n - n*a) = Malla.juntaExterior a by
    funext n; unfold Malla.juntaExterior; ring]

end
end ReinasMetas.Empalme

