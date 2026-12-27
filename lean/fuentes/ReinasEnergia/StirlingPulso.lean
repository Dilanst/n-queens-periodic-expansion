import ReinasEnergia.StirlingDeriva

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasExistencia ReinasAnaliticas Set Filter Topology
noncomputable section
set_option maxHeartbeats 1100000


/-- P tiene media cero. U es su primitiva con extremos nulos. -/
structure Pulsacion where
  P : ℝ → ℝ
  U : ℝ → ℝ
  B : ℝ
  pos : 0 ≤ B
  tope : ∀ t ∈ Icc (0:ℝ) 1, |P t| ≤ B
  der : Deriva 0 1 U P
  iz : U 0 = 0
  de : U 1 = 0

def pulsoCero : Pulsacion where
  P := fun t => 1/2 - t
  U := fun t => (t - t*t)/2
  B := 1
  pos := zero_le_one
  tope := by
    intro t ht
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2]
  der := by
    intro t _
    have e : Pend 0 1 (fun t => t) t 1 := by simpa using recta 0 1 t 0
    have h := (e.resta (producto e e)).por producto (1/2)
    dsimp only
    rw [show 1/2-t = 1/2*(1 - (1*t + t*1)) by ring]
    simpa only [div_eq_mul_inv,one_mul,mul_comm (2:ℝ)⁻¹] using h
  iz := by norm_num
  de := by norm_num

theorem topePrimitiva (r : Pulsacion) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |r.U t| ≤ r.B := by
  have h := lipDer r.der r.tope 0 (left_mem_Icc.mpr zero_le_one) t ht
  rw [r.iz, sub_zero, sub_zero,abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_of_le_one_right r.pos ht.2)

theorem haySegundo (r : Pulsacion) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ Deriva 0 1 F r.U :=
  primitiva zero_le_one r.pos (lipDer r.der r.tope)

def segPulso (r : Pulsacion) := Classical.choose (haySegundo r)
def mediaPulso (r : Pulsacion) := segPulso r 1

theorem datoPulso (r : Pulsacion) : segPulso r 0 = 0 ∧ Deriva 0 1 (segPulso r) r.U :=
  Classical.choose_spec (haySegundo r)

theorem valorPulso (r : Pulsacion) : Integral r.U (mediaPulso r) :=
  ⟨segPulso r,(datoPulso r).2,by rw [(datoPulso r).1, sub_zero]; rfl⟩

/-- P_{j+1} = (j+1)(U_j - ∫U_j), sobre un único intervalo fijo. -/
def subePulso (j : ℕ) (r : Pulsacion) : Pulsacion where
  P := fun t => ((j:ℝ)+1) * (r.U t - mediaPulso r)
  U := fun t => ((j:ℝ)+1) * (segPulso r t - mediaPulso r * t)
  B := ((j:ℝ)+1) * (2 * r.B)
  pos := mul_nonneg (by positivity) (mul_nonneg (by norm_num) r.pos)
  tope := by
    intro t ht
    rw [abs_mul, abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [two_mul]
    exact (abs_sub _ _).trans
      (add_le_add (topePrimitiva r t ht) (intCota (valorPulso r) (topePrimitiva r)))
  der := by
    have he : Deriva 0 1 (fun t => t) (fun _ => 1) := by
      intro t _
      simpa using recta 0 1 t 0
    simpa only [mul_one] using ((datoPulso r).2.resta
      (he.por producto (mediaPulso r))).por producto (j+1)
  iz := by simp [(datoPulso r).1]
  de := by simp [mediaPulso]

def pulsos : ℕ → Pulsacion
  | 0 => pulsoCero
  | j+1 => subePulso j (pulsos j)

def coefStirling : ℕ → ℝ
  | 0 => 0
  | j+1 => mediaPulso (pulsos j)

def masaStirling (j n : ℕ) : ℝ :=
  restoInicial n - parcial (fun k _ => coefStirling k) j n

theorem pasoMasa (j n : ℕ) :
    masaStirling (j+1) n =
      masaStirling j n - mediaPulso (pulsos j) / (n:ℝ)^(j+1) := by
  unfold masaStirling parcial
  rw [Finset.sum_range_succ, sub_add_eq_sub_sub]
  rfl

/-- Identidad de integración por partes. El término en los extremos subsiste
si y sólo si se centra la primitiva por una constante no nula. -/
theorem pasoPulso {n : ℕ} (hn : 0 < n) (j : ℕ) (r : Pulsacion) (a z : ℝ)
    (hf : Integral (fun t => r.P t * (((n:ℝ)+t)⁻¹)^(j+1)) z) :
    Integral (fun t => ((j:ℝ)+1)*(r.U t - a)*(((n:ℝ)+t)⁻¹)^(j+1+1))
      (z - (a / (n:ℝ)^(j+1) - a / ((n+1:ℕ):ℝ)^(j+1))) := by
  obtain ⟨F,hF,rfl⟩ := hf
  refine ⟨fun t => F t - (r.U t - a)*(((n:ℝ)+t)⁻¹)^(j+1),?_,?_⟩
  · intro t ht
    have hz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h := (hF t ht).resta
      (producto ((r.der t ht).resta (fija 0 1 a t)) (pendientePotencia hz (j+1) t ht))
    dsimp only at h ⊢
    convert h using 1
    push_cast
    ring
  · dsimp only
    rw [r.iz,r.de,add_zero]
    push_cast
    simp only [div_eq_mul_inv, ← inv_pow]
    ring

theorem diferenciasPulso (j : ℕ) {n : ℕ} (hn : 0 < n) :
    Integral (fun t => (pulsos j).P t * (((n:ℝ)+t)⁻¹)^(j+1))
      (masaStirling j n - masaStirling j (n+1)) := by
  induction j with
  | zero =>
    simpa [masaStirling, parcial, pulsos, pulsoCero] using diferenciaInicial hn
  | succ j ih =>
    rw [pasoMasa, pasoMasa j (n+1), sub_sub_sub_comm]
    exact pasoPulso hn j (pulsos j) (mediaPulso (pulsos j)) _ ih

end
end ReinasEnergia
