import ReinasEmpareja.Recorte

namespace ReinasEmpareja.Larga
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {κ : Type} {q η : ℝ} {s m : ℕ} {A : Finset κ}
  {Z : Finset κ → ℝ}

/-- Se descartan sólo los soportes de tamaño al menos ηm. -/
def prefijo (η : ℝ) (m : ℕ) (Z : Finset κ → ℝ) (V : Finset κ) :=
  ∑ T ∈ V.powerset, if η*m ≤ (T.card:ℝ) then 0 else diferenciaActiva Z T

theorem extrae (Z : Finset κ → ℝ) (η : ℝ) (m : ℕ) (T : Finset κ) :
    diferenciaActiva (fun V => Z V - prefijo η m Z V) T =
      if η*m ≤ (T.card:ℝ) then diferenciaActiva Z T else 0 := by
  refine extraeZeta _ (fun U => if η*m ≤ (U.card:ℝ) then diferenciaActiva Z U else 0) ?_ T
  intro V
  unfold prefijo
  conv_lhs => lhs; rw [← invierteActiva Z V]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases e : η*m ≤ (U.card:ℝ) <;> simp [e]

theorem cola (D : κ → κ → Prop) (hq : 0 ≤ q) (η : ℝ) (m : ℕ)
    (hp : ∀ T ⊆ A, |diferenciaActiva Z T| ≤
      q^T.card * |diferenciaActiva (Oblicuas.legal D) T|) :
    normaSitios A (fun S => Z S - prefijo η m Z S) ≤
      Real.exp (-η*m)*Recorte.masa D (2*Real.exp 1*q) A := by
  rw [normaSitios,Recorte.masa,mul_sum]
  refine sum_le_sum fun T ht => ?_
  rw [extrae]
  by_cases h : η*m ≤ (T.card:ℝ)
  · rw [if_pos h]
    have hz := hp T (mem_powerset.mp ht)
    have hu := reservaLarga (e:=|diferenciaActiva Z T|) (b:=0)
      (w:=q^T.card * |diferenciaActiva (Oblicuas.legal D) T|) (by positivity) h
      (by simpa using hz)
    rw [zero_add,one_mul,show (T.card:ℝ) = T.card * (1:ℝ) from (mul_one _).symm,
      Real.exp_nat_mul] at hu
    exact (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^T.card)).trans
      (le_of_eq (by rw [mul_pow,mul_pow]; ring))
  · rw [if_neg h,abs_zero,mul_zero]; positivity

/-- El criterio de carga ya construido acepta un único resto con soporte vacío.
    No se exige pequeñez a la masa total de activación. -/
theorem carga {G R : Finset κ → ℝ} {b r P U : ℝ} (hη : 0 < η)
    (hG : normaSitios A G ≤ b) (hR : normaSitios A R ≤ r)
    (hz : ∀ S ⊆ A, prefijo η m Z S = Real.exp (G S) * (1 + R S))
    (he : normaSitios A (fun S => Z S - prefijo η m Z S) ≤ Real.exp (-η*m) * Real.exp P)
    (hb : b + P ≤ η*m/2) (hr : r + Real.exp (-η*m/2) ≤ 1/2)
    (hu : b + 2*(r + Real.exp (-η*m/2)) ≤ U) :
    Carga A Z m U := by
  refine ⟨G,R,prefijo η m Z,b,r,η,P,{0},fun _ => ∅,
    fun _ S => Z S - prefijo η m Z S,fun _ => Real.exp P,
    hη,hG,hR,hz,?_,fun _ _ => he,?_,hb,hr,hu⟩
  · intro S _; simp
  · simp

end
end ReinasEmpareja.Larga
