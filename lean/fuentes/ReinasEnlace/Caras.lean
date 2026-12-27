import ReinasTriple

/-! B6. El multiplicador de la fila es la activación en la máscara
original. El bloque de torres sólo necesita el error del pago total. -/
namespace ReinasEnlace.Caras
open Finset Filter ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasEmpareja ReinasEmpareja.Llegada ReinasSaldo ReinasTriple
open ReinasFibras.Hoja
open ReinasRamas.Llegada (Ramas)
open ReinasNexos.Escala (Equilibrio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

variable {n s J p d : ℕ} {lam C σ δ ε : ℝ} {a : Escala lam}
    {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {A : Finset (Fin s × Fin s)}
    {D : (Fin s × Fin s) → (Fin s × Fin s) → Prop} {Y : Finset (Fin s)}

theorem normaliza (he : Equilibrio A C σ M u v) (hp : 0 < perHoja M)
    (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (Y : Finset (Fin s)) :
    Campo.masa A D Y =
      activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y) *
      (Activas.escala u v * perHoja M) := by
  rw [Campo.normaliza D he.2.2.2.1 hp he.2.2.2.2,Real.exp_add,Real.exp_log he.2.2.2.2,
    Real.exp_log hp]
  exact mul_comm _ _

theorem fisica (a : Escala lam) (d : ℕ) (C σ ζ B r : ℝ)
    (hC : 0 ≤ a.C) (hd : 2 ≤ a.R^d) (hr : 0 < r) (hW : B+2 ≤ a.W)
    (hc' : C ≤ a.C) (hσ : σ ≤ a.ρ) (hσ' : σ < 1) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {s : ℕ} {A : Finset (Fin s × Fin s)}
      {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
      (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop) (Y : Finset (Fin s))
      (δ : ℝ) (p J : ℕ),
      Equilibrio A C σ M u v → s ≤ n → a.c*(n:ℝ) ≤ s →
      ReinasFisica.Enlace.Fisica A M C σ ζ B r →
      Encierra (activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y))
        δ (pesoOrden n J lam) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = Campo.masa A D Y ∧ T L = origen u v M + δ ∧
        Ramas a d n J p U w T L Y.card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ReinasRetorno.Menores.umbral B hr)
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [Torres.estable a hC hd,(hNat.const_mul_atTop a.hc).eventually_ge_atTop (N:ℝ)]
    with n hn hn'
  intro s A M u v D Y δ p J he hs hc hh henc
  have hNs : N ≤ s := by exact_mod_cast hn'.trans hc
  have hp := Torres.pisoFisico he hσ' hh (hN s hNs) hW
  have hm : 0 < perHoja M := by
    have ha : perHoja M = Real.exp (logUnif s) * Hhoja M := by
      simpa using normalizaHoja he.1.tam M 0
    rw [ha]
    exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hp)
  obtain ⟨hz,hδ⟩ := encierraIff.mp henc
  rw [abs_sub_comm] at hδ
  obtain ⟨U,w,T,L,hz',ht',hR⟩ := Activas.pondera he hs hc hc' hσ hz ⟨0,he.1.tam⟩ p
    (hn M hc (Torres.clase he hc' hσ) he.2.1 he.2.2.1 hp J _ hδ)
  exact ⟨U,w,T,L,hz'.trans (normaliza he hm D Y).symm,ht',Activas.amplia hR (Nat.zero_le _)⟩

/-- La condición sobre la probabilidad es exactamente la condición
bilateral sobre la masa, trasladando el pago por el origen físico. -/
theorem equivalente (he : Equilibrio A C σ M u v) (hp : 0 < perHoja M) :
    Encierra (Campo.masa A D Y) (origen u v M + δ) ε ↔
      Encierra (activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y)) δ ε := by
  have hm : Campo.masa A D Y = Real.exp (origen u v M) *
      activaMenor M (Oblicuas.legal D) (A.filter fun e => e.1 ∈ Y) :=
    Campo.normaliza D he.2.2.2.1 hp he.2.2.2.2 Y
  rw [hm,Encierra,Encierra,add_sub_assoc,add_assoc,Real.exp_add (origen u v M) (δ-ε),
    Real.exp_add (origen u v M) (δ+ε),mul_le_mul_left (Real.exp_pos _),mul_le_mul_left (Real.exp_pos _)]

theorem relativa {z : ℝ} (hε : ε ≤ 1) (h : |z*Real.exp (-δ)-1| ≤ ε/2) :
    Encierra z δ ε := by
  obtain ⟨hl,hu⟩ := filaExp (by linarith only [hε]) h
  have h₂ : 2*(ε/2) = ε := by ring
  rw [h₂] at hl hu
  have he : Real.exp δ * (z*Real.exp (-δ)) = z := by
    rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hl' := mul_le_mul_of_nonneg_left hl (Real.exp_pos δ).le
  have hu' := mul_le_mul_of_nonneg_left hu (Real.exp_pos δ).le
  rw [he,← Real.exp_add,← sub_eq_add_neg] at hl'
  rw [he,← Real.exp_add] at hu'
  exact ⟨hl',hu'⟩

/-- Reducir a la mitad el exponente conserva el radio exterior, la
matriz de la hoja y el presupuesto común. Sólo se ajusta el radio interior. -/
def mitad (a : Escala lam) : Escala (lam/2) := by
  have hr := a.hr
  have hR := zero_lt_one.trans (ReinasRamas.Capas.radio a)
  have hle : a.r^2 / a.R ≤ a.r := by
    rw [div_le_iff₀ hR,sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [a.hR,hr]) hr.le
  refine ⟨a.c,a.K,a.r^2/a.R,a.R,a.E,a.X,a.Y,a.ρ,a.C,a.W,a.T,a.reserva,
    a.hc,a.hk,by positivity,hle.trans a.hr0,by linarith only [hle,a.hR],
    a.he,a.hx,a.hy,a.hρ,a.hg,half_pos a.hl,by linarith only [a.hl1],?_,a.ht⟩
  rw [Real.log_div (by positivity) hR.ne',Real.log_pow]
  push_cast
  linarith only [a.enlace]

theorem presupuesto (a : Escala lam) (J : ℕ) : comun (mitad a) J = comun a J := rfl

theorem absorbe (a : Escala lam) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, B*pesoOrden n J lam ≤ pesoOrden n J (lam/2) := by
  have ht := (tendsto_rpow_atTop (half_pos a.hl)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop B,eventually_ge_atTop 1] with n h hn
  intro J
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le h₁
  have hb : B ≤ (n:ℝ)^((lam/2)*((J:ℝ)+1)) := by
    refine le_trans (show B ≤ (n:ℝ)^(lam/2) from h)
      (Real.rpow_le_rpow_of_exponent_le h₁ ?_)
    exact le_mul_of_one_le_right (half_pos a.hl).le (by simp)
  unfold pesoOrden
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp]
  congr 1
  ring

theorem conConstante (a : Escala lam) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : ℕ) {z δ : ℝ},
      Encierra z δ (B*pesoOrden n J lam) → Encierra z δ (pesoOrden n J (lam/2)) := by
  filter_upwards [absorbe a B] with n hn
  intro J z δ h
  obtain ⟨hz,hδ⟩ := encierraIff.mp h
  exact encierraIff.mpr ⟨hz,hδ.trans (hn J)⟩

end
end ReinasEnlace.Caras
