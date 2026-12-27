import ReinasFila.MomentoMeta
import ReinasFila.Local
import ReinasFila.Suma
import ReinasFila.Saldo
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}


theorem desdeCasillas : LeyDesdeCasillas := casillasDesdeMedia mediaCondicional

theorem momentoFila : LeyMomentoFila := by
  intro n J t D X b ρ C c γ U hd hx hr hz ht π z hh hv φ g v
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  let R := tablero X b ρ
  have hpos : 0 < (caudalHC R t v : ℝ) := by
    exact_mod_cast caudalPos (leyTablero hr hz) ht hv
  have hdpos : (0:ℝ) < (↑(n-t) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hr' : radioVista D v < ρ := by dsimp only [v]; rw [leyRadioVista]; exact hh
  apply (eq_div_iff hdpos.ne').mpr
  apply mul_left_cancel₀ hpos.ne'
  rw [← mul_assoc,mul_comm _ ((↑(n-t) : ℝ)),leyMediaReal]
  refine Eq.trans ?_ (uniforme hd hx hr hz ht hn π (t,z) rfl (fun r => g (φ r)))
  apply congrArg (fun q : ℝ => (↑(n-t) : ℝ) * q)
  apply sum_congr rfl
  intro y hy
  obtain ⟨he,_,_,k,_,hk⟩ := arista hd hn v hr' y hy
  have he' : cambio (saldo φ) v (R.leer y) = φ (y.1 ⟨t,hn⟩) := by
    change (n:ℝ) * (saldo φ (vista y.1 y.2) - saldo φ v) = _
    rw [hk,he]
    exact saltoSaldo φ y.1 hn _ _
  exact congrArg (fun q => (R.peso y : ℝ) * g q) he'

theorem derivaSaldo : LeyDerivaSaldo := by
  intro n J t D X b ρ C c γ U hd hx hr hz ht π z hh hv φ hφ v
  have h := momentoFila hd hx hr hz ht π z hh hv φ id
  dsimp only [id] at h
  rw [restoSaldo φ π (ht.trans_le (Nat.sub_le _ _)) z hφ] at h
  exact h

theorem cotaSaldo : LeyCotaSaldo := by
  intro n J t D X b ρ C c γ U hd hx hb hr hz ht π z hh hv φ hφ v
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hdpos : (0:ℝ) < (↑(n-t) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have ht' : ⌈b*(n:ℝ)⌉₊ ≤ n-t := by unfold parada at ht; omega
  have hb' := (Nat.le_ceil (b*(n:ℝ))).trans (Nat.cast_le.mpr ht')
  have e := derivaSaldo hd hx hr hz ht π z hh hv φ hφ
  change ArticuloA.RealFinita.media (nucleo (tablero X b ρ) t v) (cambio (saldo φ) v) =
    -(n:ℝ) * saldo φ v / ((n-t : ℕ) : ℝ) at e
  rw [e, abs_div, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hdpos]
  rw [mul_comm (n:ℝ), mul_div_assoc, mul_comm (1/b)]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hdpos hb).mpr
    (by rw [one_mul,mul_comm]; exact hb')) (abs_nonneg _)

end
end ReinasFila
