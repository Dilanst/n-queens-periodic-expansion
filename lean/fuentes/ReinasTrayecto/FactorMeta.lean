import ReinasTrayecto.Base

namespace ReinasTrayecto
noncomputable section

def baseTorres (s : ℕ) : ℝ :=
  (s:ℝ) + Real.log ((Nat.factorial s:ℝ) / (s:ℝ)^s)

/-- La diferencia entre los extremos se acota mientras queden al menos b n filas. -/
def LeyTorreAcotada : Prop :=
  ∀ {b : ℝ} {n m : ℕ}, 0 < b → 0 < n → m ≤ n → b*(n:ℝ) ≤ (m:ℝ) →
    |baseTorres m - baseTorres n| ≤ 1/b

end
end ReinasTrayecto
