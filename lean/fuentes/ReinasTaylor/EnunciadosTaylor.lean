import ReinasTaylor.Base
namespace ReinasTaylor
open Set

def LeyTaylor : Prop :=
  ∀ {p : ℕ} {a b M : ℝ} {F : Campos}, Regular p a b M F →
    ∀ (j r : ℕ), j+r=p+1 → ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      |F j y - poli F j r x y| ≤ M * mon (r+1) x y

def LeyLocal : Prop :=
  ∀ {p n m : ℕ} {a b M : ℝ} {F : Campos}, Regular p a b M F →
    0 < n → ∀ t : ℝ, a ≤ t → t + (m:ℝ)/n ≤ b →
    ReinasExistencia.TaylorLocal p n m M (muestras F t n)

end ReinasTaylor
