import ReinasTaylor.EnunciadosTrazas
namespace ReinasTaylor
open Set
noncomputable section

/-- El denominador es positivo y su inverso está acotado por U.
Esta formulación admite los ejes y el uno adicional en las oblicuas. -/
def Separado (a b U : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ U ∧ ∀ x ∈ Icc a b, 0 < f x ∧ (f x)⁻¹ ≤ U

def inv0 (B U : ℝ) : ℝ := U + B*U^2

def costeInv (B U : ℝ) : ℕ → ℝ
  | 0 => inv0 B U
  | p+1 =>
    let X := costeInv B U p
    let Y := 2^(p+1)*X*X
    inv0 B U + 2^(p+1)*B*Y

def LeyInv0 : Prop :=
  ∀ {a b B U : ℝ} {f : ℝ → ℝ}, Cero a b B f → Separado a b U f →
    Cero a b (inv0 B U) (fun x => (f x)⁻¹)

def LeyDerivaInv : Prop :=
  ∀ {a b B U : ℝ} {f g : ℝ → ℝ}, Cero a b B f → Separado a b U f →
    Deriva a b f g → Deriva a b (fun x => (f x)⁻¹)
      (fun x => (-g x) * ((f x)⁻¹ * (f x)⁻¹))

def LeyInv : Prop :=
  ∀ {a b B U : ℝ} {p : ℕ} {f : ℝ → ℝ}, Suave a b p B f → Separado a b U f →
    Suave a b p (costeInv B U p) (fun x => (f x)⁻¹)

end
end ReinasTaylor
