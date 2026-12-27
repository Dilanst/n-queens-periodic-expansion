import ReinasTaylor.EnunciadosTrazas

namespace ReinasTaylor
open Set
noncomputable section

/-- Integral normalizada en la coordenada transversal. -/
def Integral (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Deriva 0 1 G f ∧ s = G 1 - G 0

def LeyIntOrden : Prop :=
  ∀ {f g : ℝ → ℝ} {s r : ℝ}, Integral f s → Integral g r →
    (∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) → s ≤ r

def LeyIntConstante : Prop := ∀ z : ℝ, Integral (fun _ => z) z

def LeyIntSuma : Prop :=
  ∀ {f g : ℝ → ℝ} {s r : ℝ}, Integral f s → Integral g r →
    Integral (fun t => f t + g t) (s+r)

def LeyIntResta : Prop :=
  ∀ {f g : ℝ → ℝ} {s r : ℝ}, Integral f s → Integral g r →
    Integral (fun t => f t - g t) (s-r)

def LeyIntPor : Prop :=
  ∀ {f : ℝ → ℝ} {s : ℝ}, Integral f s → ∀ q : ℝ, Integral (fun t => q*f t) (q*s)

def LeyIntCota : Prop :=
  ∀ {f : ℝ → ℝ} {s B : ℝ}, Integral f s → (∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ B) → |s| ≤ B

abbrev Peso := ℝ → ℝ → ℝ

def Integra (a b : ℝ) (f : Peso) (s : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, Integral (f x) (s x)

/-- En cada rama de parametrización, t está fijo al derivar en x.
Las primitivas de las derivadas no se presuponen. -/
def Banda (a b : ℝ) : ℕ → ℝ → Peso → Prop
  | 0, M, f => (∀ t ∈ Icc (0:ℝ) 1, Cero a b M (fun x => f x t)) ∧
    ∀ x ∈ Icc a b, ∃ L : ℝ, 0 ≤ L ∧ Lip 0 1 L (f x)
  | p+1, M, f => ((∀ t ∈ Icc (0:ℝ) 1, Cero a b M (fun x => f x t)) ∧
    ∀ x ∈ Icc a b, ∃ L : ℝ, 0 ≤ L ∧ Lip 0 1 L (f x)) ∧
    ∃ g : Peso, (∀ t ∈ Icc (0:ℝ) 1, Deriva a b (fun x => f x t) (fun x => g x t)) ∧
      Banda a b p M g

def LeyErrorLineal : Prop :=
  ∀ {a b M : ℝ} {f g : ℝ → ℝ}, 0 ≤ M → Deriva a b f g → Lip a b M g →
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f y - f x - g x * (y-x)| ≤ M * |y-x|^2

def LeyDerivaIntegral : Prop :=
  ∀ {a b M : ℝ} {f g : Peso} {s r : ℝ → ℝ},
    0 ≤ M → Integra a b f s → Integra a b g r →
    (∀ t ∈ Icc (0:ℝ) 1, Deriva a b (fun x => f x t) (fun x => g x t)) →
    (∀ t ∈ Icc (0:ℝ) 1, Lip a b M (fun x => g x t)) → Deriva a b s r

def LeyIntegral : Prop :=
  ∀ {a b M : ℝ} {p : ℕ} {f : Peso} {s : ℝ → ℝ},
    Banda a b p M f → Integra a b f s → Trazas a b p M s

end
end ReinasTaylor
