import ReinasGanancia.EnunciadosRed

namespace ReinasGanancia

def LeyFronteraY : Prop := ∀ {m : ℕ}, 0 < m → Borde m (fun _ y => y)
def LeyFronteraMenos : Prop := ∀ {m : ℕ}, 0 < m → Borde m (fun x y => x-y)
def LeyFronteraResta : Prop := ∀ {m : ℕ}, 0 < m → Borde m (fun x y => y-x)
def LeyFronteraMas : Prop := ∀ {m : ℕ}, 0 < m → Borde m (fun x y => x+y)
def LeyFronteraDoble : Prop := ∀ {m : ℕ}, 0 < m → Borde m (fun x y => x+2*y)
def LeyFronteraInversa : Prop := ∀ {m : ℕ}, 0 < m → Borde m (fun x y => x-2*y)

def LeyRayoConst : Prop :=
  ∀ {m : ℕ} (c : ℤ), Rayo m (fun _ => (c:ℝ))

def LeyRayoUnidad : Prop :=
  ∀ {m : ℕ} (i c : ℤ), -1 ≤ i → i ≤ 1 → Rayo m (fun x => (i:ℝ)*x+c)

end ReinasGanancia
