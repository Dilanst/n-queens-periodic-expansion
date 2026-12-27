import ReinasTaylor.EnunciadosCentro
import ReinasTaylor.Taylor

namespace ReinasTaylor
open Finset

/-- El término que proviene de derivar la potencia del último sumando
cancela la derivada del polinomio de orden anterior. El punto fijo y
interviene sólo en las potencias, incluso si está fuera de la pieza. -/
theorem centro : LeyCentro := by
  intro p j r a b M F reg
  have cambio (k : ℕ) (y x : ℝ) : (-1:ℝ)^k * mon k y x = mon k x y := by
    unfold mon
    rw [← mul_div_assoc, ← mul_pow, neg_one_mul, neg_sub]
  have origen (k : ℕ) (y : ℝ) :
      Deriva a b (fun x => mon (k+1) x y) (fun x => -mon k x y) := by
    have h := (monDeriva a b k y).por producto ((-1:ℝ)^(k+1))
    have hsigno (x : ℝ) : (-1:ℝ)^(k+1) * mon k y x = -mon k x y := by
      rw [pow_succ, mul_neg_one, neg_mul, cambio]
    simpa only [cambio, hsigno] using h
  induction r with
  | zero =>
    intro h y
    simpa [poli, mon] using reg.d j (by omega)
  | succ r ih =>
    intro h y
    have anterior := ih (by omega) y
    have ultimo := reg.d (j+(r+1)) h
    have paso (x : ℝ) : poli F j (r+1) x y =
        poli F j r x y + F (j+(r+1)) x * mon (r+1) x y := by
      unfold poli mon
      rw [sum_range_succ, mul_div_assoc]
    intro x hx
    have hs := (anterior x hx).suma (producto (ultimo x hx) (origen r y x hx))
    have cancela : F (j+r+1) x * mon r x y +
        (F (j+(r+1)+1) x * mon (r+1) x y + F (j+(r+1)) x * -mon r x y) =
        F (j+(r+1)+1) x * mon (r+1) x y := by
      rw [Nat.add_assoc j r 1]
      ring
    rw [cancela] at hs
    simpa only [paso] using hs

end ReinasTaylor
