import ReinasGanancia.EnunciadosDerivaTres
import ReinasGanancia.Leibniz
import ReinasGanancia.Tri

namespace ReinasGanancia
open ReinasTaylor Set

/-- Cada integral interior lleva primero el factor diferenciado.
Esto permite fijar su argumento en la estimación de la rama interior. -/
theorem derivaTres : LeyDerivaTres := by
  classical
  intro a b l r s t i j k B C D u v f g h df dg dh I R hf hg hh hI
  obtain ⟨B', hdf⟩ := hf.2.2.2
  obtain ⟨C', hdg⟩ := hg.2.2.2
  obtain ⟨D', hdh⟩ := hh.2.2.2
  let F := tri i j k f g h
  let A := tri i j k df g h
  let H := tri j i k dg f h
  let T := tri k i j dh f g
  let G := fun x y => i*A x y + j*H x y + k*T x y
  have hF : Lim (costeTri i j k B C D) F := acotaTri hf.1 hg.1 hh.1
  have hA : Lim (costeTri i j k B' C D) A := acotaTri hdf hg.1 hh.1
  have hH : Lim (costeTri j i k C' B D) H := acotaTri hdg hf.1 hh.1
  have hT : Lim (costeTri k i j D' B C) T := acotaTri hdh hf.1 hg.1
  have integra {Q : ℝ} {P : Peso} (hp : Lim Q P) :
      ∃ W, Suma a b u v P W := by
    have ex (x : ℝ) (hx : x ∈ Icc a b) :=
      existeArea (R.bordes x hx).1 (R.bordes x hx).2 (hp.1 x)
    refine ⟨fun x => if hx : x ∈ Icc a b then Classical.choose (ex x hx) else 0, ?_⟩
    intro x hx
    simp only [dif_pos hx]
    exact Classical.choose_spec (ex x hx)
  obtain ⟨X, hX⟩ := integra hA
  obtain ⟨Y, hY⟩ := integra hH
  obtain ⟨Z, hZ⟩ := integra hT
  refine ⟨X, Y, Z, hX, hY, hZ, ?_⟩
  have hJ : Suma a b u v G (fun x => i*X x + j*Y x + k*Z x) := by
    intro x hx
    exact sumarArea (sumarArea (escalarArea (hX x hx) i) (escalarArea (hY x hx) j))
      (escalarArea (hZ x hx) k)
  -- Se deriva cada recta a t fijo, admitiendo pendientes de ambos signos.
  have sesgoDer {w dw : ℝ → ℝ} (hw : Global w dw) (q y : ℝ) :
      Deriva a b (fun x => w (y+q*x)) (fun x => q*dw (y+q*x)) := by
    have hm (x : ℝ) (hx : x ∈ Icc a b) :
        q*x+y ∈ Icc (min (q*a) (q*b)+y) (max (q*a) (q*b)+y) := by
      rcases le_total 0 q with hq | hq
      · exact ⟨add_le_add ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 hq)) le_rfl,
          add_le_add ((mul_le_mul_of_nonneg_left hx.2 hq).trans (le_max_right _ _)) le_rfl⟩
      · exact ⟨add_le_add ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 hq)) le_rfl,
          add_le_add ((mul_le_mul_of_nonpos_left hx.1 hq).trans (le_max_left _ _)) le_rfl⟩
    intro x hx
    simpa only [add_comm y] using afin hm (hw _ _ _ (hm x hx))
  have dF (y : ℝ) : Deriva a b (fun x => F x y) (fun x => G x y) := by
    intro x hx
    have prod := producto (sesgoDer hf.2.1 i y x hx)
      (producto (sesgoDer hg.2.1 j y x hx) (sesgoDer hh.2.1 k y x hx))
    unfold F G A H T tri
    convert prod using 1
    ring
  -- Las constantes de las derivadas solo se usan para aplicar Leibniz.
  have escala {Q : ℝ} {P : Peso} (hp : Lim Q P) (c y : ℝ) :
      Lip a b (|c| * Q) (fun x => c*P x y) := by
    intro x _ z _
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hp.2 y).2.2 x z) (abs_nonneg _)
  have suma {U V : ℝ} {w z : ℝ → ℝ} (hw : Lip a b U w) (hz : Lip a b V z) :
      Lip a b (U+V) (fun x => w x + z x) := by
    intro x hx y hy
    rw [show w y + z y - (w x + z x) = (w y - w x) + (z y - z x) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hw x hx y hy) (hz x hx y hy))
  let N := costeTri i j k B C D
  let K := |i| * costeTri i j k B' C D + |j| * costeTri j i k C' B D +
    |k| * costeTri k i j D' B C
  have rect : Rect a b l r F G := by
    refine ⟨R.hab, R.hlr, fun y _ => dF y, max N K, (hF.1 0).1.trans (le_max_left _ _),
      ?_, ?_, ?_⟩
    · intro y _ x hx z hz
      have hg' := suma (suma (escala hA i y) (escala hH j y)) (escala hT k y)
      exact (hg' x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_right N K) (abs_nonneg _))
    · intro y _ x _ z _
      exact ((hF.2 y).2.2 x z).trans
        (mul_le_mul_of_nonneg_right (le_max_left N K) (abs_nonneg _))
    · intro x _ y _ z _
      exact ((hF.1 x).2.2 y z).trans
        (mul_le_mul_of_nonneg_right (le_max_left N K) (abs_nonneg _))
  have ejeDer (q c : ℝ) : Deriva a b (eje q c) (fun _ => q) := by
    intro x _ ε hε
    refine ⟨1, one_pos, ?_⟩
    intro y _ _
    rw [show eje q c y - eje q c x - q*(y-x) = 0 by unfold eje; ring, abs_zero]
    positivity
  have du : Deriva a b u (fun _ => s) := by
    obtain ⟨c, hc⟩ := R.iz
    rw [hc]
    exact ejeDer s c
  have dv : Deriva a b v (fun _ => t) := by
    obtain ⟨c, hc⟩ := R.de
    rw [hc]
    exact ejeDer t c
  exact leibniz rect du dv R.bordes hI hJ

end ReinasGanancia
