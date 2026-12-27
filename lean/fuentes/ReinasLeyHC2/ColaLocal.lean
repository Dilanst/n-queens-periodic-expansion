import ReinasLeyHC2.Cola
import ReinasLeyHC2.ColaLocalMeta

namespace ReinasLeyHC2
open ArticuloA ArticuloA.RealFinita ArticuloA.Historias ArticuloA.Trayectoria
open ArticuloA.Trayectoria.ProfileKernel ArticuloA.Trayectoria.Adjunto
open scoped NNReal BigOperators
noncomputable section
open Classical

set_option maxHeartbeats 1200000

theorem telescopioHC : LeyTelescopioHC := by
  intro X ι n P x ok F l i t z len active
  have start : z 0 = x := by
    dsimp only [z]
    cases l <;> rfl
  let d := fun j => media (P j (z j)) (saltoHC n F i j (z j))
  have recu := diferencia_por_deriva_y_fluctuacion 0 t z
    (fun j y => n * F i j y) (saltoHC n F i) d (fun j _ => by
      simp only [saltoHC, mul_sub])
  simp only [Nat.zero_add, start, ← mul_sub] at recu
  unfold ruidoHC
  rw [cuenta_de_aristas_del_prefijo _ _ _ _ _ _ len, zero_add, add_comm, recu]
  apply congrArg (fun x => (∑ j ∈ Finset.range t, d j) + x)
  apply Finset.sum_congr rfl
  intro j hj
  have act := active j (Finset.mem_range.mp hj)
  simp only [Nat.zero_add]
  change innovacionActiva P ok (saltoHC n F i) j (z j) (z (j+1)) = _
  rw [innovacionActiva, if_pos act]

theorem sigueLocal : LeySigueLocal := by
  intro X ι n P x ok F bad T A α ρ hn ap localData
  intro a ha hb
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have len := (rutas_siguen_su_ley P 0 T x a ha).2
  obtain ⟨init, paths⟩ := localData
  let z := estadoTrasPrefijo x a.2
  obtain ⟨s, Δ, st, high, active, drift, witness⟩ := paths a ha hb
  let w := 1 / (α * (n : ℝ))
  have wp : 0 < w := by dsimp only [w]; positivity
  let d := fun (i : ι) (t : ℕ) => media (P t (z t)) (saltoHC n F i t (z t))
  refine ⟨s, (fun t => Δ t / α - 1), (fun i t => w * d i t), st, ?_, ?_, ?_⟩
  · exact sub_le_sub (div_le_div_of_nonneg_right high ap.le) le_rfl
  · intro i t ht
    change |w * d i t| ≤ A / n * (Δ t / α - 1 + 1)
    rw [abs_mul, abs_of_pos wp, sub_add_cancel]
    calc
      _ ≤ w * (A * Δ t) := mul_le_mul_of_nonneg_left (drift i t ht) wp.le
      _ = _ := by dsimp only [w]; field_simp <;> ring_nf <;> simp
  · intro t ts
    obtain ⟨i, h⟩ := witness t ts
    refine ⟨i, ?_⟩
    have tel :
        ruidoHC P x ok (saltoHC n F) a.2 i t + (∑ j ∈ Finset.range t, d i j) =
        n * (F i t (z t) - F i 0 x) :=
      telescopioHC n P x ok F a.2 i t (by omega) (fun j hj => active j (hj.trans_le ts))
    change Δ t / α - 1 ≤ |w * ruidoHC P x ok (saltoHC n F) a.2 i t +
      ∑ j ∈ Finset.range t, w * d i j|
    rw [← Finset.mul_sum, ← mul_add, tel]
    have scale (a : ℝ) : w * (n * a) = a / α := by dsimp only [w]; field_simp <;> ring
    rw [scale, abs_div, abs_of_pos ap]
    have tri : |F i t (z t)| ≤ |F i t (z t) - F i 0 x| + |F i 0 x| := by
      simpa only [sub_zero] using abs_sub_le (F i t (z t)) (F i 0 x) 0
    have hh : Δ t ≤ |F i t (z t) - F i 0 x| + α :=
      h.trans (tri.trans (add_le_add le_rfl (init i)))
    have div := div_le_div_of_nonneg_right hh ap.le
    rw [add_div, div_self ap.ne'] at div
    exact sub_le_iff_le_add.mpr div

theorem colaLocal : LeyColaLocal := by
  intro A B α ρ K a0 bp ap reserve kp
  have margin : 2 * Real.exp (2 * A) < ρ / α - 1 := by
    apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ ap).mpr
    have one : 1 ≤ Real.exp (2 * A) := Real.one_le_exp (by positivity)
    have grow := mul_le_mul_of_nonneg_left one ap.le
    nlinarith only [grow, reserve, ap]
  obtain ⟨c, cp, N, tail⟩ := colaUniforme a0 bp ap margin kp
  refine ⟨c, cp, N + 1, ?_⟩
  intro n hn T tT X ι inst P x ok F bad card law jump h
  exact tail n (by omega) T tT P x ok (saltoHC n F) bad card law jump
    (sigueLocal P x ok F bad T (by omega) ap h)

end
end ReinasLeyHC2

#print axioms ReinasLeyHC2.telescopioHC
#print axioms ReinasLeyHC2.sigueLocal
#print axioms ReinasLeyHC2.colaLocal
