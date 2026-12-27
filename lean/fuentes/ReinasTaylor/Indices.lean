import ReinasTaylor.EnunciadosMalla
import ReinasExistencia.Fases

namespace ReinasTaylor
open ReinasExistencia

/-- La desigualdad estricta a la derecha resta una unidad al numerador
entero. La enumeración también sirve cuando no hay puntos interiores. -/
theorem indices : LeyIndices := by
  intro g n i _hn
  have iz : g.ini n ≤ i ↔ g.A*n < i*g.D+g.E := by
    have hi : (g.A*n-g.E)/g.D < i ↔ g.A*n-g.E < i*g.D :=
      Int.ediv_lt_iff_lt_mul g.positivo
    unfold Malla.ini
    omega
  have de : i < g.fin n ↔ i*g.D+g.E < g.C*n := by
    have hi : i ≤ (g.C*n-g.E-1)/g.D ↔ i*g.D ≤ g.C*n-g.E-1 :=
      Int.le_ediv_iff_mul_le g.positivo
    unfold Malla.fin
    omega
  rw [← iz, ← de]
  unfold Malla.cuenta
  constructor
  · intro hi
    exact ⟨(i-g.ini n).toNat, by omega, by omega⟩
  · rintro ⟨k, hk, he⟩
    omega

/-- La división euclídea fija los dos desplazamientos, incluso cuando
el índice o el desplazamiento de la malla es negativo. -/
theorem datosRed : LeyDatosRed := by
  intro g
  have hd : (0:ℝ) < g.D := by exact_mod_cast g.positivo
  have per (A B : ℤ) (n : ℕ) :
      (A*((n+g.D.toNat:ℕ):ℤ)-B)%g.D = (A*n-B)%g.D := by
    rw [Int.natCast_add, Int.toNat_of_nonneg g.positivo.le]
    simpa only [faseAfin, mul_one, sub_eq_add_neg] using fase_entera A (-B) g.D 1 n
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast g.orden.le) hd.le, ?_, ?_, ?_⟩
  · intro n
    unfold Malla.z
    rw [per]
  · intro n
    unfold Malla.z'
    simp only [sub_sub, per]
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi : g.ini n ≤ g.fin n := by
    have hlt := mul_lt_mul_of_pos_right g.orden (show (0:ℤ) < n by exact_mod_cast hn)
    have he : g.A*n-g.E ≤ g.C*n-g.E-1 := by omega
    exact add_le_add (Int.ediv_le_ediv g.positivo he) le_rfl
  have hc : (g.cuenta n:ℝ) = (g.fin n:ℝ) - (g.ini n:ℝ) := by
    unfold Malla.cuenta
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hi)
  have rango (u : ℤ) (h0 : 0 ≤ u) (h1 : u ≤ g.D) :
      0 ≤ (u:ℝ)/g.D ∧ (u:ℝ)/g.D ≤ 1 := by
    exact ⟨div_nonneg (by exact_mod_cast h0) hd.le,
      (div_le_one hd).mpr (by exact_mod_cast h1)⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold Malla.inicio Malla.ini Malla.iz Malla.z
    rw [Int.emod_def]
    push_cast
    field_simp
    ring
  · unfold Malla.inicio Malla.de Malla.z'
    rw [hc, Int.emod_def]
    unfold Malla.fin
    push_cast
    field_simp
    ring
  · have iz0 := Int.emod_nonneg (g.A*n-g.E) g.positivo.ne'
    have iz1 := Int.emod_lt_of_pos (g.A*n-g.E) g.positivo
    have de0 := Int.emod_nonneg (g.C*n-g.E-1) g.positivo.ne'
    have de1 := Int.emod_lt_of_pos (g.C*n-g.E-1) g.positivo
    have hL := rango (g.D-(g.A*n-g.E)%g.D) (by omega) (by omega)
    have hR := rango (g.D-1-(g.C*n-g.E-1)%g.D) (by omega) (by omega)
    exact ⟨hL.1,hL.2,hR⟩

end ReinasTaylor
