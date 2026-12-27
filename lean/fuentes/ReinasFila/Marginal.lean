import ReinasFila.MarginalMeta
import ReinasFila.Atomos
import ReinasFila.Columna
import ReinasFila.Particion
import ReinasFila.Eje
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}


theorem vivosEje : LeyVivosEje := vivosEjeDesde saldoColVista
theorem cambioEje : LeyCambioEje := cambioEjeDesde cambioSaldo cambioSaldoCol
theorem sumaEje : LeySumaEje := sumaEjeDesde margenFila margenCol vivosEje cambioEje

theorem absSigno (D : DatosTC n) (s : Seleccion D) (i : Bool × Fin D.p) :
    |signo D s i| = 1 := by
  unfold signo
  split <;> simp

theorem leeEje (D : DatosTC n) (s : Seleccion D) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    ejeFirmado D s (vista π (t,z)) =
      ∑ i, signo D s i * (observaOblicua (ejes n (vivas π t z)) D.eje n i -
        referencia D.N (fraccion n t) i) := by
  simp only [mul_sub, sum_sub_distrib]
  rw [particionEjes D π t z, particionBlanco D, ejeFirmado, vivosEje]
  unfold centro
  ring

theorem encierra : LeyEncierra := by
  intro n D π t z
  constructor
  · intro s
    rw [leeEje]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold marginal errorPart
    apply sum_le_sum
    intro i _
    rw [abs_mul,absSigno,one_mul]
  obtain ⟨σ,hs,he⟩ := signoMarginal D π t z
  let s : Seleccion D := fun i => decide (0 ≤ σ i)
  have eq : signo D s = σ := by
    funext i
    by_cases hp : 0 ≤ σ i
    · simpa [signo,s,hp,abs_of_nonneg hp] using (hs i).symm
    · have hu := hs i
      rw [abs_of_neg (lt_of_not_ge hp)] at hu
      simp [signo,s,hp]
      linarith
  exact ⟨s,by rw [leeEje,eq,he]⟩

theorem cotaCentro (D : DatosTC n) (s : Seleccion D) (j : Fin 2) : |centro D s j| ≤ 2 := by
  unfold centro
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ D.N.total)
  apply sum_le_sum
  intro i _
  rw [abs_mul,absSigno,one_mul,abs_of_nonneg (D.N.positiva i j)]
  exact single_le_sum (fun k _ => D.N.positiva i k) (mem_univ j)

theorem saltoMarginal : LeySaltoMarginal := by
  intro n t D s π ht z r k hr hk
  rw [ejeFirmado,cambioEje _ _ _ _ π ht z r k hr hk]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  rw [absSigno,absSigno]
  linarith [cotaCentro D s 1]

theorem mediaMarginal : LeyMediaMarginal := by
  intro n t π z X C c γ ht hp D s
  unfold ejeFirmado
  apply sumaEje (X:=X) ht hp

theorem cotaMarginal : LeyCotaMarginal := by
  intro n t π z X C c γ b hb ht hp D hd s
  have hn : t < n := ht.trans_le (Nat.sub_le _ _)
  have hs : centro D s 0 = 0 := by simp [centro,hd]
  have ht' : ⌈b*(n:ℝ)⌉₊ ≤ n-t := by unfold parada at ht; omega
  have hbn := (Nat.le_ceil (b*(n:ℝ))).trans (Nat.cast_le.mpr ht')
  have hu : (n:ℝ) ≤ ((n-t : ℕ):ℝ) * (1/b) := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact hbn)
  rw [mediaMarginal (X:=X) hn hp,hs,add_zero,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),
    ← mul_assoc]
  exact mul_le_mul hu ((encierra D π t z).1 s) (abs_nonneg _) (by positivity)

end
end ReinasFila
