import ReinasEquilibrio.IntGeometria
import ReinasEquilibrio.EnergiaPaso
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- De la variación total al módulo de Lipschitz de las dos familias oblicuas.
Una misma constante sirve incluso para líneas que se reducen a un extremo. -/
theorem oblicuas : LeyOblicuas := by
  intro C hC
  have hp := altoPos
  have hb := bajoPos
  have ht : 0 ≤ reserva := by unfold reserva; positivity
  refine ⟨(2*alto + alto*(C+reserva))/bajo,by positivity,?_⟩
  intro n hn x hx hvt hr
  have hn' : 0 < n := by omega
  obtain ⟨b,he⟩ := pendiente hx
  have hi : ∀ t, 0 ≤ b t ∧ b t ≤ alto :=
    fun t => ⟨hb.le.trans (he t).1,(he t).2.1⟩
  have hd : vt x.d ≤ reserva := le_trans
    (le_add_of_nonneg_right (show 0 ≤ vt x.a from sum_nonneg fun _ _ => abs_nonneg _)) hvt
  have ha : vt x.a ≤ reserva := le_trans
    (le_add_of_nonneg_left (show 0 ≤ vt x.d from sum_nonneg fun _ _ => abs_nonneg _)) hvt
  refine ⟨intObSalto hn' hx mueveD intCruce hC hr ha hx.d hx.caja.2.2.1 hi
    (fun t => (he t).2.2), ?_⟩
  apply intObSalto hn' hx mueveA (g:=bajaD) (fun s t hl hm => intCruce s t hm hl)
    hC hr hd hx.a hx.caja.2.2.2 hi
  intro t
  rw [(he t).2.2,add_right_comm]

end
end ReinasEquilibrio

