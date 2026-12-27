import ReinasTrayecto.ProcesoMeta
import ReinasTrayecto.Borde
import ReinasTrayecto.Testigo
import ReinasTrayecto.Normal
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}


theorem zona : LeyZona := by
  intro n J X b ρ C c γ U hρ h π
  constructor
  · intro t ht z hz _ ha
    have hlt : X.desvio π t z < ρ := lt_of_not_ge ha
    exact (h.interior π t ht.le z hz (by linarith)).1
  constructor
  · intro z hz
    have hh := h.inicio π z hz
    have hh' := h.interior π 0 (Nat.zero_le _) z hz (by linarith)
    exact ⟨_,hh'.1,hh'.2⟩
  · rintro ⟨t,z⟩ ha
    obtain ⟨ht,hz,hs,_⟩ := memTramo.mp ha
    change t ≤ parada b n at ht
    change ParcialLegal π t z at hz
    change sinSalida π ((para X b ρ).F π) t z at hs
    have hh : X.desvio π t z < 2*ρ := by
      cases t with
      | zero =>
        have := h.inicio π z hz
        linarith
      | succ t =>
        have hd : X.desvio π t (restringe π t z) < ρ :=
          lt_of_not_ge (hs t (Nat.lt_succ_self t))
        have hu := h.salto π t ht z hz
        linarith
    have hh' := h.interior π t ht z hz hh
    exact ⟨_,hh'.1,hh'.2⟩

theorem paradaReal : LeyParadaReal := by
  intro C b c γ U J hC hb hb1 hc hγ hγ1
  obtain ⟨N,V,hN⟩ := trayectoria (U:=U) (J:=J) hC hb hb1 hc hγ hγ1
  refine ⟨N,V,?_⟩
  intro n hn hp X ρ A d hρ h ht
  have htray (π : OrdenFila n) : Trayecto (para X b ρ) π (elige π (X.masas π)) (accion π) V C b c γ :=
    hN n hn hp rfl (zona hρ h π).1 (zona hρ h π).2
  refine ⟨htray,colaTestigo ht ?_⟩
  intro π a ha
  exact (normal hρ h π (parada b n) le_rfl a ha).1

end
end ReinasTrayecto
