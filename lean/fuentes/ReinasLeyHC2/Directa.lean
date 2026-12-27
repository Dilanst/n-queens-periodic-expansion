import ReinasLeyHC2.DirectaMeta

namespace ReinasLeyHC2
open ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasOperador ReinasEstabilidad
open ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

/-- El salto oblicuo ya está incluido en 394/n al usar totalTC. -/
theorem zonaFija : LeyZonaFija := by
  intro n J D X b ρ α C c γ U fuera L η δ B h hk
  refine ⟨?_,?_,?_⟩
  · intro π z _
    obtain ⟨π',z',hi⟩ := h.inicio
    rw [h.medida,inicioTC D π π' z z']
    exact hi
  · intro π t hu z hleg
    have ht : t < n := lt_of_lt_of_le hu (Nat.sub_le n _)
    rw [h.medida]
    exact (ReinasDiscrepancia.total D ht hleg).trans (add_le_add le_rfl hk)
  · intro π t ht z hz hr
    obtain ⟨h1,h2⟩ := h.interior π t ht z hz hr
    exact ⟨reconstruyeTC h1,h2⟩

theorem fijoDesde {n J : ℕ} {D : DatosTC n} {X : Proceso n}
    {b ρ α C c γ U A d fuera L η δ B : ℝ}
    (h : PasoTC D X b ρ α C c γ U A d J fuera L η δ B) :
    PasoFijo D X b ρ α C c γ U J fuera L η δ B :=
  ⟨h.medida,h.inicio,h.interior,h.paso,h.llegada,h.salida⟩

/-- La vía previa también entrega la cola. Se reutiliza el testigo sólo
en esta dirección, para comparar los dominios de las dos vías. -/
theorem desdeMomentos : LeyDesdeMomentos := by
  intro X J b ρ lam cara fuera σ h
  obtain ⟨hb,hb1,hρ,η,C,A,c,d₀,E,L,M,ι,γ,α,U,N,he,hC,hA,hc,hd,hE,hL,hM,hι,hγ,hγ1,ha,h⟩ := h
  constructor
  · refine ⟨hb,hb1,hρ,η,C,d₀,E,L,M,ι,γ,α,U,N,he,hC,hd,hE,hL,hM,hι,hγ,hγ1,ha,?_⟩
    intro n hn hp
    obtain ⟨D,hD⟩ := h n hn hp
    exact ⟨D,fijoDesde hD⟩
  · -- El umbral de ReinasTrayecto tiene numerador K+6.
    obtain ⟨P,hP⟩ := umbrales (K:=388) hρ ha
    refine ⟨A,c,N+P,hA,hc,?_⟩
    intro n hn hp
    obtain ⟨D,hD⟩ := h n (by omega) hp
    have hk : (394:ℝ)/(n:ℝ) ≤ ρ := by
      simpa only [show (388:ℝ)+6=394 by norm_num] using (hP n (by omega) hp).2
    have hz := zonaFija (fijoDesde hD) hk
    have ht := ReinasTrayecto.testigo hρ hz (pasoTC hD).momentos
    exact colaTestigo ht (fun π a h' => (ReinasTrayecto.normal hρ hz π (parada b n) le_rfl a h').1)

/-- Ningún testigo ni momento interviene en el ingreso. La cota sobre
masaMala conserva sus constantes y se aplica sobre la misma ruta. -/
theorem ingresoDirecto : LeyIngresoDirecto := by
  intro X J b ρ lam cara fuera σ h q
  obtain ⟨hb,hb1,hρ,η,C,d₀,E,L,M,ι,γ,α,U,N,he,hC,hd,hE,hL,hM,hι,hγ,hγ1,ha,h⟩ := h
  obtain ⟨A,c,Z,hA,hc,hq⟩ := q
  obtain ⟨P,hP⟩ := umbrales (K:=388) hρ ha
  obtain ⟨R,hR⟩ := ReinasTrayecto.corte hb hb1
  obtain ⟨S,V,hS⟩ := ReinasTrayecto.trayectoria (U:=U) (J:=J) hM hb hb1 hι hγ hγ1
  refine ⟨η,C,A,c,d₀,E,L,V,M,b,ι,γ,N+P+R+S+Z,he,hC,hA,hc,hd,hE,hL,hM,hb,hι,hγ,hγ1,?_⟩
  intro n hn hp
  obtain ⟨D,hh⟩ := h n (by omega) hp
  obtain ⟨med⟩ := monitorTC D b hh.medida
  obtain ⟨ha',hk⟩ := hP n (by omega) hp
  obtain ⟨h1,ht,_⟩ := hR n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  have htray (π : OrdenFila n) : Trayecto (para (X n) b ρ) π
      (elige π ((X n).masas π)) (accion π) V M b ι γ :=
    hS n (by omega) hp rfl (ReinasTrayecto.zona hρ hz π).1 (ReinasTrayecto.zona hρ hz π).2
  refine ⟨localDesde hp hb hb1 hρ hM.le h1 ht ha' hz ?_,
    (fun π => elige π ((X n).masas π)),accion,htray,hq n (by omega) hp⟩
  exact ⟨hh.paso,(fun π z => ReinasTrayecto.lectura hp med π _ le_rfl z),hh.llegada,hh.salida⟩

/-- Con la misma transferencia, la conclusión equivale exactamente
a la convergencia de la suma de los dos términos de malla. -/
theorem cierreDirecto : LeyCierreDirecto := by
  intro X a ρ J lam cara fuera σ P det M₂ B T E L b x y hJ hf hq hi hd hr
  have ht := ReinasMascara.transferenciaMascara hJ
    (ReinasMascara.entrada (ingresoDirecto hf hq)) hi (origenTC hd) hr
  exact criterioUnido ht

end
end ReinasLeyHC2
