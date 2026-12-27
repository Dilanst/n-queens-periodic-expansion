import ReinasTasas.Comun
import ReinasTasas.Fisica
import ReinasTasas.LlegadaGlobal
import ReinasTasas.Union


namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


/-- Forma con el mismo potencial de grado dos a los dos lados del corte. -/
theorem comunFisicaIff : LeyTasasFisicas ↔ FilaComun ∧ IntegralTres := by
  rw [fisicaIff,comunIff localUniforme,integralTresIff]

theorem tasasComunes (hf : FilaComun) (hi : IntegralTres) :
    LeyPasoFis Λlazos 1 1 1 0 ∧ LeyLlegadaFis Λlazos 1 1 1 0 := by
  obtain ⟨hp,hl⟩ := tasasIff.mp (comunFisicaIff.mpr ⟨hf,hi⟩)
  exact ⟨pasoDeTres hp,llegadaDeDos hl⟩

/-- Ningún cambio de tasas en B6 aun si el llamante admite J = 2. -/
theorem conservaLlegada (lam cara fuera σ : ℝ) (h : LlegaTres 2) : LeyLlegadaFis Λlazos lam cara fuera σ := by
  intro M hM
  obtain ⟨a,ha,H⟩ := h M hM
  refine ⟨a,ha,fun α hα hα' J hJ b hb hb1 => ?_⟩
  have hc : Cerca 2 J 3 b := simetria (i:=J) (j:=2) (k:=3) (cola hb hb1 hJ.1)
  obtain ⟨r,hr,hf⟩ := cambiaCorte hc (M:=M) (α:=α) (H α hα hα' b hb hb1)
  refine ⟨r,hr,fun ρ hρ hr' hs => ?_⟩
  obtain ⟨m₀,hm₀⟩ := hf ρ hρ hr' hs
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨C,hC,N,hN⟩ := hm₀ m hm
  refine ⟨C,1,hC,one_pos,N,?_⟩
  intro n hn h0 π z hz hd hco hba
  refine ampliar (hN n hn h0 π z hz hd hco hba) ?_
  rw [sub_self,abs_zero,zero_add]
  exact (by simpa only [mul_one,← mul_div_assoc] using
    (mul_le_mul_of_nonneg_left (pisoCoste (J:=J) h0 lam cara σ 1) hC))


/-- Tasas prescritas. Si el umbral admite J=2 se conserva esa obligación en la fila.
En la llegada el corte J=2 siempre basta. -/
theorem mismasTasasIff {lam cara fuera σ : ℝ}
    (hl : 0 < lam) (hc : 0 < cara) (hf : 0 < fuera) :
    (LeyPasoFis Λlazos lam cara fuera σ ∧ LeyLlegadaFis Λlazos lam cara fuera σ) ↔
      FilaComun ∧ IntegralTres ∧ (Suficiente 2 2 lam cara fuera σ → FilaFirmada 2) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨f,i⟩ := comunFisicaIff.mp ⟨lam,cara,fuera,σ,hl,hc,hf,h₁,h₂⟩
    exact ⟨f,i,fun hj => (firmaIff localUniforme 2).mp (deRecorte h₁ hj)⟩
  · rintro ⟨f,i,h₂⟩
    obtain ⟨hp,ha⟩ := tasasIff.mp (comunFisicaIff.mpr ⟨f,i⟩)
    refine ⟨?_,conservaLlegada lam cara fuera σ ha⟩
    intro J hJ b hb hb1
    by_cases he : J = 2
    · subst J
      exact aRecorte ((firmaIff localUniforme 2).mpr (h₂ hJ)) hb hb1
    have hj : 3 ≤ J := by have := hJ.1; omega
    have hu : FilaCuarta J := cambiaFila (i:=3) (j:=J)
      (fun _ h₁ h₂' => simetria (i:=J) (j:=3) (k:=4) (cola h₁ h₂' hj)) hp
    exact aRecorte hu hb hb1

theorem entradasIff :
    (LeyTasasFisicas ∧ LeyFilasEstacionarias) ↔
      FilaComun ∧ IntegralTres ∧ MallaBandas := by
  rw [comunFisicaIff,mallaBandasIff,and_assoc]

/-- Conclusión condicional para el predictor físico original. -/
theorem c2Comun (hf : FilaComun) (hi : IntegralTres) (hm : MallaBandas) :
    ObjetivoFinal :=
  c2Fisico (comunFisicaIff.mpr ⟨hf,hi⟩) (mallaBandasIff.mpr hm)


/-- Para c₂ basta una sola condición de malla. El límite conjunto no
requiere que las dos filas tengan desarrollos separados. -/
theorem entradasUnidasIff :
    (LeyTasasFisicas ∧ ∃ x y : ℝ, DiferenciaSegunda x y) ↔
      FilaComun ∧ IntegralTres ∧ MallaUnida := by
  rw [comunFisicaIff,conjuntaIff,and_assoc]

theorem c2Unido (hf : FilaComun) (hi : IntegralTres) (hm : MallaUnida) :
    ObjetivoFinal := by
  obtain ⟨ht,x,y,h⟩ := entradasUnidasIff.mpr ⟨hf,hi,hm⟩
  exact ⟨x + salto 1,y + salto 2,ReinasTramo.identifica ht h⟩

end
end ReinasTasas
