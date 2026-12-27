import ReinasPaso.FisicoMeta
import ReinasPaso.Casillas
import ReinasPaso.Borrado
import ReinasPaso.Ajuste
import ReinasPaso.Enlace
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem ajuste : LeyAjuste := ajusteDesdeQuita quita
theorem pasoAtomo : LeyPasoAtomo := atomoDesdeQuita quita

theorem inyectaColumna (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) :
    Function.Injective (coloca π t h z) := by
  intro c c' he
  have ht := congrFun he (π ⟨t,h⟩)
  rw [colocaLee,colocaLee] at ht
  exact ht

theorem sumaFisica : LeySumaFisica := by
  intro n D π t h z hz
  rw [enlaceHijo,casillasHijos π t h z hz,sum_image (inyectaColumna π t h z).injOn]

theorem leeColumna (π : OrdenFila n) (p : Pesos n) (t : ℕ) (h : t < n) (z : Posicion n)
    (hz : ParcialLegal π t z) (c : Fin n) (hc : c ∈ columnas π t h z) :
    leePeso π p t (coloca π t h z c) = p t z c := by
  have hy : coloca π t h z c ∈ sigueHijos π t z := by
    rw [casillasHijos π t h z hz]
    exact mem_image_of_mem _ hc
  rw [leePeso,dif_pos h,(mem_filter.mp hy).2,colocaLee]

theorem aristaFisica : LeyAristaFisica := by
  intro n D π p A B K hT hK hK' he
  refine ⟨?_,he.2⟩
  intro t ht z hz hs hf
  have h := ht.trans_le hT
  obtain ⟨hu,ha⟩ := he.1 t h ht z hz hs hf
  rw [casillasHijos π t h z hz]
  constructor
  · rw [sum_image (inyectaColumna π t h z).injOn,←hu]
    exact sum_congr rfl (leeColumna π p t h z hz)
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    rw [leeColumna π p t h z hz c hc,mul_div_assoc]
    exact pasoAtomo (by positivity) hK' (ha c hc)

theorem insumos : LeyInsumos := by
  intro d J lam cara fuera σ h
  obtain ⟨η,C,A,c,d₀,E,L,V,K,N,he,hC,hA,hc,hd,hE,hL,hK,h⟩ := h
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K)
  refine ⟨η,C,A,c,d₀,E,L,V,14*K,N+M,he,hC,hA,hc,hd,hE,hL,by positivity,?_⟩
  intro n hn hp
  obtain ⟨hl,p,U,ha,hr⟩ := h n (by omega) hp
  have hs : K / (n:ℝ) ≤ 1/2 := by
    have hmn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  exact ⟨hl,fun π => leePeso π (p π),U,fun π => aristaFisica hl.2.1.le hK hs (ha π),hr⟩

theorem transferenciaFisica : LeyTransferenciaFisica := by
  intro d J lam cara fuera σ P det M₂ B T E L b hJ hf hi hd hr
  exact transferenciaDos hJ (insumos hf) hi hd hr

theorem limiteFisico : LeyLimiteFisico := by
  intro d J lam cara fuera σ P det M₂ B T E L b x y hJ hf hi hd hr h1 h2
  exact extrae (transferenciaFisica hJ hf hi hd hr) h1 h2

end
end ReinasPaso
