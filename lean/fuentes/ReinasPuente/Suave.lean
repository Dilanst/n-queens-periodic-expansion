import ReinasPuente.DerivadaTres
import ReinasPuente.DerivadaD
import ReinasPuente.DerivadaE
import ReinasPuente.DerivadaL
import ReinasPuente.Proyector
import ReinasPuente.Recupera
import ReinasPuente.Inversa
import ReinasPuente.Rama
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

theorem leyInversa : LeyInversa := by
  intro n F h0 hf hd
  exact inversaR h0 hf hd

theorem leyRecupera : LeyRecupera := by
  intro n q P x t hq hp hx ha hb
  exact recupera hq hp hx ha hb

theorem suave : Suavidad := rama leyRecupera leyProyector leyInversa

theorem leyTres : LeyDerivadaTres := by
  intro n hn q v h
  exact derivadaTres hn h

theorem origenSuave : LeyOrigenSuave := by
  intro hr
  filter_upwards [hr,eventually_ge_atTop 1] with n h hn
  refine ⟨?_,localDos hn h⟩
  have he := derivadaE leyTres hn h
  have hd := derivadaD hn h
  have hu := (he.div_const (n:ℝ)).sub (hd.div_const (2*(n:ℝ)))
  change iteratedDeriv 1 (campoJ n) 0 / (Nat.factorial 1 : ℝ) = _
  rw [iteratedDeriv_one]
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold campoJ
  rw [hu.deriv]
  norm_num [Nat.factorial]
  field_simp
  <;> ring

theorem identidadesFisicas : LeyCoefOrigen := origenSuave suave

theorem origenDeReinas : LeyOrigenFilaFisica := coefOrigen identidadesFisicas

end
end ReinasPuente
