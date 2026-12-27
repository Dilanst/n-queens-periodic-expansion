import ReinasRefina.Media
import ReinasRefina.Integrales
import ReinasRefina.Respuesta
namespace ReinasRefina.Centros
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

open MeasureTheory
variable {n m : ℕ} {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

theorem areaCodigoHoja (P : Perfil) (hn : 0<n) (j : LineasD n) :
    areaHoja P (lineaFis (lineasHojas hn j)) = areas P j := by
  have hz : (0:ℝ)<n := by exact_mod_cast hn
  rw [areaHoja,if_pos (dominioMuestra hn _),codigoHojas]
  unfold areas areaCodigo deIndice
  let k := enumera (raiz n) j
  by_cases h₀ : enumera (raiz n) j < n
  · simp only [if_pos h₀]; rfl
  by_cases h₁ : enumera (raiz n) j < 2*n
  · simp only [if_neg h₀,if_pos h₁]; rfl
  by_cases h₂ : enumera (raiz n) j < 4*n
  · have he : (((((k:ℤ) - 3*n):ℤ):ℝ))/n = ((k-2*n:ℕ):ℝ)/n-1 := by
      have hk : 2*n ≤ k := Nat.le_of_not_gt h₁
      rw [Nat.cast_sub hk]
      push_cast
      field_simp
      ring
    unfold k at he
    simp only [if_neg h₀,if_neg h₁,if_pos h₂]
    by_cases e : (((enumera (raiz n) j : ℕ) : ℤ) - 3*n)%2 = 0
    · simp only [if_pos e]
      exact congrArg (diferenciaC (perfilPot P 2)) he
    · simp only [if_neg e]
      exact congrArg (diferenciaC (perfilPot P 2)) he
  · have he : (((((k:ℤ) - 4*n):ℤ):ℝ))/n = ((k-4*n:ℕ):ℝ)/n := by
      have hk : 4*n ≤ k := Nat.le_of_not_gt h₂
      rw [Nat.cast_sub hk]
      push_cast; rfl
    unfold k at he
    simp only [if_neg h₀,if_neg h₁,if_neg h₂]
    by_cases e : (((enumera (raiz n) j : ℕ) : ℤ) - 4*n)%2 = 0
    · simp only [if_pos e]
      exact congrArg (sumaC (perfilPot P 2)) he
    · simp only [if_neg e]
      exact congrArg (sumaC (perfilPot P 2)) he

def potencial (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (x : Linea) :=
  ∫ y, funcionRespuesta P N x y ∂tab

theorem lecturaCarga (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio)
    (hn : 0<n) (x : PuntoV n) (i : Fin 4) :
    respuesta P (muestraJ N.J n) (caraFisicaV hn x i) =
      (1/(n:ℝ)) * ∑ j : Etiqueta n hn,
        funcionRespuesta P N (ReinasEnergia.caras x.1 x.2 i) (lineaFis j) := by
  rw [← Equiv.sum_comp (lineasHojas hn)
      (fun j => funcionRespuesta P N (ReinasEnergia.caras x.1 x.2 i) (lineaFis j)),
      respuesta,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [funcionRespuesta,areaCodigoHoja P hn,muestraJ,dif_pos hn,
    Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,muestraInv,Matrix.of_apply,
    fotoCeldaV,mul_assoc]

theorem aproximaCarga (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0<n) (x : PuntoV n) (i : Fin 4),
      |respuesta P (muestraJ N.J n) (caraFisicaV hn x i) -
        potencial P N (ReinasEnergia.caras x.1 x.2 i)| ≤ C/n := by
  obtain ⟨L,B,hl,hb,h⟩ := regularRespuesta hN
  refine ⟨12*L+100*B,by positivity,?_⟩
  intro n hn x i
  have hd := dominioMuestra hn (lineasHojas hn (caraFisicaV hn x i))
  rw [fotoCeldaV] at hd
  obtain ⟨hi,hp,hf⟩ := h _ hd
  rw [lecturaCarga]
  exact reglaHoja hn _ hl hb hi hp hf

theorem cambioPotencial (hN : nucleoFisicoJ P N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} (x : PuntoV n) (y : PuntoV m),
      cerca x y → ∀ i : Fin 4, |potencial P N (ReinasEnergia.caras y.1 y.2 i) -
        potencial P N (ReinasEnergia.caras x.1 x.2 i)| ≤ D/n := by
  obtain ⟨B,hb,hB⟩ := cotaAreaHoja hN.choose
  obtain ⟨_,_,_,_,h⟩ := regularRespuesta hN
  obtain ⟨D,hd,hD⟩ := variacionRespuesta hN hb hB
    (fun y hy => by rw [areaHoja, if_neg hy]) (fun x hx => (h x hx).1)
  refine ⟨6*D,by positivity,?_⟩
  intro n m x y hxy i
  let k := (ReinasEnergia.caras x.1 x.2 i).1
  have hc := hD k _ _ (domPuntoHoja k (geoMedio x.1) (geoMedio x.2))
    (domPuntoHoja k (geoMedio y.1) (geoMedio y.2))
  have he : |potencial P N (centroHoja y k) - potencial P N (centroHoja x k)| ≤
      6*D/(n:ℝ) := by
    exact hc.trans ((mul_le_mul_of_nonneg_left
      ((distanciaPuntoHoja k _ _ _ _).trans (add_le_add hxy.2.1 hxy.2.2)) hd).trans_eq (by ring))
  unfold k at he
  rw [centroCara x i,hojasCarasCentro (parCentroSuma (p:=x) (q:=y) hxy.1) i,centroCara y i] at he
  exact he

theorem cargaConcorde (hN : nucleoFisicoJ P N) :
    Concorde (cargaV P N) := by
  obtain ⟨C,hc,hC⟩ := aproximaCarga hN
  obtain ⟨D,hd,hD⟩ := cambioPotencial hN
  obtain ⟨B,hb,hB⟩ := uniformeCarga hN
  obtain ⟨k,hk⟩ := eventually_atTop.1 hB
  refine ⟨B+4*(C+D+C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hkn t
  obtain ⟨m,he,x,y,hxy⟩ := t
  refine ⟨(hk n hkn x).trans (le_add_of_nonneg_right (by positivity)),
    (hk m (hkn.trans he) y).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  change (n:ℝ)*|cargaV P N n x - cargaV P N m y| ≤ B+4*(C+D+C)
  rw [abs_sub_comm,mul_comm]
  refine le_trans ?_ (le_add_of_nonneg_left hb)
  have hn : 0<n := Nat.zero_lt_of_lt x.1.isLt
  have hm : 0<m := Nat.zero_lt_of_lt y.1.isLt
  have hx : (0:ℝ)<n := by exact_mod_cast hn
  have hmc : C/(m:ℝ) ≤ C/n := div_le_div_of_nonneg_left hc hx (by exact_mod_cast he)
  apply (le_div_iff₀ hx).mp
  have sal {k : ℕ} (hk : 0<k) (z : PuntoV k) : cargaV P N k z =
      ∑ i, respuesta P (muestraJ N.J k) (caraFisicaV hk z i) :=
    sumaCarasV hk z (respuesta P (muestraJ N.J k))
  rw [sal hm y,sal hn x,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc' : (4:ℝ)*(C+D+C)/n = ∑ _ : Fin 4, (C/n+D/n+C/n) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  rw [hc']
  apply sum_le_sum
  intro i _
  have h1 := abs_le.mp ((hC hm y i).trans hmc)
  have h2 := abs_le.mp (hD x y hxy i)
  have h3 := abs_le.mp (hC hn x i)
  rw [abs_le]
  constructor <;> linarith

theorem fisicaConcorde (hN : nucleoFisicoJ P N) :
    Concorde (fun n => pieza P (muestraJ N.J n)) := by
  obtain ⟨C,hc,hC⟩ := cambioAreas hN.choose
  exact comparacionPieza hN ⟨C,hc,fun x y h => hC x y h.2.1 h.2.2⟩ (cargaConcorde hN)

theorem limiteMediaFisica (hN : nucleoFisicoJ P N) :
    ∃ a D : ℝ, Tendsto (mediaBase P N.J) atTop (𝓝 a) ∧
      ∀ᶠ n : ℕ in atTop, |mediaBase P N.J n - a| ≤ D/n :=
  limiteConTasa (fisicaConcorde hN)

theorem estabilidad : ReinasDoble.Fijos.Estable ReinasDoble.Reduccion.media :=
  porMallas (fisicaConcorde fisicoIntegradoC)

end
end ReinasRefina.Centros

