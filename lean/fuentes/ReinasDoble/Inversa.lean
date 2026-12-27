import ReinasMetas.MallaPerfil

namespace ReinasDoble.Inversa
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {n : ℕ}

/-- Corrección con los dos factores exteriores en el orden de la inversa.
U = −(H+J+hHJ) conserva el signo del defecto de cuadratura. -/
def correccion {ι : Type} [Fintype ι] (h : ℝ) (H J : Matrix ι ι ℝ) :=
  let U := -(ReinasOperador.compone h H J)
  U + ReinasOperador.encadena h J U

theorem abreUno {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (H J : Matrix ι ι ℝ) :
    ReinasOperador.regular h H J 1 = J + correccion h H J := by
  simp only [ReinasOperador.regular,ReinasOperador.serie,correccion,ReinasOperador.compone,ReinasOperador.encadena,mul_zero,smul_zero,
    add_zero,add_assoc]

def costeSalto (T C : ℝ) := |costeCampo T C 0 0 0| + |costeCampo T C 0 0 1|

/-- Se compara con la misma inversa matricial en ambas aproximaciones. -/
theorem precioCorreccion {ι : Type} [Fintype ι] [DecidableEq ι]
    {J H : Matrix ι ι ℝ} {h T C : ℝ}
    (hh : 0 < h) (hl : h ≤ 1) (hc : Muestreo H J h T C) :
    Entradas (correccion h H J) (costeSalto T C * h) := by
  obtain ⟨X,hx,_,_,he⟩ := hc 0
  obtain ⟨Y,_,hy,_,hf⟩ := hc 1
  have eq : X = Y := by
    calc
      _ = X * (pasoInv h H * Y) := by rw [hy,mul_one]
      _ = Y := by rw [← mul_assoc,hx,one_mul]
  subst Y
  intro i j
  let x := (pasoInv h (0 : Matrix ι ι ℝ) - X) i j / h
  have h₀ : |x + J i j| ≤ costeCampo T C 0 0 0 * h := by
    simpa only [ReinasOperador.campo,ReinasOperador.regular,ReinasOperador.serie,ReinasOperador.compone,ReinasOperador.encadena,
      mul_zero,smul_zero,add_zero,Matrix.sub_apply,Matrix.zero_apply,zero_sub,
      sub_neg_eq_add,Nat.zero_add,pow_one,x] using he 0 i j
  have h₁ : |x + (J i j + correccion h H J i j)| ≤ costeCampo T C 0 0 1 * h^2 := by
    simpa only [ReinasOperador.campo,abreUno,Matrix.add_apply,Matrix.sub_apply,
      Matrix.zero_apply,zero_sub,sub_neg_eq_add,x] using hf 0 i j
  have ht := abs_sub (x + (J i j + correccion h H J i j)) (x + J i j)
  rw [← add_assoc,add_sub_cancel_left] at ht
  rw [← add_assoc] at h₁
  unfold costeSalto
  rw [add_mul,add_comm]
  refine ht.trans (add_le_add (h₁.trans ?_) (h₀.trans ?_))
  · exact mul_le_mul (le_abs_self _) (by rw [sq]; exact mul_le_of_le_one_right hh.le hl)
      (sq_nonneg _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) hh.le

def muestraJ (J : Linea → Linea → ℝ) (n : ℕ) : MatV n :=
  if hn : 0 < n then
    ((1/(n:ℝ)) • muestraInv (lineaFis (hn:=hn)) J).submatrix (lineasHojas hn) (lineasHojas hn)
  else 0

def incremento (P : Perfil) (J : Linea → Linea → ℝ) (n : ℕ) : MatV n :=
  if hn : 0 < n then
    let h := 1/(n:ℝ)
    let G := mallaPesos hn (ReinasEnergia.peso P)
    let B := muestraInv (lineaFis (hn:=hn)) J
    (h • correccion h G B).submatrix (lineasHojas hn) (lineasHojas hn)
  else 0

theorem abrePerfil (P : Perfil) (J : Linea → Linea → ℝ) (n : ℕ) :
    cortaPerfilV P J n = muestraJ J n + incremento P J n := by
  by_cases hn : 0 < n
  · ext i j
    simp only [cortaPerfilV,muestraJ,incremento,dif_pos hn,abreUno,smul_add,
      Matrix.add_apply,Matrix.submatrix_apply]
  · simp only [cortaPerfilV,muestraJ,incremento,dif_neg hn,zero_add]

theorem precioIncremento {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      Entradas (incremento P N.J n) (A/(n:ℝ)^2) := by
  obtain ⟨δ,_,_,W,M,he,hc,hq,hk,_,⟨k,h⟩,_⟩ := inversaFisica hN.choose
  let T := costeHilbert δ M (3*M)
  let C := costeHJ M T
  have hJ : N.J = W.J := unicaJ hN ⟨hN.choose,he,hc,hq,hk⟩
  refine ⟨costeSalto T C,by unfold costeSalto; positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with n hn h₀
  have hs : 0 < n := by omega
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  have hx : 0 < 1/(n:ℝ) := by positivity
  have hy : 1/(n:ℝ) ≤ 1 := div_le_self zero_le_one hp
  have hr := precioCorreccion hx hy (h n hn hs)
  intro i j
  rw [hJ,incremento,dif_pos hs,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
    pesosPerfil,abs_mul,abs_of_pos hx]
  exact (mul_le_mul_of_nonneg_left (hr _ _) hx.le).trans_eq (by ring)

theorem precioDiferencia {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      Entradas (cortaPerfilV P N.J n - muestraJ N.J n) (A/(n:ℝ)^2) := by
  simpa only [abrePerfil,add_sub_cancel_left] using precioIncremento hN

theorem precioMuestra {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      Entradas (muestraJ N.J n) (B/(n:ℝ)) := by
  obtain ⟨A,ha,hA⟩ := entradasPerfil hN
  obtain ⟨D,hd,hD⟩ := precioDiferencia hN
  refine ⟨A+D,add_nonneg ha hd,?_⟩
  filter_upwards [hA,hD,eventually_ge_atTop 1] with n hx hy hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  intro i j
  have h := hy i j
  rw [Matrix.sub_apply] at h
  have ht := abs_sub (cortaPerfilV P N.J n i j)
    (cortaPerfilV P N.J n i j - muestraJ N.J n i j)
  rw [sub_sub_cancel] at ht
  rw [add_div]
  exact ht.trans (add_le_add (hx i j) (h.trans
    (div_le_div_of_nonneg_left hd (by positivity) (le_self_pow₀ hn' (by decide : (2:ℕ) ≠ 0)))))

theorem margenAcotado (hn : 0 < n) {r : Fin n → Fin n → ℝ} {B : ℝ}
    (hr : ∀ i j, |r i j| ≤ B) (j : LineasD n) : |margen r j| ≤ B^2 := by
  have hp : 0 < (n:ℝ) := by positivity
  let S := univ.filter fun p : PuntoV n => j ∈ soportePuntoV p
  have hc : (S.card : ℝ) ≤ n := by exact_mod_cast cupoPorLineaV j
  have hv : |∑ p ∈ S, (r p.1 p.2)^2| ≤ (n:ℝ)*B^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht (p : PuntoV n) : |(r p.1 p.2)^2| ≤ B^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hr _ _) 2
    refine (sum_le_sum fun p _ => ht p).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  rw [margen,← sum_filter,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq
    (by field_simp)

theorem cotaAreas {P : Perfil} (hp : ReinasGanancia.Fisico P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ j : LineasD n, |areas P j| ≤ M := by
  obtain ⟨B,_,hB⟩ := pesoAcotado hp
  obtain ⟨D,hd,hD⟩ := rectasPot hp 2
  refine ⟨B^2+D,by positivity,?_⟩
  intro n hn j
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht := abs_sub (margen (ReinasEnergia.peso P) j)
    (margen (ReinasEnergia.peso P) j - areas P j)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add (margenAcotado hn (hB n) j)
    ((errorAreas hn hD j).trans (div_le_self hd (one_le_pow₀ hn'))))

theorem cotaAccion (hn : 0 < n) {P : Perfil} {Y : MatV n} {M A : ℝ}
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hv : ∀ j : LineasD n, |areas P j| ≤ M)
    (hy : Entradas Y (A/(n:ℝ)^2)) (p : PuntoV n) :
    |accion Y (areas P) p| ≤ 24*A*M/(n:ℝ) := by
  have hx : Entradas Y (A/(n:ℝ)/n) := by rw [show A/(n:ℝ)/n = A/(n:ℝ)^2 by ring]; exact hy
  have ht := costeAccion (filasPerfil hn (by positivity) hx) hm
    (m:=areas P) (t:=fun _ => 0) (fun j => by simpa only [sub_zero] using hv j) p
  have hz : accion Y (fun _ => 0) p = 0 := by simp [ReinasMetas.Malla.accion]
  rw [hz,sub_zero] at ht
  exact ht.trans_eq (by ring)

/-- Diferencial en X aplicado al incremento Y. Contiene las dos
orientaciones de la contribución que es bilineal en las lecturas. -/
def lineal (P : Perfil) (X Y : MatV n) (p : PuntoV n) :=
  let w := ReinasEnergia.peso P p.1 p.2
  let e := entradaEscaladaV Y p p
  let d := diagonalEscaladaV Y p
  (3*e-3/2*d)*w^2 -
    3/2*(e-d)*w*cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2) -
    3*factorParV (ReinasEnergia.peso P) X p (9/2)*accion Y (areas P) p -
    3/2*(e-d)*w*accion X (areas P) p

def cuadratico (P : Perfil) (Y : MatV n) (p : PuntoV n) :=
  -(3/2:ℝ)*(entradaEscaladaV Y p p - diagonalEscaladaV Y p)*
    ReinasEnergia.peso P p.1 p.2 * accion Y (areas P) p

theorem abrePieza (P : Perfil) (X Y : MatV n) (p : PuntoV n) :
    pieza P (X+Y) p - (pieza P X p + lineal P X Y p) = cuadratico P Y p := by
  have he : entradaEscaladaV (X+Y) p p = entradaEscaladaV X p p + entradaEscaladaV Y p p := by
    simp only [entradaEscaladaV,enlaceV,Matrix.add_apply,sum_add_distrib,mul_add]
  have hd : diagonalEscaladaV (X+Y) p = diagonalEscaladaV X p + diagonalEscaladaV Y p := by
    simp only [diagonalEscaladaV,diagonalLeidaV,Matrix.add_apply,sum_add_distrib,mul_add]
  have hz : accion (X+Y) (areas P) p = accion X (areas P) p + accion Y (areas P) p := by
    simp only [ReinasMetas.Malla.accion,Matrix.add_apply,add_mul,sum_add_distrib]
  simp only [ReinasMetas.Malla.pieza,lineal,cuadratico,factorParV,he,hd,hz]
  ring

theorem abreMedia (P : Perfil) (X Y : MatV n) :
    mediaExterior P (X+Y) - (mediaExterior P X + promedioPlano (lineal P X Y)) =
      promedioPlano (cuadratico P Y) := by
  unfold mediaExterior promedioPlano
  rw [← add_div,← sub_div,← sum_add_distrib,← sum_sub_distrib]
  exact congrArg (fun x : ℝ => x/(n:ℝ)^2) (sum_congr rfl fun p _ => abrePieza P X Y p)

theorem costeCuadratico (hn : 0 < n) {P : Perfil} {Y : MatV n} {M A B : ℝ}
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : ∀ i j : Fin n, |ReinasEnergia.peso P i j| ≤ B)
    (hv : ∀ j : LineasD n, |areas P j| ≤ M)
    (hy : Entradas Y (A/(n:ℝ)^2)) (p : PuntoV n) :
    |cuadratico P Y p| ≤ 720*A^2*B*M/(n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨hd,he⟩ := escalaEnlacesV hy p p
  have ht : |entradaEscaladaV Y p p - diagonalEscaladaV Y p| ≤ 20*A/(n:ℝ) :=
    (abs_sub _ _).trans ((add_le_add he hd).trans_eq (by field_simp; ring))
  have hz := cotaAccion hn hm ha hv hy p
  rw [cuadratico,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 3/2 by norm_num)]
  refine (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3/2)) (hr p.1 p.2)
      (abs_nonneg _) (by positivity)) hz (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem limiteCuadratico {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    Tendsto (fun n : ℕ => (n:ℝ) * promedioPlano (cuadratico P (incremento P N.J n)))
      atTop (𝓝 0) := by
  obtain ⟨A,ha,hA⟩ := precioIncremento hN
  obtain ⟨M,hm,hM⟩ := cotaAreas hN.choose
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  apply sinResiduo
  refine ⟨720*A^2*B*M,by positivity,?_⟩
  filter_upwards [hA,eventually_ge_atTop 1] with n hy hn
  have ht := costeCuadratico hn hm ha hb (hB n) (hM n hn) hy
  have h := cotaPromedioPlano hn (g:=cuadratico P (incremento P N.J n)) (f:=fun _ => 0)
    (B:=720*A^2*B*M/(n:ℝ)^2) (fun p => by rw [sub_zero]; exact ht p)
  simpa only [promedioPlano,sum_const_zero,zero_div,sub_zero] using h

def mediaBase (P : Perfil) (J : Linea → Linea → ℝ) (n : ℕ) :=
  mediaExterior P (muestraJ J n)

def variacion (P : Perfil) (J : Linea → Linea → ℝ) (n : ℕ) :=
  (n:ℝ) * promedioPlano (lineal P (muestraJ J n) (incremento P J n))

theorem restoLineal {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    Tendsto (fun n : ℕ => (n:ℝ)*(mediaExterior P (cortaPerfilV P N.J n) -
      mediaBase P N.J n) - variacion P N.J n) atTop (𝓝 0) := by
  apply (limiteCuadratico hN).congr'
  filter_upwards with n
  rw [abrePerfil,← abreMedia P (muestraJ N.J n)]
  unfold mediaBase variacion
  ring

def mediaReal (n : ℕ) :=
  mediaExterior perfilIntegradoC (cortaPerfilV perfilIntegradoC nucleoIntegradoC.J n)

def dobleLineal (n : ℕ) :=
  2*(n:ℝ)*(mediaBase perfilIntegradoC nucleoIntegradoC.J n -
    mediaBase perfilIntegradoC nucleoIntegradoC.J (2*n)) +
    (2*variacion perfilIntegradoC nucleoIntegradoC.J n -
      variacion perfilIntegradoC nucleoIntegradoC.J (2*n))

/-- La duplicación mantiene las variaciones en ambas mallas con su signo.
Sólo se elimina el producto de dos incrementos. -/
theorem sinCuadratico :
    Tendsto (fun n : ℕ => 2*(n:ℝ)*(mediaReal n - mediaReal (2*n)) - dobleLineal n)
      atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have h := restoLineal fisicoIntegradoC
  have t := (h.const_mul 2).sub (h.comp hd)
  rw [mul_zero,sub_zero] at t
  apply t.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,mediaReal,dobleLineal]
  ring

end
end ReinasDoble.Inversa
