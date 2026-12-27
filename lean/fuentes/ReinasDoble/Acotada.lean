import ReinasDoble.InversaMalla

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

theorem cotaCuatroAreas {P : Perfil} (hp : ReinasGanancia.Fisico P) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ n : ℕ, 0 < n → ∀ p : PuntoV n,
      |cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2)| ≤ U := by
  obtain ⟨B,_,hB⟩ := pesoAcotado hp
  obtain ⟨D,hd,hD⟩ := rectasPot hp 2
  refine ⟨4*B^2+4*D,by positivity,?_⟩
  intro n hn p
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 0 < (n:ℝ) := by positivity
  let r : Fin n → Fin n → ℝ := ReinasEnergia.peso (perfilPot P 2)
  have hf (q : PuntoV n) : |comunesV p q * r q.1 q.2| ≤ comunesV p q * B^2 := by
    have hc : 0 ≤ comunesV p q := by unfold comunesV; positivity
    rw [abs_mul,abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    unfold r
    rw [pesoPot,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB n q.1 q.2) 2
  have hs : |∑ q : PuntoV n, comunesV p q * r q.1 q.2| ≤ 4*n*B^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun q _ => hf q)).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (cupoPorCeldaV p) (sq_nonneg _)
  have hm : |margenContacto r p| ≤ 4*B^2 := by
    rw [margenContacto,abs_mul,abs_of_pos (show 0 < 1/(n:ℝ) by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq
      (by field_simp; ring)
  have ht := abs_sub (margenContacto r p)
    (margenContacto r p - cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2))
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add hm ((errorCuatroAreas hD hn p).trans
    (div_le_self (by positivity) (one_le_pow₀ hn'))))

theorem accionMuestra (hn : 0 < n) {P : Perfil} {X : MatV n} {M D : ℝ}
    (hm : 0 ≤ M) (hd : 0 ≤ D) (hv : ∀ j : LineasD n, |areas P j| ≤ M)
    (hx : Entradas X (D/(n:ℝ))) (p : PuntoV n) :
    |ReinasMetas.Malla.accion X (areas P) p| ≤ 24*D*M := by
  have ht := costeAccion (filasPerfil hn hd hx) hm
    (m:=areas P) (t:=fun _ => 0) (fun j => by simpa only [sub_zero] using hv j) p
  have hz : ReinasMetas.Malla.accion X (fun _ => 0) p = 0 := by
    simp [ReinasMetas.Malla.accion]
  rw [hz,sub_zero] at ht
  exact ht.trans_eq (by ring)

theorem productoAbsoluto {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem restaAbsoluta {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x-y| ≤ a+b := (abs_sub _ _).trans (add_le_add hx hy)

/-- A controla el incremento, D la muestra, B el peso,
M el vector de áreas y U la suma de las cuatro áreas. -/
def costeVariacion (A D B M U : ℝ) :=
  (3*(16*A)+3/2*(4*A))*B^2 + 3/2*(16*A+4*A)*B*U +
    3*costeFactor (9/2) D B*(24*A*M) + 3/2*(16*A+4*A)*B*(24*D*M)

theorem linealAcotado (hn : 0 < n) {P : Perfil} {X Y : MatV n} {A D B M U : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (hy : Entradas Y (A/(n:ℝ)^2)) (hx : Entradas X (D/(n:ℝ)))
    (hr : ∀ i j : Fin n, |ReinasEnergia.peso P i j| ≤ B)
    (hv : ∀ j : LineasD n, |areas P j| ≤ M)
    (hu : ∀ p : PuntoV n, |cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2)| ≤ U)
    (p : PuntoV n) :
    |lineal P X Y p| ≤ costeVariacion A D B M U / n := by
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨hd₀,he₀⟩ := escalaEnlacesV hy p p
  have he : |entradaEscaladaV Y p p| ≤ 16*A/(n:ℝ) :=
    he₀.trans_eq (by field_simp <;> ring)
  have hv₀ : |diagonalEscaladaV Y p| ≤ 4*A/(n:ℝ) :=
    hd₀.trans_eq (by field_simp <;> ring)
  have h₂ : |(3/2:ℝ)| ≤ 3/2 := (abs_of_pos (by norm_num : (0:ℝ) < 3/2)).le
  have h₃ : |(3:ℝ)| ≤ 3 := by norm_num
  have hw := hr p.1 p.2
  have hq : |(ReinasEnergia.peso P p.1 p.2)^2| ≤ B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have t := productoAbsoluto (productoAbsoluto h₂ (restaAbsoluta he hv₀)) hw
  have t₁ := productoAbsoluto
    (restaAbsoluta (productoAbsoluto h₃ he) (productoAbsoluto h₂ hv₀)) hq
  have t₂ := productoAbsoluto t (hu p)
  have t₃ := productoAbsoluto (productoAbsoluto h₃ (cotaFactor hn hd hx hr (9/2) p))
    (cotaAccion hn hm ha hv hy p)
  have t₄ := productoAbsoluto t (accionMuestra hn hm hd hv hx p)
  refine (restaAbsoluta (restaAbsoluta (restaAbsoluta t₁ t₂) t₃) t₄).trans_eq ?_
  unfold costeVariacion
  ring

/-- La variación amplificada tiene una cota independiente del tamaño.
No se exige convergencia de las variaciones por separado. -/
theorem variacionAcotada {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |variacion P N.J n| ≤ C := by
  obtain ⟨A,ha,hA⟩ := precioIncremento hN
  obtain ⟨D,hd,hD⟩ := precioMuestra hN
  obtain ⟨B,hb,hB⟩ := pesoAcotado hN.choose
  obtain ⟨M,hm,hM⟩ := cotaAreas hN.choose
  obtain ⟨U,hu,hU⟩ := cotaCuatroAreas hN.choose
  let C := costeVariacion A D B M U
  refine ⟨C,by unfold C costeVariacion costeFactor; positivity,?_⟩
  filter_upwards [hA,hD,eventually_ge_atTop 1] with n hy hx hn
  have hp : (0:ℝ) < n := by positivity
  let g := lineal P (muestraJ N.J n) (incremento P N.J n)
  have ht : ∀ p, |g p| ≤ C/(n:ℝ) :=
    linealAcotado hn ha hd hm hy hx (hB n) (hM n hn) (hU n hn)
  have hs := cotaPromedioPlano hn (g:=g) (f:=fun _ => 0) (B:=C/(n:ℝ))
    (fun p => by rw [sub_zero]; exact ht p)
  have hz : promedioPlano (fun _ : PuntoV n => 0) = 0 := by simp [promedioPlano]
  rw [hz,sub_zero] at hs
  rw [variacion,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hs hp.le).trans_eq (by field_simp)

theorem variacionDiv {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    Tendsto (fun n : ℕ => variacion P N.J n / n) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := variacionAcotada hN
  have h0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hc] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)

end
end ReinasDoble.Inversa
