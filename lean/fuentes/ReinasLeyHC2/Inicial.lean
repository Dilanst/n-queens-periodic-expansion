import ReinasLeyHC2.InicialCuentas
import BlancoSinPesoYVacanciasDelLleno
namespace ReinasLeyHC2
open ReinasDiscrepancia ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad
  ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n p : ℕ}

theorem inicialEnIntervalos {ι κ : Type} [Fintype κ] [DecidableEq κ]
    {S : Finset ι} {I : ι → κ} {F : κ → ℝ} (hn : 0 < n)
    (h : ∀ k, TramoInicial n (indiceInicial S I k).card (F k)) :
    errorPart S I n F ≤ (Fintype.card κ:ℝ) * (2/n) := by
  unfold errorPart
  calc
    _ ≤ ∑ _k : κ, (2:ℝ)/n := sum_le_sum fun k _ => (tramoInicial hn (h k)).1
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- Dos usos sucesivos del control de HC2 sobre un producto.
Los factores de cada intervalo tienen módulo a lo sumo uno. -/
theorem inicialCuatroPesos (hn : 0 < n) {P L : Fin p → ℝ}
    (h : ∀ i, |P i - L i| ≤ 2/n ∧ |P i| ≤ 1 ∧ |L i| ≤ 1) (u : Caja p) :
    |productoInicial P u - productoInicial L u| ≤ 8/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have par (i j : Fin p) := ArticuloA.Historias.variacion_del_producto
    (h i).1 (h j).1 (h j).2.1 (h i).2.2 (by positivity)
  have cota {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (ArticuloA.Historias.variacion_del_producto
    (par (u.1 false) (u.1 true)) (par (u.2 false) (u.2 true))
    (cota (h _).2.1 (h _).2.1) (cota (h _).2.2 (h _).2.2)
    (by positivity)).trans_eq (by ring)

/-- El producto de los cuatro histogramas se usa antes del descarte.
El coste de las excepciones queda exclusivamente en inicioVacio. -/
theorem inicialCajas {D : DatosTC n} {π : OrdenFila n} {z : Posicion n} {L : Fin D.p → ℝ}
    (hn : 0 < n) (H : MallaInicial D π z L) (T : Patron) :
    sinDescartar D T ≤ 8*(D.p:ℝ)^4/n := by
  have hc : (univ : Finset (Caja D.p)).card = D.p^4 := by
    simp [Caja,Fintype.card_fun] <;> ring
  unfold sinDescartar errorPart
  calc
    _ ≤ ∑ _u : Caja D.p, (8:ℝ)/n := by
      refine sum_le_sum fun u _ => ?_
      rw [histogramaInicial,H.cajaUnidad]
      exact inicialCuatroPesos hn (fun i => tramoInicial hn (H.histograma i)) u
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow];ring

theorem precioInicial : LeyPrecioInicial := by
  intro n D π z L hn H
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hv : fraccion n 0 = 1 := by simp [fraccion,hn.ne']
  have hm : marginal D π 0 z ≤ 4*(D.p:ℝ)/n := by
    unfold marginal
    rw [hv]
    refine (inicialEnIntervalos hn H.marginales).trans_eq ?_
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hf : ∀ j ∈ lineas n, activaTC D π 0 z j ≤ 2*(D.p:ℝ)/n := by
    intro j hj
    unfold activaTC
    split
    next hc =>
      rw [hv]
      refine (inicialEnIntervalos hn (H.axial j hj hc)).trans_eq ?_
      rw [Fintype.card_fin]
      ring
    next hc =>
      have hg := le_of_not_gt hc
      have hu : objetivo (D.oblicua j) 1 = (D.oblicua j).l := by
        funext i
        unfold objetivo
        ring
      unfold difLinea
      rw [hv,hu]
      refine (inicialEnIntervalos hn (H.oblicuas j hj hg)).trans ?_
      rw [Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.tamano j hj hg))
        (by positivity)).trans_eq (by ring)
  exact (inicioVacio D π z hn (by positivity) hm (inicialCajas hn H) hf).trans_eq (by ring)
end
end ReinasLeyHC2
