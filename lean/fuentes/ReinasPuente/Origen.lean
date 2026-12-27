import ReinasPuente.OrigenMeta
import ReinasPuente.Lineas
import ReinasPuente.Tablas
import ReinasPuente.Reduccion
import ReinasEnergia.Variacion
import ReinasCoste.FilasA
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace ReinasPuente
open Filter Finset ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia ReinasDiscrepancia
open ReinasOperador ReinasCoste
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000

variable {n : ℕ}

/-- La brecha física da el signo estricto del determinante en el calibre
fijado por la proyección sobre la diferencia de ejes. -/
theorem detDesdeBrecha {δ : ℝ} {x : Fin n → Fin n → ℝ}
    (h : BrechaFis δ 5 n x) : 0 < (1 + matH n x).det := by
  apply Matrix.PosDef.det_pos
  constructor
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_one, fa_matH_simetrica]
  · intro z hz
    have hz' : ∃ a, z a ≠ 0 := by
      by_contra! hh
      exact hz (funext hh)
    obtain ⟨a,ha⟩ := hz'
    have hv : 0 < ∑ i, z i ^ 2 :=
      sum_pos' (fun i _ => sq_nonneg _) ⟨a,mem_univ a,sq_pos_of_ne_zero ha⟩
    have he : star z = z := by ext i; simp
    rw [he, ← fa_forma_dot]
    exact lt_of_lt_of_le (mul_pos h.1 hv) (h.2.2 z).1

theorem detFisPos : ∀ᶠ n in atTop, 0 < detFis n := by
  obtain ⟨c,K,N,hN⟩ := tablasDesde
  obtain ⟨δ,_,hb⟩ := brechaFis c K
  filter_upwards [puntoEnRaiz, eventually_ge_atTop N, eventually_ge_atTop 1] with n hq he hn
  have hmass : (fun e => masaPoisson n (raiz n) (enumera (atomos n (raiz n)) e)) =
      puntoEscala n (raiz n) 0 := funext (fp_pesoEnumera n (raiz n) _)
  have heq : detFis n = (matrizW n (raiz n) (masaPoisson n (raiz n))).det := by
    rw [matrizW,hmass]
    rfl
  have hx : (fun i j : Fin n => tablaRaiz n i j / n) = casillaRaiz n :=
    funext fun i => funext fun j => divideTabla hn i j
  rw [heq,identificaW hn hq, Matrix.det_submatrix_equiv_self, ← hx]
  exact detDesdeBrecha (hb n _ hn (hN n he hn))

/-- Reindexación del potencial en las cuatro familias originales. La
constante de escala log n se incorpora sólo a la fila. -/
theorem potencialOrigen (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    ∃ w : ℕ → ℝ, ∀ i j : Fin n, Real.log (tablaRaiz n i j) =
      (Real.log n + w i.val) + w (n + j.val) + w (2*n + (idD i j).val) +
        w (4*n + (idA i j).val) := by
  obtain ⟨v,hv⟩ := (puntoElegido hq).estacion
  let w : ℕ → ℝ := fun a => if h : a ∈ raiz n then v ((raiz n).equivFin ⟨a,h⟩) else 0
  have hw (i : Fin (raiz n).card) : w (enumera (raiz n) i) = v i := by
    simp [w,enumera]
  refine ⟨w,fun i j => ?_⟩
  obtain ⟨a,ha⟩ := enum_ex ((ReinasTrayecto.celda i j).mpr (todaCelda i j))
  have hs : (inc n (raiz n) a).image (enumera (raiz n)) = cuatro i j :=
    (soporte n (raiz n) a).1.trans ha
  have hp : masaPoisson n (raiz n) (cuatro i j) =
      Real.exp (∑ b ∈ cuatro i j, w b) := by
    rw [← hs, sum_image (fun i _ j _ hij => enum_iny _ hij)]
    rw [hs,← ha]
    change pesoAtomos n (raiz n) _ _ = _
    rw [fp_pesoEnumera]
    simp only [hw]
    simpa [ReinasMascara.lectura] using hv a
  have h1 : i.val ∉ ({n+j.val,2*n+(idD i j).val,4*n+(idA i j).val} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]; omega
  have h2 : n+j.val ∉ ({2*n+(idD i j).val,4*n+(idA i j).val} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]; omega
  have h3 : 2*n+(idD i j).val ∉ ({4*n+(idA i j).val} : Finset ℕ) := by
    simp only [mem_singleton]; omega
  rw [tablaRaiz,hp, Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    cuatro,sum_insert h1,sum_insert h2,sum_insert h3,sum_singleton]
  ring

/-- La tangente nula basta como testigo algebraico. Las tres expresiones
simplificadas por variacion son independientes de la tangente elegida. -/
theorem variacionOrigen (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    ∃ u : Variacion n, u.p = tablaRaiz n := by
  obtain ⟨w,hw⟩ := potencialOrigen hn hq
  exact ⟨⟨tablaRaiz n,fun _ _ => 0,fun i => Real.log n + w i.val,
    fun j => w (n+j.val),fun d => w (2*n+d.val),fun a => w (4*n+a.val),
    hw,fun _ => by simp,fun _ => by simp⟩,rfl⟩

theorem masaOrigen (hn : 0 < n) {u : Variacion n} (hu : u.p = tablaRaiz n) (i j : Fin n) :
    (if cuatro i j ⊆ raiz n then masaPoisson n (raiz n) (cuatro i j) else 0) =
      1 / (n:ℝ) * u.p i j := by
  rw [if_pos (todaCelda i j),hu,← divideTabla hn i j,div_eq_inv_mul,one_div]

theorem segundoOrigen (hn : 0 < n) {u : Variacion n} (hu : u.p = tablaRaiz n) :
    M₂fis n = segundoFisico (1/(n:ℝ)) u := by
  rw [M₂fis,← fo_sumaCasillas]
  change (∑ i : Fin n, ∑ j : Fin n,
    (if cuatro i j ⊆ raiz n then masaPoisson n (raiz n) (cuatro i j) else 0)^2) = _
  simp only [masaOrigen hn hu,segundoFisico,mediaCelda,mediaLinea,mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

theorem coefOrigen (h : LeyCoefOrigen) : LeyOrigenFilaFisica := by
  filter_upwards [h,detFisPos,puntoEnRaiz,eventually_ge_atTop 1] with n he hd hq hn
  obtain ⟨u,hu⟩ := variacionOrigen hn hq
  have hm := segundoOrigen hn hu
  obtain ⟨hJ,hL,hLL⟩ := he
  obtain ⟨ha,hb,hc,_⟩ := ReinasEnergia.variacion (1/(n:ℝ)) u
  refine ⟨u,rfl,rfl,hd,hm,masaOrigen hn hu,fun _ _ => rfl,?_,?_,hL,?_⟩
  · rw [hJ,ha,hb,hm]; ring
  · simp [Lfis,campoDe,campoL,localEscala,iteratedDeriv_zero]
  · rw [hLL,hc,hm]

end
end ReinasPuente

