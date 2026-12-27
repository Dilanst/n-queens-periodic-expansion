import ReinasPuente.Tablas
import ReinasEstabilidad.Fisica
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

namespace Malla

def Par (f g B t : ℝ) : Prop :=
  0 ≤ B ∧ |f| ≤ B ∧ |g| ≤ B ∧ |f-g| ≤ B*t

theorem factor {u v B x x' t : ℝ} {f : ℝ → ℝ}
    (h : ReinasTaylor.Cero u v B f) (hx : x ∈ Set.Icc u v) (hy : x' ∈ Set.Icc u v)
    (ha : |x-x'| ≤ t) : Par (f x) (f x') B t :=
  ⟨h.1,h.2.1 x hx,h.2.1 x' hy,
    (h.2.2 x' hy x hx).trans (mul_le_mul_of_nonneg_left ha h.1)⟩

theorem producto {f f' g g' B C t : ℝ} (hf : Par f f' B t) (hg : Par g g' C t) :
    Par (f*g) (f'*g') (2*B*C) t := by
  obtain ⟨hb,h1,h2,h3⟩ := hf
  obtain ⟨hc,h4,h5,h6⟩ := hg
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h1 h4 (abs_nonneg _) hb).trans (by nlinarith)
  · rw [abs_mul]
    exact (mul_le_mul h2 h5 (abs_nonneg _) hb).trans (by nlinarith)
  · calc
      _ = |(f-f')*g + f'*(g-g')| := by congr 1; ring
      _ ≤ |(f-f')*g| + |f'*(g-g')| := abs_add_le _ _
      _ ≤ (B*t)*C + B*(C*t) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3))
          (mul_le_mul h2 h6 (abs_nonneg _) hb)
      _ = _ := by ring

def continuo (P : ReinasTaylor.Perfil) (x y : ℝ) :=
  (P.fila x * P.columna y) * (P.resta (x-y) * P.suma (x+y))

theorem perfilLip {P : ReinasTaylor.Perfil} (h : ReinasGanancia.Fisico P) :
    ∃ L : ℝ, ∀ x y x' y' : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
      x' ∈ Set.Icc (0:ℝ) 1 → y' ∈ Set.Icc (0:ℝ) 1 →
      |continuo P x y - continuo P x' y'| ≤ L * (|x-x'| + |y-y'|) := by
  obtain ⟨R,hr⟩ := h.r
  obtain ⟨C,hc⟩ := h.c
  obtain ⟨D,hd⟩ := h.d
  obtain ⟨A,ha⟩ := h.s
  refine ⟨2*(2*R*C)*(2*D*A),?_⟩
  intro x y u v hx hy hu hv
  have h1 := factor hr hx hu (le_add_of_nonneg_right (abs_nonneg (y-v)))
  have h2 := factor hc hy hv (le_add_of_nonneg_left (abs_nonneg (x-u)))
  have d (i j : ℝ) (hi : i ∈ Set.Icc (0:ℝ) 1) (hj : j ∈ Set.Icc (0:ℝ) 1) :
      i-j ∈ Set.Icc (-1:ℝ) 1 := by
    constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
  have a (i j : ℝ) (hi : i ∈ Set.Icc (0:ℝ) 1) (hj : j ∈ Set.Icc (0:ℝ) 1) :
      i+j ∈ Set.Icc (0:ℝ) 2 := by
    constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
  have h3 := factor hd (d x y hx hy) (d u v hu hv)
    (show |x-y-(u-v)| ≤ |x-u|+|y-v| by
      rw [show x-y-(u-v) = x-u-(y-v) by ring]; exact abs_sub _ _)
  have h4 := factor ha (a x y hx hy) (a u v hu hv)
    (show |x+y-(u+v)| ≤ |x-u|+|y-v| by
      rw [show x+y-(u+v) = x-u+(y-v) by ring]; exact abs_add_le _ _)
  exact (producto (producto h1 h2) (producto h3 h4)).2.2.2
end Malla

theorem muestreoDesdeExacta
    (h : ∀ {n : ℕ}, 0 < n → ∀ X : ReinasEquilibrio.Tabla n,
       ReinasEquilibrio.Exacta X → ∀ i j, tablaRaiz n i j = ReinasEquilibrio.p X i j) :
    LeyTablasRaiz := by
  obtain ⟨F,X,C,hf,_,_,hx⟩ := ReinasEstabilidad.casoFisico
  obtain ⟨c,K,ht⟩ := tablasDesde
  refine ⟨c,K,Malla.continuo F,ht,Malla.perfilLip hf,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  refine ⟨max N 128,?_⟩
  intro n hn i j
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn
  have hp : 0 < n := by omega
  have hp' : 0 < (n:ℝ) := by exact_mod_cast hp
  obtain ⟨hex,_,_,hij⟩ := hx n hn2
  rw [h hp (X n) hex]
  refine (mul_le_mul_of_nonneg_left (hij i j) hp'.le).trans ?_
  have hl := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn1))
  rw [show (n:ℝ)*(C/(n:ℝ)^2) = C/n by field_simp; ring]
  exact (div_le_iff₀ hp').mpr (by linarith)
end
end ReinasPuente
