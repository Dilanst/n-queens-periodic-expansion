import ReinasC2Avance

/-! Identidad del menor complementario. El cociente se calcula antes de
multiplicar por las entradas prescritas. Esto permite incluir sitios de
peso cero sin introducir ninguna división por el peso de la familia. -/
namespace ReinasC2Gamma.Menor
open Finset ReinasExtraccion ReinasRecorte ReinasCierreDos
open ReinasEmpareja.Local (Sitio)
open ReinasRetorno
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

variable {s : ℕ} {M : Fin s → Fin s → ℝ}

/-- La razón factorial de la carta forma parte de la identidad exacta,
antes de aproximar los dos permanentes normalizados. -/
theorem normalizado {U : Finset (Sitio s)} (he : ejesLibres U) (hs : 0 < s)
    {D : Fin (s-(U.image Prod.fst).card) → Fin (s-(U.image Prod.fst).card) → ℝ}
    (a b : Fin (s-(U.image Prod.fst).card) → ℝ)
    (hk : 0 < s-(U.image Prod.fst).card)
    (h : ∀ i j, menor (U.image Prod.fst) (prolonga he) M i j =
      (((s-(U.image Prod.fst).card : ℕ) : ℝ) / s * Real.exp (a i) * Real.exp (b j)) *
        D i j) :
    UnionFisica.factor M U =
      (Real.exp ((∑ i, a i) + ∑ j, b j) * Cociente.razon s (s-(U.image Prod.fst).card)) *
        (Hhoja D / Hhoja M) := by
  rw [UnionFisica.factor,dif_pos he]
  exact Cociente.normaliza hs hk (Nat.sub_le _ _) a b h

/-- Los errores de los dos extremos se combinan sin usar un logaritmo
del cociente ni cancelar el producto de las entradas prescritas. -/
theorem desdeExtremos {U : Finset (Sitio s)} (he : ejesLibres U) (hs : 0 < s)
    {S F G g₀ ε : ℝ} (hε : ε ≤ 1/2)
    (hBase : ∃ y : ℝ, |y| ≤ ε ∧ Hhoja M = Real.exp g₀ * (1+y))
    (hMenor : Cociente.datos (menor (U.image Prod.fst) (prolonga he) M) s S F G ε) :
    ∃ δ : ℝ, |δ| ≤ 4*ε ∧
      UnionFisica.factor M U = Real.exp (S+F+G-g₀) * (1+δ) := by
  obtain ⟨D,a,b,x,hk,_,h,hS,hF,hx,hD⟩ := hMenor
  obtain ⟨y,hy,hM⟩ := hBase
  obtain ⟨δ,hδ,eq⟩ := Cociente.relativo hx hy hε
  refine ⟨δ,hδ,?_⟩
  rw [normalizado he hs a b hk h,hS,← hF,hD,hM,
    mul_div_mul_comm,eq,Real.exp_sub,Real.exp_add,Real.exp_add]
  ring

theorem exponente (S G G₀ : ℂ) (F : ℝ) :
    S.re + F + G.re - G₀.re = (S+G-G₀).re + F := by
  rw [Complex.sub_re,Complex.add_re]
  ring

variable {ζ B d : ℝ} {A : Finset (Sitio s)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- El término factorial se mantiene separado de las dos funciones
analíticas de la carta. -/
def valor (P : Menores.Carta A M ζ B d E) (U : Finset (Sitio s)) : ℝ :=
  let x := ∑ i ∈ U, P.t i
  (P.S x + P.G x - P.G 0).re + Menores.ajuste s U

theorem identidad (P : Menores.Carta A M ζ B d E) {U : Finset (Sitio s)}
    (hs : 0 < s) (hε : B*Real.exp (-(s/d)) ≤ 1/2)
    (hu : U ⊆ A) (he : ejesLibres U) (hj : (U.card:ℝ) < ζ*s) :
    ∃ δ : ℝ, |δ| ≤ 4*B*Real.exp (-(s/d)) ∧
      UnionFisica.factor M U = Real.exp (valor P U) * (1+δ) := by
  obtain ⟨δ,hδ,eq⟩ := desdeExtremos he hs hε P.base (P.menorFisico U hu he hj)
  refine ⟨δ,by rw [mul_assoc 4 B]; exact hδ,?_⟩
  rw [eq,exponente,valor]

open Metric ReinasFisica
open ReinasFisica.Coordenadas (Campo borra vivos)

/-- En coordenadas físicas se conserva el mismo campo en todas las
caras. Sólo son necesarias las comparaciones de la base y del menor. -/
theorem fisica {a b : Campo s} {H W : Coordenadas.E s → ℂ} {c L : ℝ}
    {U : Finset (Sitio s)} (hs : 0 < s) (hm : ∀ i j, 0 ≤ M i j)
    (hc : 0 < c) (hc' : c ≤ 1) (hz : ζ ≤ c)
    (hg : Gamma.Carta H W (c*s) L) (hcomp : Vivos.Compara M a b H A ζ L B d)
    (hε : B*Real.exp (-(s/d)) ≤ 1/2)
    (hu : U ⊆ A) (he : ejesLibres U) (hj : (U.card:ℝ) < ζ*s) :
    ∃ δ : ℝ, |δ| ≤ 4*B*Real.exp (-(s/d)) ∧
      UnionFisica.factor M U = Real.exp
        ((Coordenadas.S a b (borra U) + Gamma.campo H W (borra U) -
          Gamma.campo H W 0).re + Menores.ajuste s U) * (1+δ) := by
  have h0 : 0 ∈ ball (0 : Coordenadas.E s) (c*s) := mem_ball_self (by positivity)
  have hBase := Gamma.relativo hg h0 (Gamma.noNeg hm) hcomp.1
  obtain ⟨hU,ht⟩ := Vivos.corto hc' hz hj
  obtain ⟨x,hx,hD⟩ := Gamma.relativo hg ht (Gamma.noNeg (Vivos.positiva hm he))
    (hcomp.2 U hu he hj)
  have hMenor : Cociente.datos (menor (U.image Prod.fst) (prolonga he) M)
      s (Coordenadas.S a b (borra U)).re (Menores.ajuste s U)
      (Gamma.campo H W (borra U)).re (B*Real.exp (-(s/d))) :=
    ⟨Vivos.matriz M a b he,Vivos.ejeA a U,Vivos.ejeB b he,x,
      by rw [vivos he]; omega, Nat.sub_le _ _,Vivos.escala M a b he hU,
      Coordenadas.fisica a b he,Vivos.factor he hU,hx,hD⟩
  obtain ⟨δ,hδ,eq⟩ := desdeExtremos he hs hε hBase hMenor
  refine ⟨δ,by rw [mul_assoc 4 B]; exact hδ,?_⟩
  rw [eq,exponente]

end
end ReinasC2Gamma.Menor
