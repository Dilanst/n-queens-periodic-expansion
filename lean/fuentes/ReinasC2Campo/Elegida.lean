import ReinasC2Campo.Potencial
import Mathlib.Analysis.Complex.RealDeriv

/-! Elegimos los campos de Newton antes de activar las caras. Al restringir
la carta a un eje de sitio, el término factorial desaparece por completo. -/
namespace ReinasC2Campo.Elegida
open Finset Filter Metric ReinasC2Gamma ReinasFisica ReinasFisica.Coordenadas
open ReinasC2Gamma.Carta (Datos)
open ReinasC2Campo.Potencial
open ReinasC2Paso.Campo (t mismaCarta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
variable {s : ℕ} {A : Finset (Sit s)} {M : Fin s → Fin s → ℝ}
    {u v : Fin s → ℝ} {C σ ζ B d : ℝ}

/-- La selección de Carta.existe con la ecuación del punto fijo conservada. -/
theorem existe (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hp : ReinasFisica.Enlace.Fisica A M C σ ζ B d) : ∃ P : Datos A M ζ B d, Ramificada P := by
  obtain ⟨c,δ,L,α,b,R,N,β,hr,hζ,hζ',_,hb,hL,plan,hh⟩ := hp
  have hm := Fisico.deClase he hσ
  obtain ⟨p,f,hf,hrama⟩ := Potencial.construccion hm hr
  obtain ⟨H,W,hg,h0,hU⟩ := hh p f hf
  have hs := he.1.tam
  have hc := hr.c0
  refine ⟨⟨p,f,H,W,c,δ,L,hc,hr.c1,hζ,hb,hL,hf,hg,?_,?_⟩,hrama⟩
  · have hu : ReinasDiscos.Ancla.Clase M (2*C) (1-(1-σ)/2) := by
      refine ⟨hs,by linarith [he.1.uno],fun i j => ⟨(he.1.entrada i j).1,?_⟩,he.1.operador.trans (by linarith)⟩
      linarith [(he.1.entrada i j).2,he.1.uno]
    exact ReinasFisica.Enlace.aplica (k:=s) plan hg (mem_ball_self (by positivity))
      (by omega) le_rfl hu h0
  intro U hu hu' hh'
  have hc' := hh'.trans_le (mul_le_mul_of_nonneg_right hζ' (Nat.cast_nonneg _))
  have hcard : 2 * U.card < s := by exact_mod_cast (show 2 * (U.card:ℝ) < s by linarith)
  exact ReinasFisica.Enlace.aplica (k:=s-(U.image Prod.fst).card) plan hg
    (Vivos.corto hr.c1 hζ hh').2 (by rw [vivos hu']; omega) (Nat.sub_le _ _)
    (Brecha.escala hm hr hf hu' (hh'.trans_le (mul_le_mul_of_nonneg_right hζ
      (Nat.cast_nonneg _)))) (hU U hu hu' hh')


noncomputable def rama (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hp : ReinasFisica.Enlace.Fisica A M C σ ζ B d) :=
  (existe he hσ hp).choose

theorem ecuacion (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hp : ReinasFisica.Enlace.Fisica A M C σ ζ B d) :
    Ramificada (rama he hσ hp) := (existe he hσ hp).choose_spec

variable (P : Datos A M ζ B d)

theorem sinFactorial (i : Sit s) (x : ℝ) :
    interpola (fun j => x * t {i} j) = 0 := by
  refine sum_eq_zero fun U _ => ?_
  by_cases h : U ⊆ {i}
  · rw [diferenciaBaja ((card_le_card h).trans (by simp)),zero_mul]
  obtain ⟨j,hj,hn⟩ := not_subset.mp h
  rw [prod_eq_zero hj (show x*t {i} j = 0 by simp [t,hn]),mul_zero]

theorem unEje (i : Sit s) (x : ℝ) :
    complejo (fun j => x * t {i} j) = (x : ℂ) • borra {i} := by
  apply (WithLp.equiv 1 (Sit s → ℂ)).injective
  funext j
  change ((x * t {i} j : ℝ) : ℂ) = (x:ℂ) * borra {i} j
  rw [Complex.ofReal_mul,mismaCarta]

def grad (μ : ReinasC2Paso.Campo.Vector s) (i : Sit s) (Y : Finset (Sit s)) : ℝ :=
  deriv (fun x : ℝ => eleva P (fun j Z => μ j Z + x*t {i} j) Y) 0

theorem enCero (hr : Ramificada P) (Y : Finset (Sit s)) : eleva P 0 Y = 0 := by
  have h : interpola (fun _ : Sit s => 0) = 0 := by
    simpa only [ReinasC2Paso.Campo.t,ite_false] using
      (interpolaBorrado (s:=s) ∅ (by simp)).trans (nulo s)
  have he : complejo (fun _ : Sit s => 0) = 0 := by
    apply (WithLp.equiv 1 (Sit s → ℂ)).injective
    funext i
    change ((0:ℝ):ℂ) = 0
    exact Complex.ofReal_zero
  change (baseCarta P (complejo (fun _ => 0))).re + interpola (fun _ : Sit s => 0) = _
  rw [he,h,baseCero P hr,Complex.zero_re,add_zero]

theorem gradCero (hs : 0 < s) (hz : 0 < ζ) (i : Sit s) (Y : Finset (Sit s)) :
    grad P 0 i Y = (fderiv ℂ (baseCarta P) 0 (borra {i})).re := by
  let e : ℂ → E s := fun z => z • borra {i}
  have h₁ : HasDerivAt e (borra {i}) ((0:ℝ):ℂ) := by
    simpa using (hasDerivAt_id' ((0:ℝ):ℂ)).smul_const (borra {i})
  have ha := ((baseAnalitica P) 0 (mem_ball_self (by positivity))).differentiableAt.hasFDerivAt
  have h₂ : HasFDerivAt (baseCarta P) (fderiv ℂ (baseCarta P) 0) (e ((0:ℝ):ℂ)) := by
    simpa [e] using ha
  have h₃ := (h₂.comp_hasDerivAt _ h₁).real_of_complex.deriv
  simpa only [grad,eleva,Pi.zero_apply,zero_add,sinFactorial,add_zero,unEje,
    Function.comp_apply,e] using h₃

theorem precioGrad (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hr : Ramificada P) (hz : 0 < ζ) (hb : 0 ≤ B) (p : ℕ) (i : Sit s) :
    ReinasUnion.Norma.precio A Prod.fst p (grad P 0 i) ≤ ((2*B+1)/ζ)/s := by
  have hm := Fisico.deClase he hσ
  rw [show grad P 0 i = fun _ => (fderiv ℂ (baseCarta P) 0 (borra {i})).re from
    funext (gradCero P hm.pos hz i),ReinasCierreDos.Centrado.cte]
  have h := (Complex.abs_re_le_norm _).trans ((fderiv ℂ (baseCarta P) 0).le_opNorm (borra {i}))
  have hx : ‖borra {i}‖ ≤ 1 := by simpa using (tam ({i} : Finset (Sit s)))
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (basePrimera P hm hr hz hb))

end
end ReinasC2Campo.Elegida
