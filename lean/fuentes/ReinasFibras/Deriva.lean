import ReinasFibras.Bloqueos
namespace ReinasFibras.Insercion
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {s : ℕ} {U Y : Atomos} {L R C e : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {z : ℂ} {u : Finset ℕ → ℂ}



variable {P : ℂ → ℂ}

/-- La suma sin cortar con cualquier peso que sólo depende del número
de filas axiales de la selección. -/
def masa (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (F : ℕ → ℂ) (z : ℂ) :=
  ∑ Y ∈ juegos U L, F (cuentaFila R Y) * ReinasExtraccion.pieza P x Y z

def choques (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (F : ℕ → ℂ) (u : Finset ℕ → ℂ) (z : ℂ) :=
  ∑ Y ∈ juegos U L, ReinasExtraccion.pieza P x Y z *
    ∑ e ∈ vetos U L Y, F (cuentaFila R Y + (e ∩ R).card) * u e

theorem derivaPieza (F : ℕ → ℂ) (R : Finset ℕ) {d : ℂ}
    (hx : ∀ e ∈ Y, HasDerivAt (x e) (u e) z) (hp : HasDerivAt P d z) :
    HasDerivAt (fun t => F (cuentaFila R Y) * ReinasExtraccion.pieza P x Y t)
      ((∑ e ∈ Y, ReinasExtraccion.pieza P x (Y.erase e) z * (F (cuentaFila R Y)*u e)) -
        ReinasExtraccion.pieza P x Y z * (F (cuentaFila R Y)*d)) z := by
  have a : HasDerivAt (cambio x Y) (∑ e ∈ Y, cambio x (Y.erase e) z * u e) z :=
    HasDerivAt.finset_prod (f:=fun e t => x e t - x e 0) (f':=u) (u:=Y)
      (fun e he => (hx e he).sub_const _)
  have b := ((hasDerivAt_const z (P 0)).sub hp).cexp
  apply ((a.mul b).const_mul (F (cuentaFila R Y))).congr_deriv
  symm
  simp only [ReinasExtraccion.pieza, sum_mul, mul_add, mul_sum]
  rw [sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

theorem soloChoques (H : FondoAxial U L R C s) (F : ℕ → ℂ)
    (hx : ∀ e ∈ fibrasFila U L, HasDerivAt (x e) (u e) z)
    (hp : HasDerivAt P (∑ e ∈ fibrasFila U L, u e) z)
    (hu : tangente U L R u = 0) :
    HasDerivAt (masa U L R x P F) (-choques U L R x P F u z) z := by
  have h := HasDerivAt.sum (u:=juegos U L) (fun Y hY =>
    derivaPieza (Y:=Y) F R (fun e he => hx e ((seleccionCabe (enJuegos.mp hY)).1 he)) hp)
  apply h.congr_deriv
  symm
  rw [sum_sub_distrib,borra U L (fun Y e =>
    ReinasExtraccion.pieza P x (Y.erase e) z * (F (cuentaFila R Y) * u e)),
    ← sum_sub_distrib,choques,← sum_neg_distrib]
  refine sum_congr rfl fun Y _ => ?_
  have e : (∑ a ∈ disponibles U L Y, ReinasExtraccion.pieza P x ((insert a Y).erase a) z *
      (F (cuentaFila R (insert a Y)) * u a)) =
      ReinasExtraccion.pieza P x Y z *
      (∑ a ∈ disponibles U L Y, F (cuentaFila R Y + (a ∩ R).card) * u a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have he := (mem_filter.mp ha).2.1
    rw [erase_insert he,cuentaFila,sum_insert he,add_comm]
    rfl
  rw [e,← mul_sub,soloVetos H hu,mul_neg]

theorem planoFisico (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ fibrasFila U L, HasDerivAt (x e) (u e) z)
    (hm : ∀ᶠ t in 𝓝 z, Margen U L x t) :
    tangente U L R u = 0 := by
  rw [porMargen]
  apply sum_eq_zero
  intro i hi
  have h := HasDerivAt.sum (u:=ramaFila U L i) (A:=x) (A':=u)
    (fun a ha => hx a (mem_filter.mp ha).1)
  apply h.unique
  exact (hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq
    (hm.mono fun _ h => h i (H.filas hi))

theorem soloFisico (H : FondoAxial U L R C s) (F : ℕ → ℂ)
    (hx : ∀ e ∈ fibrasFila U L, HasDerivAt (x e) (u e) z)
    (hm : ∀ᶠ t in 𝓝 z, Margen U L x t) :
    let y := viva L x
    HasDerivAt (masa U L R y (accion U y) F)
      (-choques U L R y (accion U y) F u z) z := by
  intro y
  have he : accion U y = fun t => ∑ e ∈ fibrasFila U L, x e t := by
    funext t
    simp only [accion,fibrasFila,sum_filter,y,viva]
  apply soloChoques H F _ _ (planoFisico H hx hm)
  · intro a ha
    rw [show y a = x a from activa ha]
    exact hx a ha
  · rw [he]
    exact HasDerivAt.sum hx

theorem nulaEnCero (H : FondoAxial U L R C s) (F : ℕ → ℂ)
    (x : Finset ℕ → ℂ → ℂ) (P : ℂ → ℂ) (u : Finset ℕ → ℂ) :
    choques U L R x P F u 0 = 0 := by
  refine sum_eq_zero fun Y _ => ?_
  rcases Y.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,sinVetos H,sum_empty,mul_zero]
  · have h0 : cambio x Y 0 = 0 := prod_eq_zero ha (sub_self _)
    rw [ReinasExtraccion.pieza,h0,zero_mul,zero_mul]

end
end ReinasFibras.Insercion
