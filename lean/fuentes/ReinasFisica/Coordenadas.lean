import ReinasRetorno
import Mathlib.Analysis.Normed.Lp.PiLp

/-! En lugar de elegir coordenadas independientes para dos márgenes se
parametriza su subespacio de masas iguales por la masa compleja de los sitios.
El paso al menor usa exactamente el orden de libres y prolonga. -/
namespace ReinasFisica.Coordenadas
open Finset Metric ReinasExtraccion
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 2000
variable {s : ℕ} {U : Finset (Fin s × Fin s)} {c K : ℝ}

abbrev Sit (s : ℕ) := Fin s × Fin s
abbrev E (s : ℕ) := PiLp 1 (fun _ : Sit s => ℂ)
abbrev Campo (s : ℕ) := Fin s → E s → ℂ

def atomo (e : Sit s) : E s :=
  (WithLp.equiv 1 (Sit s → ℂ)).symm (fun j => if j = e then 1 else 0)

def borra (U : Finset (Sit s)) : E s := ∑ e ∈ U, atomo e

theorem unitario (e : Sit s) : ‖atomo e‖ = 1 := by
  rw [PiLp.norm_eq_of_L1]
  change (∑ j : Sit s, ‖(if j = e then 1 else 0 : ℂ)‖) = 1
  simp [apply_ite norm]

theorem tam (U : Finset (Sit s)) : ‖borra U‖ ≤ U.card := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [unitario]

theorem coordenada (z : E s) (e : Sit s) :
    AnalyticAt ℂ (fun x : E s => x e) z :=
  (PiLp.proj (𝕜:=ℂ) 1 (fun _ : Sit s => ℂ) e).analyticAt z

theorem extraccion (U : Finset (Sit s)) (a : Sit s → ℂ) :
    (∑ e : Sit s, borra U e * a e) = ∑ e ∈ U, a e := by
  have hv (e : Sit s) : borra U e = ∑ x ∈ U, if e = x then (1:ℂ) else 0 := by
    exact map_sum (PiLp.proj (𝕜:=ℂ) 1 (fun _ : Sit s => ℂ) e) atomo U
  simp_rw [hv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp

def masa (z : E s) := ∑ e : Sit s, z e
def eje (f : Sit s → Fin s) (z : E s) (i : Fin s) :=
  ∑ e : Sit s, if f e = i then z e else 0

theorem igual (f : Sit s → Fin s) (z : E s) :
    (∑ i, eje f z i) = masa z := by
  unfold eje masa
  rw [sum_comm]
  simp

theorem variacion (f : Sit s → Fin s) (z : E s) :
    (∑ i, ‖eje f z i‖) ≤ ‖z‖ := by
  unfold eje
  refine (sum_le_sum fun i _ => norm_sum_le _ _).trans_eq ?_
  rw [sum_comm, PiLp.norm_eq_of_L1]
  refine sum_congr rfl fun e _ => ?_
  simp [apply_ite norm]

theorem masa_borra (U : Finset (Sit s)) : masa (borra U) = U.card := by
  simpa [masa] using extraccion U (fun _ => 1)

def izq (U : Finset (Sit s)) (i : Fin (s-(U.image Prod.fst).card)) : Fin s :=
  (libres (U.image Prod.fst) i).val

def der (h : ejesLibres U) (i : Fin (s-(U.image Prod.fst).card)) : Fin s :=
  prolonga h (izq U i)

theorem vivos (h : ejesLibres U) :
    s - (U.image Prod.fst).card = s - U.card := by
  rw [card_image_of_injOn h.1]

theorem margen (h : ejesLibres U) (a : Fin s → ℂ) :
    (∑ i, a (izq U i)) = (∑ i, a i) - ∑ e : Sit s, borra U e * a e.1 := by
  rw [extraccion U (fun e => a e.1)]
  let S := U.image Prod.fst
  have hi : (∑ e ∈ U, a e.1) = ∑ i ∈ S, a i := (sum_image h.1).symm
  have hc : (∑ i, a (izq U i)) = ∑ i ∈ Sᶜ, a i := by
    calc
      _ = ∑ i : ↥(Sᶜ), a i.val := (libres S).sum_comp (fun i => a i.val)
      _ = _ := sum_attach _ a
  rw [hi,hc,eq_sub_iff_add_eq,add_comm,sum_add_sum_compl]

theorem margenDer (h : ejesLibres U) (a : Fin s → ℂ) :
    (∑ i, a (der h i)) = (∑ i, a i) - ∑ e : Sit s, borra U e * a e.2 := by
  have hm := margen h (fun j => a (prolonga h j))
  rw [Equiv.sum_comp (prolonga h) a,extraccion U (fun e => a (prolonga h e.1))] at hm
  rw [extraccion U (fun e => a e.2)]
  refine hm.trans (congrArg (fun z : ℂ => (∑ i, a i)-z) ?_)
  exact sum_congr rfl fun e he => congrArg a (prolonga_en h e he)

/-- Signo de los exponentes con los que se reconstruye el menor a partir de D'. -/
def S (a b : Campo s) (z : E s) : ℂ :=
  (∑ e : Sit s, z e * (a e.1 z + b e.2 z)) -
    ((∑ i, a i z) + (∑ j, b j z))

theorem fisica (a b : Campo s) (h : ejesLibres U) :
    (∑ i, -(a (izq U i) (borra U)).re) + (∑ j, -(b (der h j) (borra U)).re) =
      (S a b (borra U)).re := by
  have hc : -(∑ i, a (izq U i) (borra U)) - (∑ i, b (der h i) (borra U)) =
      S a b (borra U) := by
    rw [margen h (fun j => a j (borra U)),margenDer h (fun j => b j (borra U)),S]
    simp only [mul_add,sum_add_distrib]
    ring
  rw [← hc,Complex.sub_re,Complex.neg_re,Complex.re_sum,Complex.re_sum,
    sum_neg_distrib,sum_neg_distrib,sub_eq_add_neg]

theorem analitica {a b : Campo s} (ha : ∀ i, AnalyticOnNhd ℂ (a i) (ball 0 (c*s)))
    (hb : ∀ i, AnalyticOnNhd ℂ (b i) (ball 0 (c*s))) :
    AnalyticOnNhd ℂ (S a b) (ball 0 (c*s)) := by
  intro z hz
  unfold S
  exact (univ.analyticAt_sum (f:=fun e : Sit s => fun x : E s => x e * (a e.1 x + b e.2 x))
    (fun e _ => (coordenada z e).mul ((ha _ z hz).add (hb _ z hz)))).sub
    ((univ.analyticAt_sum (f:=a) (fun i _ => ha i z hz)).add
      (univ.analyticAt_sum (f:=b) (fun i _ => hb i z hz)))

theorem cota {z : E s} {a b : Campo s} (hz : ‖z‖ ≤ (s:ℝ)) (hk : 0 ≤ K)
    (ha : ∀ i, ‖a i z‖ ≤ K) (hb : ∀ i, ‖b i z‖ ≤ K) :
    ‖S a b z‖ ≤ (4*K)*s := by
  have h (u : Campo s) (hu : ∀ i, ‖u i z‖ ≤ K) :
      ‖∑ i, u i z‖ ≤ (s:ℝ)*K := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hu i)).trans_eq ?_)
    simp
  have h' : ‖∑ e : Sit s, z e * (a e.1 z + b e.2 z)‖ ≤ (s:ℝ)*(K+K) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ e : Sit s, ‖z e‖*(K+K) := by
        refine sum_le_sum fun e _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (ha _) (hb _)))
          (norm_nonneg _)
      _ = ‖z‖*(K+K) := by rw [←sum_mul, PiLp.norm_eq_of_L1]
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (by positivity)
  unfold S
  exact (norm_sub_le _ _).trans ((add_le_add h'
    ((norm_add_le _ _).trans (add_le_add (h a ha) (h b hb)))).trans_eq (by ring))

end
end ReinasFisica.Coordenadas
