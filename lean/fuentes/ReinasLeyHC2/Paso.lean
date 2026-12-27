import ReinasLeyHC2.PasoMeta
import ReinasLeyHC2.Ley

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset ArticuloA.Historias
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {Ω X ι : Type} {D : Niveles Ω X} {T t : ℕ} {x : X}

theorem origenVisible (h : Coherente D T) : llegaHC D 0 D.raiz := by
  by_contra hn
  have h0 := h.1 (fun u => if u = D.raiz then 1 else 0)
  rw [if_pos rfl] at h0
  have hz : (∑ y ∈ D.nivel 0, D.peso y * (if D.leer y = D.raiz then 1 else 0)) = 0 := by
    apply sum_eq_zero
    intro y hy
    by_cases he : D.leer y = D.raiz
    · have he' : D.peso y = 0 := by
        by_contra hne
        exact hn ⟨y,hy,hne,he⟩
      rw [he',zero_mul]
    rw [if_neg he,mul_zero]
  exact zero_ne_one (hz.symm.trans h0)

theorem caudalPos (h : Coherente D T) (ht : t < T) (hx : llegaHC D t x) :
    0 < caudalHC D t x := by
  obtain ⟨a,ha,hw,he⟩ := hx
  have eq := h.2 t ht (fun u => if u = x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at eq
  unfold caudalHC fibraHC
  rw [sum_filter,eq]
  have hp : 0 < (if D.leer a = x then D.peso a else 0) := by
    rw [if_pos he]
    exact pos_iff_ne_zero.mpr hw
  exact hp.trans_le (single_le_sum (f:=fun y => if D.leer y = x then D.peso y else 0)
    (fun _ _ => zero_le _) ha)

theorem recorre (h : Coherente D T) (l : List X)
    (hl : transicionesDeCamino (nucleo D) t x l)
    (ht : t + l.length ≤ T) (hx : llegaHC D t x) :
    ∀ k ≤ l.length, llegaHC D (t+k) (estadoTrasPrefijo x l k) := by
  induction l generalizing t x with
  | nil =>
    intro k hk
    have hk' : k = 0 := by simpa using hk
    subst k
    exact hx
  | cons y l ih =>
    obtain ⟨⟨w,hw⟩,hy⟩ := hl
    rw [List.length_cons] at ht
    obtain ⟨u,hu,hn,_,he⟩ := leySoporte D t x (caudalPos h (by omega) hx).ne' (w,y) hw
    have hy' : llegaHC D (t+1) y := ⟨u,hu,hn,he⟩
    intro k hk
    cases k with
    | zero => exact hx
    | succ k =>
      rw [estadoTrasPrefijo,show t + k.succ = t+1+k by omega]
      rw [List.length_cons] at hk
      exact ih hy (by omega) hy' k (by omega)

theorem llegaUltimo (l : List X) (x : X) :
    estadoTrasPrefijo x l l.length = ultimoHC x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

theorem leyRutaVisible : LeyRutaVisible := by
  intro Ω X D T h a ha
  obtain ⟨hl,he⟩ := rutas_siguen_su_ley (nucleo D) 0 T D.raiz a ha
  constructor
  · exact he ▸ llegaUltimo a.2 D.raiz
  intro t ht
  simpa only [Nat.zero_add] using recorre h a.2 hl (by omega) (origenVisible h) t (by omega)

theorem leyMediaReal : LeyMediaReal := by
  intro Ω X D t x f
  let p := fun y => (f y).toNNReal
  let q := fun y => (-f y).toNNReal
  have hh (y : X) : (p y : ℝ) - q y = f y := by
    dsimp only [p,q]
    rcases le_total 0 (f y) with hp | hn
    · rw [Real.coe_toNNReal _ hp,Real.toNNReal_of_nonpos (neg_nonpos.mpr hp),
        NNReal.coe_zero,sub_zero]
    · rw [Real.toNNReal_of_nonpos hn,NNReal.coe_zero,Real.coe_toNNReal _ (neg_nonneg.mpr hn),
        zero_sub,neg_neg]
  have h1 (g : X → ℝ≥0) :
      (caudalHC D t x : ℝ) * ((avg masas (nucleo D t x) g : ℝ≥0) : ℝ) =
      ∑ y ∈ fibraHC D t x, (D.peso y : ℝ) * (g (D.leer y) : ℝ) := by
    rw [← NNReal.coe_mul,caudalHC,leyFibra,NNReal.coe_sum]
    simp only [NNReal.coe_mul]
  have es := media_sub (nucleo D t x) p q
  simp only [hh] at es
  change media (nucleo D t x) f =
      ((avg masas (nucleo D t x) p : ℝ≥0) : ℝ) - ((avg masas (nucleo D t x) q : ℝ≥0) : ℝ) at es
  rw [es,mul_sub,h1,h1,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by rw [← mul_sub,hh]

theorem leyDeriva : LeyDeriva := by
  intro Ω X ι D n T malo F Δ A B α ρ hc h i t ht x hx f
  have hp : 0 < caudalHC D t x := caudalPos hc ht hx
  have hp' : 0 < (caudalHC D t x : ℝ) := by exact_mod_cast hp
  have bound (a : ℝ≥0 × X) (ha : a ∈ nucleo D t x) : |f a.2| ≤ B := by
    obtain ⟨y,hy,hn,he,ha'⟩ := leySoporte D t x hp.ne' a ha
    have aux := h.salto i t ht y hy hn
    rw [he,ha'] at aux
    exact aux
  constructor
  · apply le_of_mul_le_mul_left _ hp'
    nth_rw 1 [← abs_of_pos hp']
    rw [← abs_mul,leyMediaReal]
    exact h.deriva i t ht x hx
  intro a ha
  have ec (z : ℝ) : media (nucleo D t x) (fun _ => z) = z := by
    have mm := media_affine (nucleo D t x) f z 0
    rw [leyNucleo] at mm
    simpa using mm
  have hb : |media (nucleo D t x) f| ≤ B := by
    apply abs_le.mpr
    exact ⟨(ec (-B)).symm.le.trans (media_mono _ _ _ (fun j hj => (abs_le.mp (bound j hj)).1)),
      (media_mono _ _ (fun _ => B) (fun j hj => (abs_le.mp (bound j hj)).2)).trans (ec B).le⟩
  exact (abs_sub _ _).trans ((add_le_add (bound a ha) hb).trans_eq (two_mul B).symm)

end
end ReinasLeyHC2
