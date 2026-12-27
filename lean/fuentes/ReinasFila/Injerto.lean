import ReinasFila.InjertoMeta
import ReinasFila.Cierre
import ReinasFila.Marginal
import ReinasFila.Resto
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

theorem cambioSuma (f g : Vista n → ℝ) (x y : Vista n) :
    cambio (fun v => f v + g v) x y = cambio f x y + cambio g x y := by
  unfold cambio
  ring

theorem filaSuma (X : Proceso n) (π : OrdenFila n) (z : Posicion n) (t : ℕ)
    (f g : Vista n → ℝ) (x : Vista n) :
    (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (fun v => f v + g v) x) r) =
    (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio f x) r) +
    (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio g x) r) := by
  simp only [fila,cambioSuma,mul_add,sum_add_distrib]

theorem injerto : LeyInjerto := by
  intro n J p X D b ρ C c γ U A B F hd hb hr hz hc h
  have card : Fintype.card (Seleccion D × Fin p) = 2 ^ (2 * D.p) * p := by
    rw [Fintype.card_prod,Fintype.card_fin,numeroSignos D]
  let e : Seleccion D × Fin p ≃ Fin (2 ^ (2 * D.p) * p) := Fintype.equivFinOfCardEq card
  let G := fun (i : Fin (2 ^ (2 * D.p) * p)) (v : Vista n) =>
    ejeFirmado D (e.symm i).1 v + F (e.symm i).2 v
  refine ⟨G,?_,?_,?_,?_⟩
  · intro i
    have he : (tablero X b ρ).raiz = ReinasLeyHC2.vista (1 : OrdenFila n) (0,id) := by
      simp [tablero,ReinasLeyHC2.vista]
    unfold G
    rw [(divide D 1 0 id).1]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h.arranque _))
    rw [he]
    exact (encierra D 1 0 id).1 _
  · intro π t ht z hl hs
    obtain ⟨s,he⟩ := (encierra D π t z).2
    obtain ⟨i,hi⟩ := h.domina π t ht z hl hs
    refine ⟨e (s,i),?_⟩
    simp only [G,Equiv.symm_apply_apply,he,(divide D π t z).1]
    exact (add_le_add le_rfl hi).trans (le_abs_self _)
  · intro i π t ht z hl hs ha r hk k ht'
    have hn : t < n := ht.trans_le (Nat.sub_le _ _)
    unfold G
    rw [cambioSuma]
    exact (abs_add_le _ _).trans (add_le_add
      (saltoMarginal D _ π hn z r k hk ht') (h.salto _ π t ht z hl hs ha r hk k ht'))
  intro i π t ht z hl hs ha
  have hp := (hz.interior π t ht.le z hl (by rw [hd]; linarith)).1
  obtain ⟨hd',_,hp'⟩ := divide D π t z
  have hu : marginal D π t z ≤ totalTC D π t z := hd'.symm ▸ le_add_of_nonneg_right hp'
  unfold G
  rw [filaSuma,add_mul,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.deriva _ π t ht z hl hs ha))
  exact (cotaMarginal (X:=X) hb ht hp D hc _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))

theorem sinMargenACasillas : LeySinMargen := by
  intro X b ρ J lam cara fuera σ hf hx
  obtain ⟨hb,_,hr,η,C,d₀,E,L,M,ι,γ,δ,U,N,_,_,_,_,_,_,_,_,_,ha,hf⟩ := hf
  obtain ⟨A,B,K,P,N₀,hA,hB,hK,hx⟩ := hx
  obtain ⟨Z,hZ⟩ := umbrales (K:=388) hr ha
  refine ⟨1/b + A,4 + B,2 ^ (2 * P) * K,P,N+N₀+Z,by positivity,by positivity,by positivity,?_⟩
  intro n hn hp
  obtain ⟨D,hh⟩ := hf n (by omega) hp
  obtain ⟨_,hk⟩ := hZ n (by omega) hp
  have hz := zonaFija hh (by simpa only [show (388:ℝ)+6=394 by norm_num] using hk)
  obtain ⟨D',L',p,F,hd,hu,hi,hk',he,hc,hs⟩ := hx n (by omega) hp
  obtain ⟨G,hG⟩ := injerto hd hb hr hz hc hs
  refine ⟨D',L',_,G,hd,hu,hi,?_,he,hG⟩
  rw [Nat.cast_mul,Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*D'.p ≤ 2*P))
    hk' (by positivity) (by positivity)

end
end ReinasFila
