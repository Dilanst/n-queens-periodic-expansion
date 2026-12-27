import ReinasOperador.EnunciadosProducto
import ReinasOperador.Hilbert
import ReinasOperador.SeccionH

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia

theorem productoHJ : LeyParHJ := by
  intro E _ _ N R P δ M B eq h hd hb est var
  let T := costeHilbert δ M B
  have hm := h.1
  have ht : 0 ≤ T := by unfold T costeHilbert; positivity
  refine ⟨hm,ht,est.jota,?_⟩
  intro x y
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (bordes x j).1 (bordes y j).1)
  · intro j a b hab dom free
    have c1 (z : Linea) (hz : z = x ∨ z = y) :
        Cero a b M (fun t => N.H z (j,t)) := by
      rw [eq]
      apply h.2.2 z j a b hab
      apply (bordes z j).2 a b hab
      intro t hh
      apply free t
      rcases hz with rfl|rfl
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ hh
    have c2 : Cero a b (T+M+390*M*T) (fun t => N.J (j,t) y) := by
      refine ⟨by positivity,fun z _ => (est.jota _ _).trans (show T ≤ _ by
        have : 0 ≤ 390*M*T := by positivity
        linarith),?_⟩
      have corr := (lipHilbert N (D:=390*M) (a:=a) (b:=b) (fun z => (j,z)) est
        (fun s hs t ht => var j s t (dom s hs) (dom t ht)) y).1
      intro s hs t hu
      have u := (c1 y (Or.inr rfl)).2.2 s hs t hu
      have v := corr s hs t hu
      change |N.H y (j,t) - N.H y (j,s)| ≤ _ at u
      rw [N.simH y (j,t),N.simH y (j,s)] at u
      change |correccion N (j,t) y - correccion N (j,s) y| ≤ 390*M*T*|t-s| at v
      have aux := mul_nonneg ht (abs_nonneg (t-s))
      unfold correccion at v
      rw [abs_le] at u v
      simp only
      apply abs_le.mpr
      constructor <;> linarith
    have hp := productoSuave (p:=0) (c1 x (Or.inl rfl)) c2
    simp only [zero_add, pow_one] at hp
    exact (show Cero a b (precioHJ M T) (parHJ N x y j) from hp).2.2
  · intro j z
    unfold parHJ
    rw [abs_mul]
    exact mul_le_mul (show |N.H x (j,z)| ≤ M by rw [eq]; exact h.2.1 _ _) (est.jota _ _) (abs_nonneg _) hm

end ReinasOperador
