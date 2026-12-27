import ReinasOperador.EnunciadosEnlace
import ReinasOperador.Tablero
import ReinasOperador.Red
import ReinasOperador.Cadenas

namespace ReinasOperador
open ReinasExistencia ReinasGanancia

theorem cotaLista : LeyLista := by
  intro ι _ _ h B E G J hh ht hB he hg hj s d
  induction s with
  | nil => intro _ i j; simp [sumaCampo,precioLista]
  | cons t s ih =>
    intro hd i j
    have h0 := cotaPalabra hh ht hB he hg hj t.2 (hd t (by simp)).1 i j
    have ha : |terminoMatriz h E G J t i j| ≤ B*(6*B)^(t.2.length-1) := by
      unfold terminoMatriz
      split <;> simpa using h0
    have hb := ih (fun u hu => hd u (List.mem_cons_of_mem _ hu)) i j
    simp only [sumaCampo,precioLista,List.map_cons,List.sum_cons,Matrix.add_apply]
    exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem controlEnlace : LeyEnlace := by
  rintro n p B C u v hn hB hC ⟨a⟩
  letI := a.fin
  letI := a.dec
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 < 1/(n:ℝ) := by positivity
  have h1 : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by simpa)
  obtain ⟨Y,_,hy,_,err⟩ := a.transf
  have hx : a.X = Y := by
    calc
      a.X = a.X * 1 := (mul_one _).symm
      _ = a.X * (pasoInv (1/(n:ℝ)) a.F * Y) := by rw [hy]
      _ = Y := by rw [← mul_assoc,a.inversa,one_mul]
  have hv : |v| ≤ precioLista B (listaCampo p) := by
    rw [a.corta]
    exact cotaLista hh.le a.tam hB a.hE a.hG a.hJ (cadenasCampo p).1 a.i a.j
  have gap : |u-v| ≤ C*(1/(n:ℝ))^(p+1) := by
    have h := (err a.E a.i a.j).trans
      (mul_le_mul_of_nonneg_right a.cota (by positivity : 0 ≤ (1/(n:ℝ))^(p+1)))
    rw [(cadenasCampo p).2, ← hx] at h
    exact le_trans (le_of_eq (congrArg abs (congrArg₂ (· - ·) a.exacta a.corta))) h
  have hdiff := gap.trans (mul_le_of_le_one_right hC (pow_le_one₀ hh.le h1))
  refine ⟨?_,?_,by simpa only [div_pow, one_pow, mul_one_div] using gap⟩
  · apply le_max_of_le_right
    calc
      |u| = |u-v+v| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hdiff hv)
  · exact le_max_of_le_right (hv.trans (le_add_of_nonneg_left hC))

theorem trasladoRed : LeyTraslado := by
  intro ι β S s w f g d p N L A B C hL hA hB hC ht hd
  have h : RedAcotada S s w f g d p N L A (techo p B C) C := by
    refine ⟨hL,hA,le_max_left _ _,hC,ht,?_⟩
    intro n hn hp i hi
    obtain ⟨hw,link⟩ := hd n hn hp i hi
    exact ⟨hw,fun k hk => controlEnlace hp hB hC (link k hk)⟩
  exact ⟨h,arbolRed h⟩

end ReinasOperador
