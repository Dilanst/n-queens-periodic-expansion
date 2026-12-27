import ReinasGanancia.EnunciadosRed

namespace ReinasGanancia
open Set

/-- Se corta en el primer nivel entero posterior a K. Una de las dos
partes queda en la celda [K,K+1] y la otra tiene un nivel menos.
Solo se usa la aditividad cuando el rayo atraviesa el par actual. -/
theorem refinaCon (ord : LeyOrdenRayo) : LeyRefina := by
  intro m a b A P hm limpio borde une u v L R hLR huv hD hoja
  have refl (f : ℝ → ℝ) : Antes a b f f := fun _ _ => le_rfl
  have recorre (n : ℕ) :
      ∀ K : ℤ, L ≤ K → K < R → R-K ≤ (n:ℤ) →
      ∀ c d, Par m a b c d → Antes a b u c → Antes a b d v →
        DentroZ m a b c d A K R → P c d := by
    induction n with
    | zero =>
      intro K _ hK hn
      omega
    | succ n ih =>
      intro K hL hR hn c d par huc hdv datos
      by_cases fin : K+1 = R
      · exact hoja c d par huc hdv K hL hR (by rw [fin]; exact datos)
      obtain ⟨w, hw, sentido⟩ := borde (K+1)
      -- Las dos orientaciones del argumento intercambian los papeles
      -- de la celda inmediata y el intervalo que queda por recorrer.
      have lado (e f : ℝ → ℝ) (hef : Par m a b e f)
          (hce : Antes a b c e) (hfd : Antes a b f d)
          (pos : Antes a b f w ∨ Antes a b w e) : P e f := by
        have hue : Antes a b u e := fun x hx => (huc x hx).trans (hce x hx)
        have hfv : Antes a b f v := fun x hx => (hfd x hx).trans (hdv x hx)
        have sub : DentroZ m a b e f A K R := by
          intro x hx y hy
          exact datos x hx y ⟨(hce x hx).trans hy.1, hy.2.trans (hfd x hx)⟩
        have bajo (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc (e x) (f x),
            (m:ℝ)*A x y ≤ ((K+1:ℤ):ℝ)) : P e f :=
          hoja e f hef hue hfv K hL hR
            (fun x hx y hy => ⟨(sub x hx y hy).1, h x hx y hy⟩)
        have alto (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc (e x) (f x),
            ((K+1:ℤ):ℝ) ≤ (m:ℝ)*A x y) : P e f :=
          ih (K+1) (by omega) (by omega) (by omega) e f hef hue hfv
            (fun x hx y hy => ⟨h x hx y hy, (sub x hx y hy).2⟩)
        rcases pos with hiz | hde
        · rcases sentido with crec | decr
          · exact bajo fun x hx y hy => crec.1 x y (hy.2.trans (hiz x hx))
          · exact alto fun x hx y hy => decr.1 x y (hy.2.trans (hiz x hx))
        · rcases sentido with crec | decr
          · exact alto fun x hx y hy => crec.2 x y ((hde x hx).trans hy.1)
          · exact bajo fun x hx y hy => decr.2 x y ((hde x hx).trans hy.1)
      rcases ord hm limpio par.ini hw with hcw | hwc
      · rcases ord hm limpio hw par.fin with hwd | hdw
        · have iz : Par m a b c w := ⟨par.ini, hw, hcw⟩
          have de : Par m a b w d := ⟨hw, par.fin, hwd⟩
          exact une c w d iz de
            (lado c w iz (refl c) hwd (Or.inl (refl w)))
            (lado w d de hcw (refl d) (Or.inr (refl w)))
        · exact lado c d par (refl c) (refl d) (Or.inl hdw)
      · exact lado c d par (refl c) (refl d) (Or.inr hwc)
  exact recorre (R-L).toNat L le_rfl hLR (by omega) u v huv (refl u) (refl v) hD

end ReinasGanancia
