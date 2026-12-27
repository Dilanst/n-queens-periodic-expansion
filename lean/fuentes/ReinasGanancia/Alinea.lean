import ReinasGanancia.EnunciadosPuente

namespace ReinasGanancia
open ReinasTaylor Set

/-- Las paredes de cada una de las cuatro coordenadas admiten un mismo
refinamiento en el parámetro de la sección. El factor puede depender
del orden p, pero queda fijado antes de escoger la celda. -/
theorem alinea : LeyAlinea := by
  intro g L hl tab p
  let m : ℕ := 12^p
  have hm : 0 < m := by unfold m; positivity
  have hm' : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have Alcombina {s t u v : ℝ} (h : Racional s t) (h' : Racional u v) :
      Racional (s-u) (t-v) ∧ Racional (s+u) (t+v) := by
    obtain ⟨a,b,d,hd,rfl,rfl⟩ := h
    obtain ⟨e,f,k,hk,rfl,rfl⟩ := h'
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    constructor
    · refine ⟨a*k-e*d, b*k-f*d, d*k, mul_pos hd hk, ?_, ?_⟩ <;>
        push_cast <;> field_simp <;> ring
    · refine ⟨a*k+e*d, b*k+f*d, d*k, mul_pos hd hk, ?_, ?_⟩ <;>
        push_cast <;> field_simp

  -- En el caso no constante se despeja el nivel z. Si D es múltiplo
  -- de m*a, el punto de cruce tiene numerador entero con denominador D.
  let Alraices (D : ℤ) (s t : ℝ) : Prop :=
    s = 0 ∨ ∀ z : ℤ, ∃ k : ℤ, (m:ℝ)*(s*((k:ℝ)/D)+t) = z
  have Alfactor {s t : ℝ} (h : Racional s t) :
      ∃ q : ℤ, 0 < q ∧ ∀ D : ℤ, 0 < D → q ∣ D → Alraices D s t := by
    obtain ⟨a,b,d,hd,hs,ht⟩ := h
    by_cases ha : a = 0
    · refine ⟨1, one_pos, fun _ _ _ => Or.inl ?_⟩
      simp [hs, ha]
    have hma : (m:ℤ)*a ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hm.ne') ha
    refine ⟨|(m:ℤ)*a|, abs_pos.mpr hma, ?_⟩
    intro D hD hdiv
    obtain ⟨r, hr⟩ := (abs_dvd _ _).mp hdiv
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
    have hr' : (D:ℝ) = (m:ℝ)*a*r := by exact_mod_cast hr
    right
    intro z
    let k : ℤ := (z*d-(m:ℤ)*b)*r
    refine ⟨k, ?_⟩
    have cod : (m:ℝ)*a*((k:ℝ)/D) = (z:ℝ)*d-(m:ℝ)*b := by
      rw [← mul_div_assoc, div_eq_iff hD'.ne']
      unfold k
      push_cast
      rw [hr']
      ring
    calc
      _ = ((m:ℝ)*a*((k:ℝ)/D) + (m:ℝ)*b)/d := by rw [hs, ht]; ring
      _ = _ := by rw [cod, sub_add_cancel, mul_div_cancel_right₀ _ hd'.ne']

  -- Dos extremos consecutivos no pueden separar estrictamente una raíz.
  -- El uso de min y max incluye las secciones de orientación inversa.
  have Alcelda {s t : ℝ} {l r D : ℤ} (i : ℤ) (hD : 0 < D) (h : Alraices D s t)
      (hi : ∀ x ∈ Icc ((i:ℝ)/D) (((i+1:ℤ):ℝ)/D), s*x+t ∈ Icc (l:ℝ) r) :
      ArgumentoLimpio m ((i:ℝ)/D) (((i+1:ℤ):ℝ)/D) s t l r := by
    let a := (i:ℝ)/D
    let b := ((i+1:ℤ):ℝ)/D
    let f := fun x : ℝ => s*x+t
    have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
    have hab : a ≤ b := div_le_div_of_nonneg_right
      (by exact_mod_cast (show i ≤ i+1 by omega)) hD'.le
    have ha : f a ∈ Icc (l:ℝ) r := hi a ⟨le_rfl, hab⟩
    have hb : f b ∈ Icc (l:ℝ) r := hi b ⟨hab, le_rfl⟩
    have mono : Monotone f ∨ Antitone f := by
      rcases le_total 0 s with hs | hs
      · exact Or.inl (fun _ _ hxy => add_le_add (mul_le_mul_of_nonneg_left hxy hs) le_rfl)
      · exact Or.inr (fun _ _ hxy => add_le_add (mul_le_mul_of_nonpos_left hxy hs) le_rfl)
    refine ⟨min (f a) (f b), max (f a) (f b), le_min ha.1 hb.1, min_le_max,
      max_le ha.2 hb.2, ?_, ?_⟩
    · intro z
      rcases h with hs | h
      · simp only [f, hs, zero_mul, zero_add, min_self, max_self]
        exact le_total _ _
      obtain ⟨k, hk⟩ := h z
      rw [← hk]
      rcases le_or_gt k i with hki | hik
      · have low : (k:ℝ)/D ≤ a := div_le_div_of_nonneg_right (by exact_mod_cast hki) hD'.le
        rcases mono with hinc | hdec
        · exact Or.inl (mul_le_mul_of_nonneg_left
            (le_min (hinc low) (hinc (low.trans hab))) hm')
        · exact Or.inr (mul_le_mul_of_nonneg_left
            (max_le (hdec low) (hdec (low.trans hab))) hm')
      · have high : b ≤ (k:ℝ)/D := div_le_div_of_nonneg_right
          (by exact_mod_cast (show i+1 ≤ k by omega)) hD'.le
        rcases mono with hinc | hdec
        · exact Or.inr (mul_le_mul_of_nonneg_left
            (max_le (hinc (hab.trans high)) (hinc high)) hm')
        · exact Or.inl (mul_le_mul_of_nonneg_left
            (le_min (hdec (hab.trans high)) (hdec high)) hm')
    · intro x hx
      rcases mono with hinc | hdec
      · exact ⟨(min_le_left _ _).trans (hinc hx.1), (hinc hx.2).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (hdec hx.2), (hdec hx.1).trans (le_max_left _ _)⟩

  obtain ⟨hresta, hsuma⟩ := Alcombina hl.1 hl.2
  obtain ⟨qx, hx, fx⟩ := Alfactor hl.1
  obtain ⟨qy, hy, fy⟩ := Alfactor hl.2
  obtain ⟨qd, hd, fd⟩ := Alfactor hresta
  obtain ⟨qs, hs, fs⟩ := Alfactor hsuma
  let q := qx*qy*qd*qs
  have hq : 0 < q := by unfold q; positivity
  have hD := mul_pos hq g.positivo
  have rx := fx (q*g.D) hD ⟨qy*qd*qs*g.D, by unfold q; ring⟩
  have ry := fy (q*g.D) hD ⟨qx*qd*qs*g.D, by unfold q; ring⟩
  have rd := fd (q*g.D) hD ⟨qx*qy*qs*g.D, by unfold q; ring⟩
  have rs := fs (q*g.D) hD ⟨qx*qy*qd*g.D, by unfold q; ring⟩
  refine ⟨q, hq, ?_⟩
  intro i hi hj
  have gd : (0:ℝ) < g.D := by exact_mod_cast g.positivo
  have qd' : (0:ℝ) < ((q*g.D:ℤ):ℝ) := by exact_mod_cast hD
  have sub : Icc ((i:ℝ)/((q*g.D:ℤ):ℝ)) (((i+1:ℤ):ℝ)/((q*g.D:ℤ):ℝ)) ⊆
      Icc g.iz g.de := by
    apply Icc_subset_Icc
    · have h : (q:ℝ)*g.A ≤ i := by exact_mod_cast hi
      rw [Malla.iz, div_le_div_iff₀ gd qd', Int.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right h gd.le]
    · have h : ((i+1:ℤ):ℝ) ≤ (q:ℝ)*g.C := by
        exact_mod_cast (show i+1 ≤ q*g.C by omega)
      rw [Malla.de, div_le_div_iff₀ qd' gd, Int.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right h gd.le]
  refine ⟨Alcelda i hD rx ?_, Alcelda i hD ry ?_, Alcelda i hD rd ?_, Alcelda i hD rs ?_⟩
  · intro z hz
    simpa only [Int.cast_zero, Int.cast_one] using (tab z (sub hz)).1
  · intro z hz
    simpa only [Int.cast_zero, Int.cast_one] using (tab z (sub hz)).2
  · intro z hz
    obtain ⟨⟨x0,x1⟩, ⟨y0,y1⟩⟩ := tab z (sub hz)
    constructor <;> norm_num <;> linarith only [x0,x1,y0,y1]
  · intro z hz
    obtain ⟨⟨x0,x1⟩, ⟨y0,y1⟩⟩ := tab z (sub hz)
    constructor <;> norm_num <;> linarith only [x0,x1,y0,y1]

end ReinasGanancia
