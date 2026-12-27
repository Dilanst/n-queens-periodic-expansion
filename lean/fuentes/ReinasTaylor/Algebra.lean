import ReinasTaylor.EnunciadosAlgebra

namespace ReinasTaylor
open Set Finset

variable {a b c d x u v : ℝ} {f g F G : ℝ → ℝ}

theorem fija (a b t x : ℝ) : Pend a b (fun _ => t) x 0 := by
  intro ε he
  exact ⟨1,one_pos,fun y _ _ => by simp; positivity⟩

theorem recta (a b x t : ℝ) : Pend a b (fun y => y - t) x 1 := by
  intro ε he
  refine ⟨1, one_pos, ?_⟩
  intro y _ _
  rw [show y-t-(x-t)-1*(y-x)=0 by ring, abs_zero]
  positivity

theorem Pend.suma (hf : Pend a b f x u) (hg : Pend a b g x v) :
    Pend a b (fun y => f y + g y) x (u+v) := by
  intro ε he
  obtain ⟨r, hr, ef⟩ := hf (ε/2) (by positivity)
  obtain ⟨s, hs, eg⟩ := hg (ε/2) (by positivity)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro y hy h
  rw [show f y + g y - (f x + g x) - (u+v)*(y-x) =
    f y - f x - u*(y-x) + (g y - g x - v*(y-x)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add
    (ef y hy (le_min_iff.mp h).1) (eg y hy (le_min_iff.mp h).2)).trans (by linarith))

theorem Pend.resta (hf : Pend a b f x u) (hg : Pend a b g x v) :
    Pend a b (fun y => f y - g y) x (u-v) := by
  have hn : Pend a b (fun y => -g y) x (-v) := by
    intro ε he
    obtain ⟨r,hr,h⟩ := hg ε he
    refine ⟨r,hr,fun y hy h' => ?_⟩
    rw [show -g y - -g x - -v*(y-x) = -(g y - g x - v*(y-x)) by ring, abs_neg]
    exact h y hy h'
  simpa only [sub_eq_add_neg] using hf.suma hn

theorem Pend.por (prod : LeyProducto) (hf : Pend a b f x u) (t : ℝ) :
    Pend a b (fun y => t*f y) x (t*u) := by
  simpa only [zero_mul,zero_add] using prod (fija a b t x) hf

theorem Deriva.recorte (h : Deriva a b f g) (hl : a ≤ c) (hr : d ≤ b) :
    Deriva c d f g := by
  have sub (y : ℝ) (hy : y ∈ Icc c d) : y ∈ Icc a b := ⟨hl.trans hy.1,hy.2.trans hr⟩
  intro z hz ε he
  obtain ⟨r,hr',t⟩ := h z (sub z hz) ε he
  exact ⟨r,hr',fun y hy => t y (sub y hy)⟩

theorem Deriva.suma (h : Deriva a b f g) (h' : Deriva a b F G) :
    Deriva a b (fun y => f y + F y) (fun y => g y + G y) :=
  fun z hz => (h z hz).suma (h' z hz)

theorem Deriva.resta (h : Deriva a b f g) (h' : Deriva a b F G) :
    Deriva a b (fun y => f y - F y) (fun y => g y - G y) :=
  fun z hz => (h z hz).resta (h' z hz)

theorem Deriva.por (prod : LeyProducto) (h : Deriva a b f g) (t : ℝ) :
    Deriva a b (fun y => t*f y) (fun y => t*g y) :=
  fun z hz => (h z hz).por prod t

theorem barrerasCon (cmp : LeyComparar) : LeyBarreras := by
  intro a b f g u v hab hf hu h ha hb
  have p := cmp hab (hu.suma hf) (fun z hz => by
    have hl := (abs_le.mp (h z hz)).1
    linarith)
  have q := cmp hab (hu.resta hf) (fun z hz => sub_nonneg.mpr (abs_le.mp (h z hz)).2)
  rw [ha,hb] at p q
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem potDer (prod : LeyProducto) (a b t : ℝ) (r : ℕ) :
    Deriva a b (fun y => (y-t)^(r+1)) (fun y => ((r+1:ℕ):ℝ)*(y-t)^r) := by
  induction r with
  | zero =>
    intro x _
    simpa using recta a b x t
  | succ r ih =>
    intro x hx
    have h := prod (ih x hx) (recta a b x t)
    dsimp only
    rw [show ((↑(r+1+1:ℕ)):ℝ)*(x-t)^(r+1) =
      ((↑(r+1:ℕ)):ℝ)*(x-t)^r * (x-t) + (x-t)^(r+1)*1 by
        push_cast
        rw [pow_succ]
        ring]
    simpa only [pow_succ _ (r+1)] using h

theorem monCon (prod : LeyProducto) : LeyMon := by
  intro a b r t
  have h := (potDer prod a b t r).por prod (1/(Nat.factorial (r+1):ℝ))
  have hm : mon (r+1) t = (fun y : ℝ => 1/(Nat.factorial (r+1):ℝ)*(y-t)^(r+1)) := by
    funext y
    unfold mon
    ring
  have hg : mon r t = (fun y : ℝ =>
      1/(Nat.factorial (r+1):ℝ)*((↑(r+1:ℕ):ℝ)*(y-t)^r)) := by
    funext y
    unfold mon
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hpos : 0 < (Nat.factorial r:ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hpos' : 0 < (↑(r+1:ℕ):ℝ) := by positivity
    field_simp
    ring
  rw [hm,hg]
  exact h

theorem poliCon (prod : LeyProducto) : LeyPoli := by
  intro a b F j r x
  have eg (s : ℕ) : Deriva a b
      (fun y => ∑ k ∈ range s, F (j+(k+1)) x * mon (k+1) x y)
      (fun y => ∑ k ∈ range s, F (j+(k+1)) x * mon k x y) := by
    induction s with
    | zero => simpa using (show Deriva a b (fun _ => 0) (fun _ => 0) from fun y _ => fija a b 0 y)
    | succ s ih =>
      simp only [sum_range_succ]
      exact ih.suma ((monCon prod a b s x).por prod _)
  have cc : Deriva a b (fun _ => F j x) (fun _ => 0) := fun y _ => fija a b _ y
  have hp : poli F j (r+1) x = fun y =>
      (∑ k ∈ range (r+1), F (j+(k+1)) x * mon (k+1) x y) + F j x := by
    funext y
    unfold poli
    rw [sum_range_succ']
    simp only [mon, mul_div_assoc, Nat.add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  have hp' : poli F (j+1) r x = fun y =>
      (∑ k ∈ range (r+1), F (j+(k+1)) x * mon k x y) + 0 := by
    funext y
    simp only [poli,mon,mul_div_assoc,add_zero]
    exact sum_congr rfl (fun k _ => by rw [show j+1+k=j+(k+1) by omega])
  rw [hp,hp']
  exact (eg (r+1)).suma cc

end ReinasTaylor
