import ReinasGanancia.EnunciadosSeccion
import ReinasTaylor.Fisica

namespace ReinasGanancia
open Set ReinasTaylor

theorem suaveTrazas : LeySuaveTrazas := by
  intro p a b B
  induction p with
  | zero => exact fun {_} h => h
  | succ p ih =>
    intro f h
    obtain ⟨h0, g, hd, hg⟩ := h
    exact ⟨h0.2.1, g, hd, ih hg⟩

theorem restringeSuave : LeyRestringeSuave := by
  intro p a b c d B
  have base {f : ℝ → ℝ} (h : Cero a b B f) (hl : a ≤ c) (hr : d ≤ b) :
      Cero c d B f := by
    have sub (x : ℝ) (hx : x ∈ Icc c d) : x ∈ Icc a b :=
      ⟨hl.trans hx.1, hx.2.trans hr⟩
    exact ⟨h.1, fun x hx => h.2.1 x (sub x hx),
      fun x hx y hy => h.2.2 x (sub x hx) y (sub y hy)⟩
  induction p with
  | zero => exact fun {_} h => base h
  | succ p ih =>
    intro f h hl hr
    obtain ⟨h0, g, hd, hg⟩ := h
    exact ⟨base h0 hl hr, g, hd.recorte hl hr, ih hg hl hr⟩

/-- En cada paso se separa la primera celda del intervalo restante.
Un segmento limpio queda en alguno de los dos lados del corte, incluso
cuando uno o ambos extremos están exactamente en el punto de división. -/
theorem cotaCampo : LeyCotaCampo := by
  intro m p L R f hm hLR campo
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let cubre := fun a b B : ℝ => ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
    Limpio m c d → Suave c d p B f
  have recorre (n : ℕ) :
      ∀ (i j : ℤ) (a b : ℝ), (L:ℝ) ≤ a → b ≤ (R:ℝ) →
      (m:ℝ)*a = i → (m:ℝ)*b = j → i < j → j-i ≤ (n:ℤ) →
      ∃ B : ℝ, 0 ≤ B ∧ cubre a b B := by
    induction n with
    | zero =>
      intro i j a b _ _ _ _ hij hn
      omega
    | succ n ih =>
      intro i j a b hLa hbR hi hj hij hn
      by_cases ultima : i+1 = j
      · have hab : a ≤ b := by
          apply le_of_mul_le_mul_left _ hm'
          rw [hi, hj]
          exact_mod_cast hij.le
        have limpio : Limpio m a b := by
          intro z
          rw [hi, hj]
          rcases le_or_gt z i with h | h
          · exact Or.inl (by exact_mod_cast h)
          · exact Or.inr (by exact_mod_cast (show j ≤ z by omega))
        obtain ⟨B, hB⟩ := campo a b hLa hab hbR limpio
        exact ⟨B, (baseSuave hB).1, fun _ _ hac _ hdb _ => restringeSuave hB hac hdb⟩
      · let x := ((i+1 : ℤ):ℝ) / m
        have hmx : (m:ℝ)*x = ((i+1 : ℤ):ℝ) := mul_div_cancel₀ _ hm'.ne'
        have hax : a ≤ x := by
          apply le_of_mul_le_mul_left _ hm'
          rw [hi, hmx]
          exact_mod_cast (show i ≤ i+1 by omega)
        have hxb : x ≤ b := by
          apply le_of_mul_le_mul_left _ hm'
          rw [hmx, hj]
          exact_mod_cast (show i+1 ≤ j by omega)
        obtain ⟨B, hB, h1⟩ :=
          ih i (i+1) a x hLa (hxb.trans hbR) hi hmx (by omega) (by omega)
        obtain ⟨C, _, h2⟩ :=
          ih (i+1) j x b (hLa.trans hax) hbR hmx hj (by omega) (by omega)
        refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
        intro c d hac hcd hdb limpio
        rcases limpio (i+1) with hiz | hde
        · have hxc := le_of_mul_le_mul_left (hmx.le.trans hiz) hm'
          exact aumenta (h2 c d hxc hcd hdb limpio) (le_max_right _ _)
        · have hdx := le_of_mul_le_mul_left (hde.trans hmx.ge) hm'
          exact aumenta (h1 c d hac hcd hdx limpio) (le_max_left _ _)
  let i : ℤ := (m:ℤ)*L
  let j : ℤ := (m:ℤ)*R
  have hij : i < j := mul_lt_mul_of_pos_left hLR (by exact_mod_cast hm : (0:ℤ) < m)
  exact recorre (j-i).toNat i j L R le_rfl le_rfl (by simp [i]) (by simp [j])
    hij (by omega)

/-- Los cuatro campos comparten un mayorante antes de elegir las
pendientes. Las dos pendientes oblicuas tienen módulo a lo sumo 2S. -/
theorem seccionesAdmisiblesCon (hr : LeyRegularidad) : LeySeccionesAdmisibles := by
  intro P hP p
  have nivel := hr hP p
  have hm : 0 < (12:ℕ)^p := by positivity
  obtain ⟨X, hX, fx⟩ := cotaCampo hm (by decide : (0:ℤ) < 1) nivel.fila
  obtain ⟨Y, hY, fy⟩ := cotaCampo hm (by decide : (0:ℤ) < 1) nivel.columna
  obtain ⟨D, hD, fd⟩ := cotaCampo hm (by decide : (-1:ℤ) < 1) nivel.resta
  obtain ⟨Q, hQ, fq⟩ := cotaCampo hm (by decide : (0:ℤ) < 2) nivel.suma
  let B := X+Y+D+Q
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro a b S L hab hx hy limpio
  have hS : S ≤ max 1 (2*S) :=
    le_trans (by linarith only [hx, abs_nonneg L.sx] : S ≤ 2*S) (le_max_right _ _)
  have hs : |L.sx| + |L.sy| ≤ max 1 (2*S) :=
    le_trans (by linarith only [hx, hy] : |L.sx| + |L.sy| ≤ 2*S) (le_max_right _ _)
  have rama {s t C : ℝ} {l r : ℤ} {f : ℝ → ℝ}
      (hs' : |s| ≤ max 1 (2*S)) (hC : C ≤ B)
      (hc : ∀ c d : ℝ, (l:ℝ) ≤ c → c ≤ d → d ≤ (r:ℝ) →
        Limpio (12^p) c d → Suave c d p C f)
      (ha : ArgumentoLimpio (12^p) a b s t l r) :
      Rama a b p B (max 1 (2*S)) f s t := by
    obtain ⟨c, d, hl, hcd, hr', hmalla, him⟩ := ha
    exact ⟨hs', c, d, suaveTrazas (aumenta (hc c d hl hcd hr' hmalla) hC), him⟩
  refine ⟨hab, hB, le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact rama (hx.trans hS) (by unfold B; linarith only [hY, hD, hQ]) fx limpio.fila
  · exact rama (hy.trans hS) (by unfold B; linarith only [hX, hD, hQ]) fy limpio.columna
  · exact rama ((abs_sub _ _).trans hs) (by unfold B; linarith only [hX, hY, hQ]) fd limpio.resta
  · exact rama ((abs_add_le _ _).trans hs) (by unfold B; linarith only [hX, hY, hD]) fq limpio.suma

theorem seccionesCon (hr : LeyRegularidad) : LeySecciones := by
  intro P hP p S
  obtain ⟨B, _, had⟩ := seccionesAdmisiblesCon hr hP p
  refine ⟨precio p B (max 1 (2*S)), ?_⟩
  intro a b L hab hx hy limpio
  exact fisica (had hab hx hy limpio)

theorem seccionCon (hr : LeyRegularidad) : LeySeccion := by
  intro P p a b L hP hab limpio
  obtain ⟨M, hM⟩ := seccionesCon hr hP p (max |L.sx| |L.sy|)
  exact ⟨M, hM hab (le_max_left _ _) (le_max_right _ _) limpio⟩

end ReinasGanancia
