import ReinasGanancia.EnunciadosTira
import ReinasGanancia.Prolonga
import ReinasGanancia.Precio
import ReinasTaylor.Afin
namespace ReinasGanancia
open ReinasTaylor Set
noncomputable section
variable {a b i j k l r s t B : ℝ} {u v f g h F G H : ℝ → ℝ} {p : ℕ}

theorem regIgual (hf : Reg a b p f) (he : ∀ x ∈ Icc a b, g x = f x) : Reg a b p g := by
  obtain ⟨C,hC⟩ := hf
  have h0 := baseSuave hC
  have c0 : Cero a b C g := by
    refine ⟨h0.1,fun x hx => ?_,fun x hx y hy => ?_⟩
    · rw [he x hx]; exact h0.2.1 x hx
    · rw [he y hy,he x hx]; exact h0.2.2 x hx y hy
  refine ⟨C,?_⟩
  cases p with
  | zero => exact c0
  | succ q =>
    obtain ⟨_,d,hd,hs⟩ := hC
    refine ⟨c0,d,?_,hs⟩
    intro x hx ε heps
    obtain ⟨δ,hδ,hv⟩ := hd x hx ε heps
    refine ⟨δ,hδ,fun y hy hxy => ?_⟩
    rw [he y hy,he x hx]
    exact hv y hy hxy

theorem regSuma (hf : Reg a b p f) (hg : Reg a b p g) : Reg a b p (fun x => f x + g x) := by
  obtain ⟨_,h1⟩ := hf
  obtain ⟨_,h2⟩ := hg
  exact ⟨_,sumaSuave h1 h2⟩

theorem regMul (hf : Reg a b p f) (hg : Reg a b p g) : Reg a b p (fun x => f x * g x) := by
  obtain ⟨_,h1⟩ := hf
  obtain ⟨_,h2⟩ := hg
  exact ⟨_,productoSuave h1 h2⟩

theorem regK (a b : ℝ) (p : ℕ) (c : ℝ) : Reg a b p (fun _ => c) := by
  have h : Cero a b |c| (fun _ => c) :=
    ⟨abs_nonneg _,fun _ _ => le_rfl,fun _ _ _ _ => by simp; positivity⟩
  induction p generalizing c with
  | zero => exact ⟨_,h⟩
  | succ p ih =>
    obtain ⟨D,hD⟩ := ih 0 ⟨by simp,fun _ _ => le_rfl,fun _ _ _ _ => by simp⟩
    exact ⟨max |c| D,aumenta (p := 0) h (le_max_left _ _),fun _ => (0:ℝ),
      fun x _ => fija _ _ _ _,aumenta hD (le_max_right _ _)⟩

theorem bajaS {f : ℝ → ℝ} (h : Suave a b (p+1) B f) : Suave a b p B f := by
  induction p generalizing f with
  | zero => exact h.1
  | succ q ih =>
    obtain ⟨hc,d,hd,hs⟩ := h
    exact ⟨hc,d,hd,ih hs⟩

theorem bajaT (h : Tira a b u v i (p+1) f) : Tira a b u v i p f := by
  obtain ⟨l,r,hlr,hmap,M,hs⟩ := h
  exact ⟨l,r,hlr,hmap,M,bajaS hs⟩

theorem proyecta : LeyProyecta := by
  intro p a b i u v f h
  obtain ⟨l,r,hlr,hmap,M,hf⟩ := h
  have h0 := baseSuave hf
  obtain ⟨_,df,hd,hg⟩ := hf
  obtain ⟨B,F,G,hl,he⟩ := prolonga hlr h0 hd (baseSuave hg)
  have hs : Reg l r (p+1) f := ⟨M,h0,df,hd,hg⟩
  refine ⟨B,F,G,hl,fun x hx z hz => (he _ (hmap x hx z hz)).1,
    ⟨l,r,hlr,hmap,regIgual hs (fun x hx => (he x hx).1)⟩,
    l,r,hlr,hmap,?_⟩
  exact regIgual (f := df) ⟨M,hg⟩ (fun x hx => (he x hx).2)

theorem extremoReg (hf : Tira a b u v i p f) (s t : ℝ) (z : ℝ)
    (hz : z ∈ Icc (0:ℝ) 1) (h : ∀ x, u x+(v x-u x)*z = eje s t x) :
    Reg a b p (fun x => f (eje s t x+i*x)) := by
  obtain ⟨l,r,_,hin,M,hs⟩ := hf
  have hmap (x : ℝ) (hx : x ∈ Icc a b) : (s+i)*x+t ∈ Icc l r := by
    rw [show (s+i)*x+t = eje s t x+i*x by unfold eje; ring,← h]
    exact hin x hx z hz
  have ha := afinSuave hs (show (1:ℝ) ≤ 1+|s+i| from le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left zero_le_one) hmap
  exact regIgual (f := fun x => f ((s+i)*x+t)) ⟨_,ha⟩
    (fun x _ => by unfold eje; congr 1; ring)

theorem tresExtremos (hf : Tira a b u v i p f) (hg : Tira a b u v j p g)
    (hh : Tira a b u v k p h) (s : ℝ) (w : ℝ → ℝ) (hw : ∃ t, w = eje s t)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (he : ∀ x, u x+(v x-u x)*z=w x) :
    Reg a b p (fun x => tri i j k f g h x (w x)) := by
  obtain ⟨t,rfl⟩ := hw
  exact regMul (extremoReg hf s t z hz he)
    (regMul (extremoReg hg s t z hz he) (extremoReg hh s t z hz he))

theorem sustituirTira {I : ℝ → ℝ} (hf : Igual a b u v i F f)
    (hg : Igual a b u v j G g) (hh : Igual a b u v k H h)
    (hi : Suma a b u v (tri i j k f g h) I) : Suma a b u v (tri i j k F G H) I := by
  intro x hx
  obtain ⟨P,hP,e⟩ := hi x hx
  refine ⟨P,fun z hz => ?_,e⟩
  have h1 := hP z hz
  dsimp only [tri] at h1 ⊢
  rw [hf x hx z hz,hg x hx z hz,hh x hx z hz]
  exact h1

end
end ReinasGanancia
