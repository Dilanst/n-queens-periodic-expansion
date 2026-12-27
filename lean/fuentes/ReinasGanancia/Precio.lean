import ReinasGanancia.EnunciadosPrecio
import ReinasGanancia.Tri
import ReinasGanancia.Suaviza
namespace ReinasGanancia
open ReinasTaylor Set
noncomputable section

variable {a b l r s t B C D : ℝ} {u v f g h : ℝ → ℝ}

theorem suma0 (hf : Cero a b B f) (hg : Cero a b C g) :
    Cero a b (B+C) (fun x => f x + g x) := sumaSuave (p := 0) hf hg

theorem por0 (q : ℝ) (hf : Cero a b B f) : Cero a b (|q| *B) (fun x => q*f x) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.1,?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.2.1 _ hx) (abs_nonneg _)
  intro x hx y hy
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2.2 x hx y hy) (abs_nonneg _)

theorem evalua0 {F : Peso} (hv : ∃ c, v = eje t c) (hF : Lim B F) :
    Cero a b (B+B*|t|) (fun x => F x (v x)) := by
  have hb := (hF.1 0).1
  obtain ⟨c,rfl⟩ := hv
  refine ⟨by positivity,fun x _ => ((hF.1 x).2.1 _).trans
    (le_add_of_nonneg_right (by positivity)),?_⟩
  intro x hx y hy
  have hl := (hF.1 x).2.2 (eje t c x) (eje t c y)
  calc
    _ ≤ |F y (eje t c y) - F x (eje t c y)| + |F x (eje t c y) - F x (eje t c x)| :=
      abs_sub_le _ _ _
    _ ≤ B * |y-x| + B * (|t| * |y-x|) :=
      add_le_add ((hF.2 _).2.2 _ _) (hl.trans (mul_le_mul_of_nonneg_left (acCampos x hx y hy) hb))
    _ = _ := by ring

def costeI (l r s t i j k B C D : ℝ) :=
  let P := costePar (j-i) (k-i) C D
  B*P*(r-l)+B*P*(r-l)+2*B*P*(|s+i|+|t+i|)

theorem precioCon (dt : LeyDerivaTres) : LeyPrecio := by
  intro a b l r s t i j k B C D u v R
  let X := costeI l r s t i j k B C D
  let Y := costeI l r s t j i k C B D
  let Z := costeI l r s t k i j D B C
  let T := costeTri i j k B C D
  let M := |i| *X + |j| *Y + |k| *Z + |t| *(T+T*|t|) + |-s| *(T+T*|s|)
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro f g h df dg dh I hf hg hh hI
  obtain ⟨x,y,z,hx,hy,hz,hder⟩ := dt R hf hg hh hI
  have cx : Cero a b X x := interna R hf.2.2.1 hf.2.2.2 hg.1 hh.1 hx
  have cy : Cero a b Y y := interna R hg.2.2.1 hg.2.2.2 hf.1 hh.1 hy
  have cz : Cero a b Z z := interna R hh.2.2.1 hh.2.2.2 hf.1 hg.1 hz
  have ht : Lim T (tri i j k f g h) := acotaTri hf.1 hg.1 hh.1
  have hc := suma0 (suma0 (suma0 (suma0 (por0 i cx) (por0 j cy)) (por0 k cz))
    (por0 t (evalua0 (a := a) (b := b) R.de ht))) (por0 (-s) (evalua0 R.iz ht))
  refine ⟨_,hder,?_⟩
  have hfinal := aumenta (p := 0) hc (le_abs_self M)
  simpa only [sub_eq_add_neg,neg_mul] using hfinal

theorem sustituye : LeySustituye := by
  intro a b l r s t i j k B C D ε u v f g h F G H I J R hf hg hh hF hG hH ef eg eh hi hj x hx
  have e0 := (abs_nonneg _).trans (ef 0)
  have hb := hf.1
  have hc := hg.1
  have hd := hh.1
  apply intCota (intResta (hj x hx) (hi x hx))
  intro z _
  let y := u x + (v x - u x)*z
  let q := y+i*x
  let m := y+j*x
  let o := y+k*x
  have ter : |F q * (G m * H o) - f q * (g m * h o)| ≤ ε*(C*D+B*D+B*C) := by
    rw [show F q * (G m * H o) - f q * (g m * h o) =
        (F q-f q)*G m*H o + f q*(G m-g m)*H o + f q*g m*(H o-h o) by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul]
    have h1 := hG.2.1 m
    have h2 := hH.2.1 o
    have h3 := hf.2.1 q
    have h4 := hg.2.1 m
    calc
      _ ≤ ε*C*D+B*ε*D+B*C*ε := by gcongr <;> first | exact ef _ | exact eg _ | exact eh _
      _ = _ := by ring
  have len := largo (R.bordes x hx).1 (R.bordes x hx).2
  change |(v x-u x)*(F q*(G m*H o))-(v x-u x)*(f q*(g m*h o))| ≤ _
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul len ter (abs_nonneg _) (sub_nonneg.mpr R.hlr)).trans (by apply le_of_eq; ring)

theorem ceroCon (dt : LeyDerivaTres) : LeyCeroTri := by
  intro a b l r s t i j k B C D u v R hb hc hd
  obtain ⟨M,hM,der⟩ := precioCon dt i j k B C D R
  let K := (r-l)*(B*(C*D))
  have hrl := sub_nonneg.mpr R.hlr
  refine ⟨M+K,add_nonneg hM (by unfold K; positivity),?_⟩
  intro f g h I hf hg hh hI
  rw [Anterior]
  constructor
  · intro x hx
    apply le_trans _ (le_add_of_nonneg_left hM : K ≤ M+K)
    apply intCota (hI x hx)
    intro z _
    dsimp [K,tri]
    simp only [abs_mul]
    have len := largo (R.bordes x hx).1 (R.bordes x hx).2
    gcongr <;> first | exact hf.2.1 _ | exact hg.2.1 _ | exact hh.2.1 _
  intro ε he
  let T := (r-l)*(C*D+B*D+B*C)
  have hT : 0 ≤ T := by unfold T; positivity
  have hP : 0 < T+1 := by positivity
  have hε := div_pos he hP
  obtain ⟨F,df,hF,ef⟩ := suaviza hf _ hε
  obtain ⟨G,dg,hG,eg⟩ := suaviza hg _ hε
  obtain ⟨H,dh,hH,eh⟩ := suaviza hh _ hε
  have ex (x : ℝ) (hx : x ∈ Icc a b) : ∃ z, Area (u x) (v x) (tri i j k F G H x) z :=
    existeArea (R.bordes x hx).1 (R.bordes x hx).2 ((acotaTri hF.1 hG.1 hH.1).1 x)
  choose! J hJ using ex
  obtain ⟨V,dV,hV⟩ := der F G H df dg dh J hF hG hH hJ
  refine ⟨J,V,dV,Aporte.mayor (Aporte.extremo hV)
    (le_add_of_nonneg_right (by unfold K; positivity)),?_⟩
  intro x hx
  apply (sustituye R hf hg hh hF.1 hG.1 hH.1 ef eg eh hI hJ x hx).trans
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : T ≤ T+1)
    hε.le).trans (div_mul_cancel₀ ε hP.ne').le

end
end ReinasGanancia
