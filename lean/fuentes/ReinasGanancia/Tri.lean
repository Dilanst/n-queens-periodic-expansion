import ReinasGanancia.EnunciadosTri
import ReinasGanancia.Area
import ReinasTaylor.Fijo
import ReinasTaylor.Suave

namespace ReinasGanancia
open Set ReinasTaylor
noncomputable section

variable {a b l r B C D i j k : ℝ} {f g h : ℝ → ℝ}

theorem localiza (h : Entera B f) (l r : ℝ) : Cero l r B f :=
  ⟨h.1,fun x _ => h.2.1 x,fun x _ y _ => h.2.2 x y⟩

theorem prodE (hf : Entera B f) (hg : Entera C g) :
    Entera (2*B*C) (fun x => f x * g x) := by
  have loc (u v : ℝ) : Cero u v (2*B*C) (fun x => f x * g x) := by
    simpa only [zero_add,pow_one] using
      (show Cero u v (2^(0+1)*B*C) (fun x => f x * g x) from
        productoSuave (p := 0) (localiza hf u v) (localiza hg u v))
  refine ⟨(loc 0 1).1,fun x => (loc x x).2.1 x ⟨le_rfl,le_rfl⟩,?_⟩
  exact fun x y => (loc (min x y) (max x y)).2.2 x ⟨min_le_left _ _,le_max_left _ _⟩
    y ⟨min_le_right _ _,le_max_right _ _⟩

theorem afE (hf : Entera B f) (s t : ℝ) : Entera (coste s B) (fun x => f (s*x+t)) := by
  have hb := hf.1
  unfold coste
  refine ⟨by positivity,fun x => (hf.2.1 _).trans ?_,?_⟩
  · nlinarith only [mul_nonneg (abs_nonneg s) hb]
  intro x y
  apply (hf.2.2 _ _).trans
  rw [show s*y+t-(s*x+t) = s*(y-x) by ring, abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem sesgo (s : ℝ) (hf : Entera B f) : Lim (coste s B) (fun x y => f (y+s*x)) := by
  constructor
  · intro x
    have hb := hf.1
    have hle : B ≤ coste s B := by unfold coste; nlinarith only [mul_nonneg (abs_nonneg s) hb]
    exact ⟨hb.trans hle,fun y => (hf.2.1 _).trans hle,fun y z =>
      (hf.2.2 _ _).trans (by rw [add_sub_add_right_eq_sub]; gcongr)⟩
  · intro y
    simpa only [add_comm y] using afE hf s y

theorem limProd {F G : Peso} (hf : Lim B F) (hg : Lim C G) :
    Lim (2*B*C) (fun x y => F x y * G x y) :=
  ⟨fun x => prodE (hf.1 x) (hg.1 x),fun y => prodE (hf.2 y) (hg.2 y)⟩

theorem acotaTri : LeyAcotaTri := by
  intro i j k B C D f g h hf hg hh
  exact limProd (sesgo i hf) (limProd (sesgo j hg) (sesgo k hh))

theorem existeArea {z w : ℝ} (hz : z ∈ Icc l r) (hw : w ∈ Icc l r) (hf : Entera B f) :
    ∃ I, Area z w f I := by
  obtain ⟨F,_,d⟩ := primitiva (hz.1.trans hz.2) hf.1 (localiza hf l r).2.2
  exact ⟨_,primitivaArea d hz hw⟩

theorem sumarArea {u v x y : ℝ} (hf : Area u v f x) (hg : Area u v g y) :
    Area u v (fun t => f t + g t) (x+y) := by
  unfold Area
  simpa only [mul_add] using intSuma hf hg

theorem escalarArea {u v x : ℝ} (hf : Area u v f x) (q : ℝ) :
    Area u v (fun t => q*f t) (q*x) := by
  unfold Area
  simpa only [mul_left_comm q (v-u)] using intPor hf q

theorem acCampos {s t : ℝ} : Lip a b |s| (eje s t) := by
  intro x _ y _
  rw [show eje s t y - eje s t x = s*(y-x) by unfold eje;ring, abs_mul]

theorem largo {u v : ℝ} (hu : u ∈ Icc l r) (hv : v ∈ Icc l r) : |v-u| ≤ r-l :=
  abs_le.mpr ⟨by linarith [hu.2,hv.1],by linarith [hu.1,hv.2]⟩

theorem interna : LeyInterior := by
  intro a b l r s t i j k B C D u v f g h I R hf hT hg hh hI
  obtain ⟨T,hfT⟩ := hT
  let U := fun x => u x+i*x
  let V := fun x => v x+i*x
  let L := l + min (i*a) (i*b)
  let P := r + max (i*a) (i*b)
  have tr (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc l r) :
      y+i*x ∈ Icc L P := by
    rcases le_total 0 i with hi | hi
    · exact ⟨add_le_add hy.1 ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 hi)),
        add_le_add hy.2 ((mul_le_mul_of_nonneg_left hx.2 hi).trans (le_max_right _ _))⟩
    · exact ⟨add_le_add hy.1 ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 hi)),
        add_le_add hy.2 ((mul_le_mul_of_nonpos_left hx.1 hi).trans (le_max_left _ _))⟩
  have anc (x : ℝ) (hx : x ∈ Icc a b) :
      U x ∈ Icc L P ∧ V x ∈ Icc L P ∧ |V x-U x| ≤ r-l := by
    obtain ⟨hu,hv⟩ := R.bordes x hx
    exact ⟨tr x hx _ hu,tr x hx _ hv,by simpa only [U,V,add_sub_add_right_eq_sub] using largo hu hv⟩
  have hlp := (anc a ⟨le_rfl,R.hab⟩).1
  let K := fun x y => g (y+(j-i)*x)*h (y+(k-i)*x)
  have hK : Lim (costePar (j-i) (k-i) C D) K :=
    limProd (sesgo (j-i) hg) (sesgo (k-i) hh)
  have hG (x : ℝ) : ∃ G, Deriva L P G (fun y => f y * K x y) := by
    have c := localiza (prodE hfT (hK.1 x)) L P
    obtain ⟨G,_,d⟩ := primitiva (hlp.1.trans hlp.2) c.1 c.2.2
    exact ⟨G,d⟩
  choose G dG using hG
  have lU : Lip a b (|s+i|+|t+i|) U := by
    obtain ⟨q,hq⟩ := R.iz
    have he : U = eje (s+i) q := by funext x; unfold U; rw [hq]; unfold eje; ring
    rw [he]
    exact fun x hx y hy => (acCampos x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _))
  have lV : Lip a b (|s+i|+|t+i|) V := by
    obtain ⟨q,hq⟩ := R.de
    have he : V = eje (t+i) q := by funext x; unfold V; rw [hq]; unfold eje; ring
    rw [he]
    exact fun x hx y hy => (acCampos x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _))
  have bd := (hK.1 0).1
  have c := fijo (g := K) (G := G) ((abs_nonneg _).trans (hf 0)) bd bd
    (by positivity) (sub_nonneg.mpr R.hlr) lU lV anc (fun y _ => hf y)
    (fun x _ y _ => (hK.1 x).2.1 y) (fun y _ x _ z _ => (hK.2 y).2.2 x z)
    (fun x _ => dG x)
  have he (x : ℝ) (hx : x ∈ Icc a b) : I x = G x (V x) - G x (U x) := by
    have cc := primitivaArea (dG x) (anc x hx).1 (anc x hx).2.1
    apply unicaArea (hI x hx)
    unfold Area at cc ⊢
    convert cc using 1
    funext z
    dsimp [U,V,tri,K]
    ring_nf
  refine ⟨c.1,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [he x hx]; exact c.2.1 x hx
  · rw [he x hx,he y hy]; exact c.2.2 x hx y hy

end
end ReinasGanancia
