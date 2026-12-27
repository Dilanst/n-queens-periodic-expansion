import ReinasGanancia.EnunciadosNivel
import ReinasGanancia.Tira
import ReinasGanancia.Refina
namespace ReinasGanancia
open ReinasTaylor Set

variable {a b : ℝ} {u v c d : ℝ → ℝ} {p m : ℕ} {L R : ℤ}

theorem interpola {x y z : ℝ} (h : x ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    x+(y-x)*z ∈ Icc x y := by
  rw [add_comm]
  exact segmento ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ z hz

theorem comprimeCarta {A : Peso} {f : ℝ → ℝ}
    (hu : Antes a b u c) (hv : Antes a b d v) (h : Antes a b c d)
    (ha : EnCarta a b u v p f A) : EnCarta a b c d p f A := by
  obtain ⟨l,r,hlr,hw,hr⟩ := ha
  refine ⟨l,r,hlr,?_,hr⟩
  intro x hx z hz
  let y := c x+(d x-c x)*z
  have hq := interpola (h x hx) hz
  have hx1 : u x ≤ y := (hu x hx).trans hq.1
  have hx2 : y ≤ v x := hq.2.trans (hv x hx)
  change A x y ∈ _
  rcases (hx1.trans hx2).eq_or_lt with e|e
  · have eq := le_antisymm (hx2.trans e.ge) hx1
    rw [eq]
    simpa only [mul_zero,add_zero] using hw x hx 0 ⟨le_rfl,zero_le_one⟩
  have hp := sub_pos.mpr e
  have ht : (y-u x)/(v x-u x) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx1) hp.le,(div_le_one hp).mpr (sub_le_sub hx2 le_rfl)⟩
  have hh := hw x hx _ ht
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel] at hh
  exact hh

theorem comprimeSobre {A : Peso} (hu : Antes a b u c) (hv : Antes a b d v)
    (ha : Sobre a b u v A L R) : Sobre a b c d A L R :=
  fun x hx y hy => ha x hx y ⟨(hu x hx).trans hy.1,hy.2.trans (hv x hx)⟩

theorem unirAntes {w : ℝ → ℝ} (hu : Antes a b u v) (hv : Antes a b v w) :
    Antes a b u w := fun x hx => (hu x hx).trans (hv x hx)

theorem partirCon (rr : LeyRefina) : LeyPartir := by
  intro m p a b u v f A L R P hm hl hlr hb hc hadd hpar hs h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hml : (m:ℤ)*L < (m:ℤ)*R := mul_lt_mul_of_pos_left hlr (by exact_mod_cast hm)
  have hz : DentroZ m a b u v A ((m:ℤ)*L) ((m:ℤ)*R) := by
    intro x hx y hy
    obtain ⟨h1,h2⟩ := hs x hx y hy
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h1 hm'.le,mul_le_mul_of_nonneg_left h2 hm'.le⟩
  refine rr hm hl hb hadd hml hpar hz ?_
  intro c d hp hu hv z hL hR hin
  have lz : (m:ℝ)*L ≤ z := by exact_mod_cast hL
  have rz : (z:ℝ)+1 ≤ (m:ℝ)*R := by exact_mod_cast (show z+1 ≤ (m:ℤ)*R by omega)
  have le : (z:ℝ)/m ≤ ((z:ℝ)+1)/m := div_le_div_of_nonneg_right (by linarith) hm'.le
  have clean : Limpio m ((z:ℝ)/m) (((z:ℝ)+1)/m) := by
    intro i
    rw [mul_div_cancel₀ _ hm'.ne',mul_div_cancel₀ _ hm'.ne']
    rcases le_or_gt i z with h1|h2
    · left; exact_mod_cast h1
    · right; exact_mod_cast (show z+1 ≤ i by omega)
  apply h c d hp hu hv
  refine ⟨(z:ℝ)/m,((z:ℝ)+1)/m,le,?_,hc _ _ ((le_div_iff₀ hm').mpr (by rwa [mul_comm]))
    le ((div_le_iff₀ hm').mpr (by rwa [mul_comm])) clean⟩
  intro x hx w hw
  obtain ⟨h1,h2⟩ := hin x hx _ (interpola (hp.le x hx) hw)
  push_cast at h2
  exact ⟨(div_le_iff₀ hm').mpr (by rw [mul_comm]; exact h1),
    (le_div_iff₀ hm').mpr (by rw [mul_comm]; exact h2)⟩

theorem partirTresCon (part : LeyPartir) (caja : LeyCajaRayos) : LeyPartirTres := by
  intro m p a b u v f g h A H T F G L R M S N V hm hab hl hp
    lr ba cf sa ms bh cg sh nv bt ch st ht dest
  let P := fun c d => Reg a b (p+1) (valor G c d)
  have add (c w d : ℝ → ℝ) (_ : Par m a b c w) (_ : Par m a b w d)
      (hf : P c w) (hg : P w d) : P c d :=
    regIgual (regSuma hf hg) (fun x _ => by unfold valor; ring)
  refine part hm hl lr ba cf add hp sa ?_
  intro c d hcd hu hv ef
  refine part hm hl ms bh cg add hcd (comprimeSobre hu hv sh) ?_
  intro e z hez hce hzd eg
  have hue := unirAntes hu hce
  have hzv := unirAntes hzd hv
  refine part hm hl nv bt ch add hez (comprimeSobre hue hzv st) ?_
  intro q w hqw heq hwz eh
  have huq := unirAntes hue heq
  have hwv := unirAntes hwz hzv
  obtain ⟨s,t,l,r,ca⟩ := caja hm hab hqw
  refine dest ca (comprimeCarta (unirAntes hce heq) (unirAntes hwz hzd) hqw.le ef)
    (comprimeCarta heq hwz hqw.le eg) eh ?_
  intro x hx
  exact primitivaArea (ht x hx) ⟨huq x hx,(hqw.le x hx).trans (hwv x hx)⟩
    ⟨(huq x hx).trans (hqw.le x hx),hwv x hx⟩

end ReinasGanancia
