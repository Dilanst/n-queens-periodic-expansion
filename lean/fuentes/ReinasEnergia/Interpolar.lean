import ReinasEnergia.InterpolarMeta

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia Set Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

/-- La extensión inferior de McShane recortada por cero conserva el
mismo B para el módulo y el tamaño. Se utiliza únicamente el valor en
cada nodo, sin exigir orden, separación ni densidad. -/
theorem interpolarCampo {m : ℕ} {B : ℝ} {x : Fin m → ℝ} {f : ℝ → ℝ} (hm : 0 < m)
    (h : CotaNodos B x f) (a b : ℝ) :
    ∃ g, Cero a b B g ∧ (∀ t ∈ Icc a b, 0 ≤ g t) ∧ (∀ i, g (x i) = f (x i)) := by
  let i₀ : Fin m := ⟨0,hm⟩
  have hB := (h.1 i₀).1.trans (h.1 i₀).2
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀,Finset.mem_univ _⟩
  let cono (t : ℝ) (i : Fin m) := f (x i) - B * |x i - t|
  let g (t : ℝ) := max 0 (Finset.univ.sup' hne (cono t))
  have hg (t : ℝ) : 0 ≤ g t := le_max_left _ _
  have lower (t : ℝ) (i : Fin m) : cono t i ≤ g t :=
    (Finset.le_sup' (cono t) (Finset.mem_univ i)).trans (le_max_right _ _)
  have upper (t d : ℝ) (hd : 0 ≤ d) (hs : ∀ i, cono t i ≤ d) : g t ≤ d :=
    max_le hd ((Finset.sup'_le_iff hne (cono t)).mpr (fun i _ => hs i))
  have mod (s t : ℝ) : g t ≤ g s + B*|t-s| := by
    refine upper _ _ (add_nonneg (hg s) (mul_nonneg hB (abs_nonneg _))) ?_
    intro i
    have ht := mul_le_mul_of_nonneg_left (abs_sub_le (x i) t s) hB
    have hs := lower s i
    unfold cono at hs ⊢
    linarith
  refine ⟨g,⟨hB,?_,?_⟩,fun t _ => hg t,?_⟩
  · intro t _
    rw [abs_of_nonneg (hg _)]
    exact upper _ _ hB (fun i => (sub_le_self _ (mul_nonneg hB (abs_nonneg _))).trans (h.1 i).2)
  · intro s _ t _
    have hs := mod t s
    rw [abs_sub_comm s t] at hs
    exact abs_le.mpr ⟨by linarith,by linarith [mod s t]⟩
  · intro i
    apply le_antisymm
    · refine upper _ _ (h.1 i).1 ?_
      intro j
      unfold cono
      linarith only [(abs_le.mp (h.2 i j)).2]
    · simpa only [cono,sub_self,abs_zero,mul_zero,sub_zero] using lower (x i) i

theorem interpolarPerfil {n : ℕ} {B : ℝ} {U : Perfil} (hn : 0 < n) (h : NodosPerfil n B U) :
    ∃ V, (ControlPerfil B V ∧ PositivoDebil V) ∧ IgualesNodos n V U := by
  have hn' : 0 < 2*n := by omega
  obtain ⟨r,hr,sr,er⟩ := interpolarCampo hn h.1 0 1
  obtain ⟨c,hc,sc,ec⟩ := interpolarCampo hn h.2.1 0 1
  obtain ⟨d,hd,sd,ed⟩ := interpolarCampo hn' h.2.2.1 (-1) 1
  obtain ⟨a,ha,sa,ea⟩ := interpolarCampo hn' h.2.2.2 0 2
  exact ⟨⟨r,c,d,a⟩,⟨⟨hr,hc,hd,ha⟩,sr,sc,sd,sa⟩,er,ec,ed,ea⟩

theorem interpDiscreto {n : ℕ} {V U : Perfil} (h : IgualesNodos n V U) (i j : Fin n) :
    peso V i j = peso U i j := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hd : nd n (idD i j) = medio i - medio j := by
    simp only [nd,idD, Nat.cast_sub (show j.val ≤ n + i.val by omega), Nat.cast_add, medio]
    field_simp
    ring
  have ha : na n (idA i j) = medio i + medio j := by
    simp only [na,idA, Nat.cast_add, Nat.cast_one, medio]
    ring
  unfold peso
  rw [h.1 i,h.2.1 j,← hd,← ha,h.2.2.1,h.2.2.2]

theorem interpMargenes {n : ℕ} {V U : Perfil} {ε : ℝ} (h : IgualesNodos n V U) :
    Margenes n V ε ↔ Margenes n U ε := by
  have hd (k : Fin (2*n)) : V.resta ((k.val:ℝ)/n-1) = U.resta ((k.val:ℝ)/n-1) := h.2.2.1 k
  have ha (k : Fin (2*n)) : V.suma ((k.val:ℝ)/n) = U.suma ((k.val:ℝ)/n) := h.2.2.2 k
  simp only [Margenes,interpDiscreto h,hd,ha]

theorem interpolar : LeyInterpolar := by
  intro U B h
  have he (n : ℕ) : ∃ V, (0 < n ∧ NodosPerfil n B (U n)) →
      (ControlPerfil B V ∧ PositivoDebil V) ∧ IgualesNodos n V (U n) := by
    by_cases hn : 0 < n ∧ NodosPerfil n B (U n)
    · obtain ⟨V,hV⟩ := interpolarPerfil hn.1 hn.2
      exact ⟨V, fun _ => hV⟩
    · exact ⟨U n,fun hh => (hn hh).elim⟩
  choose V hV using he
  have h₀ : ∀ᶠ n in atTop, 0 < n ∧ NodosPerfil n B (U n) :=
    (eventually_gt_atTop 0).and h.1
  have h₁ := h₀.mono (fun n hn => hV n hn)
  refine ⟨V,⟨h₁.mono (fun _ hv => hv.1),?_⟩, h₁.mono (fun _ hv => hv.2)⟩
  intro ε hε
  filter_upwards [h₁,h.2 ε hε] with n hv hm
  exact (interpMargenes hv.2).mpr hm

theorem restringirCampo {m : ℕ} {a b B : ℝ} {x : Fin m → ℝ} {f : ℝ → ℝ}
    (hf : Cero a b B f) (h₀ : ∀ t ∈ Icc a b, 0 ≤ f t) (hx : ∀ i, x i ∈ Icc a b) :
    CotaNodos B x f :=
  ⟨fun i => ⟨h₀ _ (hx i), (le_abs_self _).trans (hf.2.1 _ (hx i))⟩,
    fun i j => hf.2.2 _ (hx i) _ (hx j)⟩

theorem restringir : LeyRestringir := by
  intro U B h
  refine ⟨h.1.mono ?_,h.2⟩
  rintro n ⟨⟨hr,hc,hd,ha⟩,sr,sc,sd,sa⟩
  have hh (k : Fin (2*n)) : na n k ∈ Icc (0:ℝ) 2 := by
    have hn : 0 < n := by have hlt := k.isLt; omega
    have hn' : (0:ℝ) < n := by positivity
    unfold na
    exact ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
  have hh' (k : Fin (2*n)) : nd n k ∈ Icc (-1:ℝ) 1 := by
    change na n k - 1 ∈ _
    exact ⟨by linarith [(hh k).1],by linarith [(hh k).2]⟩
  exact ⟨restringirCampo hr sr marCentro,restringirCampo hc sc marCentro,
    restringirCampo hd sd hh',restringirCampo ha sa hh⟩

end
end ReinasEnergia
