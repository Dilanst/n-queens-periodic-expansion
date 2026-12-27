import ReinasEnergia.CompactoMeta

namespace ReinasEnergia
open ReinasTaylor ReinasGanancia Filter Set
open scoped Topology Classical
noncomputable section

/-- La compacidad escalar se usa en dos lugares. Primero recoge el valor
del campo en un punto, y después recoge una sucesión de presuntos puntos
mal aproximados de una misma hoja. En ambos pasos el filtro se conserva. -/
theorem compactoEscalar (F : Ultrafilter ℕ) {a b : ℝ} {u : ℕ → ℝ}
    (h : ∀ᶠ n in (F : Filter ℕ), u n ∈ Icc a b) :
    ∃ x ∈ Icc a b, Tendsto u (F : Filter ℕ) (𝓝 x) := by
  exact isCompact_Icc.ultrafilter_le_nhds' (F.map u) h

theorem compactoCampo (F : Ultrafilter ℕ) {a b B : ℝ} (u : ℕ → ℝ → ℝ)
    (h : ∀ᶠ n in (F : Filter ℕ), Cero a b B (u n)) :
    ∃ f, Cero a b B f ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in (F : Filter ℕ), ∀ x ∈ Icc a b, |u n x - f x| ≤ ε := by
  let l : Filter ℕ := F
  have pt (x : ℝ) : ∃ y, x ∈ Icc a b →
      y ∈ Icc (-B) B ∧ Tendsto (fun n => u n x) l (𝓝 y) := by
    by_cases hx : x ∈ Icc a b
    · have he : ∀ᶠ n in (F : Filter ℕ), u n x ∈ Icc (-B) B := by
        filter_upwards [h] with n hn
        exact abs_le.mp (hn.2.1 x hx)
      obtain ⟨y,hy,ht⟩ := compactoEscalar F (u := fun n => u n x) he
      exact ⟨y,fun _ => ⟨hy,ht⟩⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose f hf using pt
  have hl : Lip a b B f := by
    intro x hx y hy
    have ht := ((hf y hy).2.sub (hf x hx).2).abs
    apply le_of_tendsto ht
    filter_upwards [h] with n hn
    exact hn.2.2 x hx y hy
  obtain ⟨_,h₀⟩ := h.exists
  refine ⟨f, ⟨h₀.1,fun x hx => abs_le.mpr (hf x hx).1,hl⟩,?_⟩
  intro ε hε
  let ok (n : ℕ) := ∀ x ∈ Icc a b, |u n x - f x| ≤ ε
  rcases F.em ok with good|bad
  · exact good
  exfalso
  have contra (n : ℕ) : ∃ x, ¬ok n → x ∈ Icc a b ∧ ε < |u n x - f x| := by
    by_cases good : ok n
    · exact ⟨0,fun h' => (h' good).elim⟩
    unfold ok at good
    push_neg at good
    obtain ⟨x,hx,he⟩ := good
    exact ⟨x,fun _ => ⟨hx,he⟩⟩
  choose z hz using contra
  have hz' : ∀ᶠ n in (F : Filter ℕ), z n ∈ Icc a b :=
    bad.mono fun n hn => (hz n hn).1
  obtain ⟨x,hx,lim⟩ := compactoEscalar F hz'
  have van : Tendsto (fun n => 2*B * |z n - x| + |u n x - f x|) (F : Filter ℕ) (𝓝 0) := by
    have hz0 := (lim.sub (tendsto_const_nhds (x:=x))).abs
    have hu0 := ((hf x hx).2.sub (tendsto_const_nhds (x:=f x))).abs
    simpa only [sub_self,abs_zero,mul_zero,add_zero] using
      (hz0.const_mul (2*B)).add hu0
  obtain ⟨n,han,hn,hεn⟩ := (h.and (bad.and (van.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨hzn,hzbad⟩ := hz n hn
  change 2*B * |z n - x| + |u n x - f x| < ε at hεn
  have ht := abs_sub_le (u n (z n)) (u n x) (f (z n))
  have hv := abs_sub_le (u n x) (f x) (f (z n))
  rw [abs_sub_comm (f x) (f (z n))] at hv
  linarith only [ht,hv,hεn,hzbad,hl x hx (z n) hzn,han.2.2 x hx (z n) hzn]

/-- Hay un único filtro de extracción para todos los campos. La elección
del límite se hace antes de elegir la precisión de la aproximación. -/
theorem compacto : LeyCompacto := by
  intro U B h
  obtain ⟨F,hF⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hc : ∀ᶠ n in (F : Filter ℕ), ControlPerfil B (U n) := h.filter_mono hF
  obtain ⟨r,hr,er⟩ := compactoCampo F (fun n => (U n).fila) (hc.mono fun _ h => h.1)
  obtain ⟨c,hc',ec⟩ := compactoCampo F (fun n => (U n).columna) (hc.mono fun _ h => h.2.1)
  obtain ⟨d,hd,ed⟩ := compactoCampo F (fun n => (U n).resta) (hc.mono fun _ h => h.2.2.1)
  obtain ⟨s,hs,es⟩ := compactoCampo F (fun n => (U n).suma) (hc.mono fun _ h => h.2.2.2)
  refine ⟨F, ⟨r,c,d,s⟩, inferInstance, hF, ⟨hr,hc',hd,hs⟩, ?_⟩
  intro ε hε
  exact (er ε hε).and ((ec ε hε).and ((ed ε hε).and (es ε hε)))

end
end ReinasEnergia
