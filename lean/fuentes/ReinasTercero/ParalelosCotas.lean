import ReinasTercero.ParalelosLista

/-! # Desplazamientos paralelos, 5: cota de la diferencia iterada en cada punto según lo que tenga cerca -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {R : Red V} {g : ℕ → (V → ℤ) → ℝ}

/-- Todas las formas de la red. -/
def pa_todas (R : Red V) : List (Cara V) := R.caras ++ R.muros ++ R.mallas

/-- COTAS. Con la lista entera, el peso extendido por cero cambia O(1) en todo punto y, fuera de las esquinas
malas, O(n^(r-3)) donde haya r formas independientes cerca, con r entre cero y tres. -/
theorem pa_cotas (hg : Regular R g) (h0 : ∀ W ∈ R.muros ++ R.mallas, W.c ≠ 0)
    (hF : ∀ F ∈ R.caras, ∃ s, R.licito s ∧ F.sube s = 0) (hW : ∀ W ∈ R.muros, ∃ s, R.licito s ∧ W.sube s = 0) :
    ∃ (L : List (V → ℤ)) (C₀ : ℤ) (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ x,
      |pa_D L (pa_f R g) n x| ≤ C ∧ (¬ pa_Mala R C₀ n x → ∃ r ≤ 3, pa_T r (pa_todas R) C₀ n x ∧
        |pa_D L (pa_f R g) n x| ≤ C/(n:ℝ)^(3-r)) := by
  obtain ⟨k,hg⟩ := hg
  let L := pa_lista R k
  obtain ⟨B,hB⟩ := pa_cotaPasos L
  obtain ⟨C,M,N,hC,hr⟩ := hg B
  obtain ⟨A,hA,hder⟩ := pa_deriva (pa_todas R) B L.length
  let C₀ := A+max M 0
  obtain ⟨N₁,hdep⟩ := pa_depLista (R.caras++R.muros) C₀
  refine ⟨L,C₀,2^L.length*C,max N N₁,by positivity,fun n hn hp x => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hN : N ≤ n := le_of_max_le_left hn
  have hd : pa_Hereda R C₀ n := hdep n (le_of_max_le_right hn)
  have f0 : ∀ m ≥ N, 0 < m → ∀ y, |pa_f R g m y| ≤ C := fun m hm hp y => by
    unfold pa_f
    split_ifs with h
    · exact (hr m hm hp y).1 h
    · simpa using hC
  have p0 : |pa_D L (pa_f R g) n x| ≤ 2^L.length*C :=
    pa_orbita L hB _ _ n x fun i _ y _ => f0 _ (by omega) (by omega) y
  refine ⟨p0,fun hm => ?_⟩
  have baja {m i j : ℕ} {y : V → ℤ} (h : pa_Orb B n x i m y) : C/(m:ℝ)^j ≤ C/(n:ℝ)^j := by
    rw [h.1]; exact masDiv hC hp _
  have fin {a : ℝ} {q j : ℕ} (hq : q ≤ L.length) (h : |a| ≤ 2^q*(C/(n:ℝ)^j)) :
      |a| ≤ 2^L.length*C/(n:ℝ)^j := by
    refine h.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hq) (by positivity)
  have estado {H : Cara V} (hH : H ∈ pa_todas R) (hc : C₀ < |H.en n x|) {i m : ℕ} {y : V → ℤ}
      (hi : i ≤ L.length) (ho : pa_Orb B n x i m y) : (0 ≤ H.en m y ↔ 0 ≤ H.en n x) ∧ M < |H.en m y| := by
    have h1 := hder H hH n x i m y hi ho
    exact ⟨pa_signo h1 (lt_of_le_of_lt (le_add_of_nonneg_right (le_max_right _ _)) hc),
      pa_lejos h1 le_rfl hc⟩
  have enC {H : Cara V} (h : H ∈ R.caras) : H ∈ pa_todas R :=
    List.mem_append_left _ (List.mem_append_left _ h)
  have enM {H : Cara V} (h : H ∈ R.muros) : H ∈ pa_todas R :=
    List.mem_append_left _ (List.mem_append_right _ h)
  have paso {s : V → ℤ} (hs : s ∈ pa_pasos R) (hb : ∀ v, |s v| ≤ B)
      (hH : ∀ H ∈ R.caras, H.sube s = 0 ∨ C₀ < |H.en n x|) {i m : ℕ} {y : V → ℤ} (hi : i+1 ≤ L.length)
      (ho : pa_Orb B n x i m y) : R.dentro (m+2) (fun v => y v + s v) ↔ R.dentro m y := by
    refine pa_dentroPaso (pa_pasosLicitos hs) fun H h => ?_
    rcases hH H h with e | c
    · rw [pa_enPaso,e,add_zero]
    · exact (estado (enC h) c hi (pa_orbPaso ho hb)).1.trans (estado (enC h) c (by omega) ho).1.symm
  by_cases h3 : pa_T 3 (pa_todas R) C₀ n x
  · exact ⟨3,le_rfl,h3,by simpa using p0⟩
  by_cases h2 : pa_T 2 (pa_todas R) C₀ n x
  · obtain ⟨s,hs,hH⟩ := pa_eligeCaras hF hd hm h3
    obtain ⟨L',hL'⟩ := pa_listaDos R k hs
    have hq : L.length = L'.length+1+1 := by rw [hL'.length_eq]; simp
    have hB' : ∀ t ∈ L'++[s], ∀ v, |t v| ≤ B := fun t ht =>
      hB t (hL'.mem_iff.mpr (List.mem_append_left _ ht))
    have hb := hB' s (by simp)
    refine ⟨2,by norm_num,h2,?_⟩
    have e : pa_D L (pa_f R g) = pa_D (L'++[s]) (avance s (pa_f R g)) := by
      rw [pa_permuta hL',pa_junta]; rfl
    rw [e]
    refine fin (q := (L'++[s]).length) (by simp; omega) (pa_orbita _ hB' _ _ n x fun i hi y hy => ?_)
    have hi' : i+1 ≤ L.length := by simp at hi; omega
    have ho : pa_Orb B n x i (n+2*i) y := ⟨rfl,hy⟩
    refine pa_uno (by positivity) (paso hs hb hH hi' ho) fun hd0 => ?_
    have := (hr (n+2*i) (by omega) (by omega) y).2.1 s hb (pa_pasosLicitos hs) hd0
      ((paso hs hb hH hi' ho).mpr hd0)
    rw [← pow_one ((n+2*i:ℕ):ℝ)] at this
    exact this.trans (baja ho)
  by_cases h1 : pa_T 1 (pa_todas R) C₀ n x
  · obtain ⟨s,hs,hH⟩ := pa_eligeUna (R := R) (C₀ := C₀) (n := n) (x := x) (L := R.caras++R.muros)
      (fun _ h => h) (fun H h => (List.mem_append.mp h).elim (hF H) (hW H)) hd fun F hF G hG cF cG hl =>
        h2 ⟨_,by
          intro i; fin_cases i
          exacts [List.mem_append_left _ hF,List.mem_append_left _ hG],pa_indepDos hl,by
          intro i; fin_cases i
          exacts [cF,cG]⟩
    obtain ⟨L',hL'⟩ := pa_listaDos R k hs
    have hq : L.length = L'.length+1+1 := by rw [hL'.length_eq]; simp
    have hB' : ∀ t ∈ L', ∀ v, |t v| ≤ B := fun t ht =>
      hB t (hL'.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ ht)))
    have hb : ∀ v, |s v| ≤ B := hB s (hL'.mem_iff.mpr (by simp))
    have hH1 : ∀ H ∈ R.caras, H.sube s = 0 ∨ C₀ < |H.en n x| := fun H h => hH H (List.mem_append_left _ h)
    refine ⟨1,by norm_num,h1,?_⟩
    have e : pa_D L (pa_f R g) = pa_D L' (avance s (avance s (pa_f R g))) := by
      rw [pa_permuta hL',pa_junta,pa_junta]; rfl
    rw [e]
    refine fin (q := L'.length) (by omega) (pa_orbita _ hB' _ _ n x fun i hi y hy => ?_)
    have ho : pa_Orb B n x i (n+2*i) y := ⟨rfl,hy⟩
    have p1 := paso hs hb hH1 (by omega) ho
    have p2 := paso hs hb hH1 (by omega) (pa_orbPaso ho hb)
    refine pa_dos (by positivity) p1 p2 fun hd0 => ?_
    have := (hr (n+2*i) (by omega) (by omega) y).2.2.1 s s hb hb (pa_pasosLicitos hs) (pa_pasosLicitos hs) hd0
      (p1.mpr hd0) (p1.mpr hd0) (p2.mpr (p1.mpr hd0)) fun W h => ?_
    · exact this.trans (baja ho)
    · rcases hH W (List.mem_append_right _ h) with e | c
      · exact .inr ⟨e,e⟩
      · exact .inl (estado (enM h) c (by omega) ho).2
  · have lejos : ∀ H ∈ pa_todas R, H.c ≠ 0 → C₀ < |H.en n x| := fun H hH hc => by
      by_contra h
      exact h1 ⟨_,by intro i; fin_cases i; exact hH,pa_indepUna hc,by
        intro i; fin_cases i; exact not_lt.mp h⟩
    refine ⟨0,by norm_num,⟨Fin.elim0,fun i => i.elim0,⟨Fin.elim0,by simp⟩,fun i => i.elim0⟩,?_⟩
    let P := pa_pasos R ++ pa_pasos R
    have hq : L.length = P.length+k := by simp [L,pa_lista,P,add_assoc]
    have e : pa_D L (pa_f R g) = pa_D P ((avance fun _ => 0)^[k] (pa_f R g)) := by
      rw [← pa_ceros]; exact pa_junta _ _ _
    rw [e]
    refine fin (q := P.length) (by omega) (pa_orbita P (fun t ht => hB t (List.mem_append_left _ ht)) _ _ n x
      fun i hi y hy => ?_)
    have ho : pa_Orb B n x i (n+2*i) y := ⟨rfl,hy⟩
    have quieta (j : ℕ) (hj : j ≤ k) : R.dentro (n+2*i+2*j) y ↔ R.dentro (n+2*i) y := by
      refine and_congr (forall₂_congr fun H h => ?_) Iff.rfl
      by_cases hc : H.c = 0
      · obtain ⟨s,_,hs⟩ := hF H h
        rw [pa_nulaEn hc (pa_nula hc hs) (n+2*i+2*j) (n+2*i) y y]
      · have c := lejos H (enC h) hc
        exact (estado (enC h) c (by omega) (pa_orbQuieta ho j)).1.trans
          (estado (enC h) c (by omega) ho).1.symm
    refine pa_quieto (by positivity) quieta fun hd0 => ?_
    refine ((hr (n+2*i) (by omega) (by omega) y).2.2.2 (fun j hj => (quieta j hj).mpr hd0) fun W h => ?_).trans
      (baja ho)
    have hW' : W ∈ pa_todas R := by
      rcases List.mem_append.mp h with h | h
      · exact enM h
      · exact List.mem_append_right _ h
    exact (estado hW' (lejos W hW' (h0 W h)) (by omega) ho).2

end
end ReinasTercero
