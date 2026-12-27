import ReinasEnergia.SegundoParedes

namespace ReinasEnergia
open ReinasGanancia ReinasTaylor ReinasOperador Set Finset
noncomputable section
set_option maxHeartbeats 350000

private theorem pagaM {t : Prop} [Decidable t] {v w e : ℝ}
    (hb : 0 ≤ v)
    (hw : e ≤ w) (hv : ¬t → e ≤ v) : e ≤ v + if t then w else 0 := by
  by_cases ht : t
  · rw [if_pos ht]; exact hw.trans (le_add_of_nonneg_left hb)
  · rw [if_neg ht,add_zero]; exact hv ht

private theorem cubreM {n : ℕ} (U : Finset ℝ) (j : Fin n) (x : ℝ)
    (hx : x ∈ U) (hab : (j.val:ℝ)/n < x ∧ x < ((j.val:ℝ)+1)/n) :
    j ∈ U.biUnion (dentroCeldaM n) := by
  apply Finset.mem_biUnion.mpr
  exact ⟨x,hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩⟩

private theorem bastaT {n : ℕ} (U : Finset ℝ) (hu : (U.biUnion (dentroCeldaM n)).card ≤ 196) :
    ∃ T : Finset (Fin n), T.card ≤ 196 ∧
      ∀ j : Fin n, j ∉ T → ∀ x ∈ U, ¬ ((j.val:ℝ)/n < x ∧ x < ((j.val:ℝ)+1)/n) := by
  refine ⟨_,hu,?_⟩
  intro j h0 x h1 h2
  exact h0 (cubreM U j x h1 h2)

theorem segundoRecta : LeySegundoRecta := by
  intro P hpP
  obtain ⟨B,hB⟩ := cotaM hpP
  have b0 : 0 ≤ B := (hB 0 1 (fun t => t) (fun t => t) (fun x hx => hx)
    (fun x hx => hx) (by intro x _ y _;rw [one_mul]) (by intro x _ y _;rw [one_mul])).1
  obtain ⟨Z,hZ,hA⟩ := seccionesAdmisibles hpP 1
  let C := precio 1 Z (max 1 (2*1))
  have hC : 0 ≤ C := by unfold C precio; dsimp only; positivity
  refine ⟨C+196*B,by positivity,?_⟩
  intro n hn l r z L g hl hlr hr sx sy hx hy hz hg
  have lip (s t : ℝ) (hs : |s| ≤ 1) : Lip l r 1 (fun x => s*x+t) := by
    intro x _ y _
    rw [show s*y+t - (s*x+t) = s*(y-x) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hf : Cero l r B (densidad P L) := hB l r _ _ hx hy (lip _ _ sx) (lip _ _ sy)
  have bn := hf.1
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨F,_,hF⟩ := primitiva hlr bn hf.2.2
  let c := fun x : ℝ => min r (max l x)
  let G := fun j : ℕ => F (c ((j:ℝ)/n))
  have htel : (∑ j : Fin n, (G (j.val+1) - G j.val)) = z := by
    rw [Fin.sum_univ_eq_sum_range (fun j => G (j+1) - G j), sum_range_sub]
    have he := unicaArea (primitivaArea hF ⟨le_rfl,hlr⟩ ⟨hlr,le_rfl⟩) hz
    simpa only [G,c,div_self hp.ne',max_eq_right (hlr.trans hr),min_eq_left hr,
      Nat.cast_zero,zero_div,max_eq_left hl,min_eq_right hlr] using he

  rw [← htel,Finset.mul_sum,← Finset.sum_sub_distrib]
  obtain ⟨T,htam,hok⟩ := bastaT (n:=n) (paredesM L) (numTocadasM hn L)
  refine sumaMedioM hn T htam B C b0 _ ?_
  intro j
  let u := (j.val:ℝ)/n
  let v := ((j.val:ℝ)+1)/n
  let m := ((j.val:ℝ)+1/2)/n
  have hu' : u ≤ m := div_le_div_of_nonneg_right (by linarith) hp.le
  have hv' : m ≤ v := div_le_div_of_nonneg_right (by linarith) hp.le
  have h := hu'.trans hv'
  have hd : v-u = 1/(n:ℝ) := by dsimp only [v,u]; ring
  have hm : m = (u+v)/2 := by dsimp only [m,u,v];ring
  simp only [G,Nat.cast_add,Nat.cast_one]
  change |1/(n:ℝ) * g j - (F (c v) - F (c u))| ≤ _
  rcases hg j with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
  · change l ≤ u at h₁
    change v ≤ r at h₂
    change g j = densidad P L m at h₃
    have hu : c u = u := by simp only [c,max_eq_right h₁,min_eq_right (h.trans h₂)]
    have hv : c v = v := by simp only [c,max_eq_right (h₁.trans h),min_eq_right h₂]
    rw [hu,hv,h₃,← hd]
    apply pagaM (mul_nonneg hC (pow_nonneg (sub_nonneg.mpr h) 3))
    · rw [show B*(v-u)^2 = (v-u)*(B*(v-u)) by ring]
      exact margenTrozo (m:=m) hF bn hf.2.2 h₁ h₂ ⟨hu',hv'⟩
    · intro ht
      have hm' (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Icc l r := ⟨h₁.trans ht.1,ht.2.trans h₂⟩
      have limpia : SeccionLimpia 1 u v L := by
        refine limpiaM h (fun t ht => hx t (hm' t ht)) (fun t ht => hy t (hm' t ht)) ?_
        exact hok j ht
      have hsup : Suave u v 1 C (densidad P L) := ReinasTaylor.pesoFisico (hA h sx sy limpia)
      exact medioSuaveM hu' hv' hm (hF.recorte h₁ h₂) hsup
  · have he : c u = c v := by
      rcases h₁ with h₁|h₁
      · change v ≤ l at h₁
        simp only [c,max_eq_left h₁,max_eq_left (h.trans h₁)]
      · simp only [c,min_eq_left (h₁.trans (le_max_right l u)),
          min_eq_left ((h₁.trans h).trans (le_max_right l v))]
    rw [he,h₂,sub_self,mul_zero,sub_zero,abs_zero]
    exact add_nonneg (by positivity) (by split <;> positivity)

private theorem densM (P : Perfil) (L : Seccion) :
    densidad P L = fun z => campoM P (L.sx*z+L.tx) (L.sy*z+L.ty) := rfl

/-- Aplicación a los mismos pesos y las mismas cuatro fibras que en
margenesConResto. La mejora es uniforme en el desplazamiento oblicuo. -/
theorem margenesSegundo : LeyMargenesSegundo := by
  intro P hp
  obtain ⟨B,hB,h⟩ := segundoRecta hp
  refine ⟨B,hB,?_⟩
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have dual (k : Fin (2*n)) : (k.val:ℝ)/n ∈ Icc (0:ℝ) 2 :=
    ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have s := h hn (l:=0) (r:=1) (z:=1) (L:=⟨0,medio i,1,0⟩) (g:=peso P i)
      le_rfl zero_le_one le_rfl (by norm_num) (by norm_num)
    simp only [densM,zero_mul,one_mul,add_zero,zero_add] at s
    exact s (fun _ _ => marCentro i) (fun _ ht => ht)
      (mRow hp _ (marCentro i)) (fun j => Or.inl ⟨(marCelda j).1,(marCelda j).2,rfl⟩)
  · intro j
    have s := h hn (l:=0) (r:=1) (z:=1) (L:=⟨1,0,0,medio j⟩) (g:=fun i => peso P i j)
      le_rfl zero_le_one le_rfl (by norm_num) (by norm_num)
    simp only [densM,zero_mul,one_mul,add_zero,zero_add] at s
    exact s (fun _ ht => ht) (fun _ _ => marCentro j)
      (mCol hp _ (marCentro j)) (fun i => Or.inl ⟨(marCelda i).1,(marCelda i).2,rfl⟩)
  · intro k
    let d := (k.val:ℝ)/n - 1
    have hd : d ∈ Icc (-1:ℝ) 1 := by
      dsimp only [d]; exact ⟨by linarith only [(dual k).1],by linarith only [(dual k).2]⟩
    have h₁ := hd.1
    have h₂ := hd.2
    have hLR : max 0 (-d) ≤ min 1 (1-d) :=
      max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))
    have hm {t : ℝ} (ht : t ∈ Icc (max 0 (-d)) (min 1 (1-d))) :
        d+t ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 := by
      obtain ⟨ha,hb⟩ := max_le_iff.mp ht.1
      obtain ⟨hc,he⟩ := le_min_iff.mp ht.2
      exact ⟨⟨by linarith,by linarith⟩,ha,hc⟩
    rw [sum_comm]
    have s := h hn (L:=⟨1,d,1,0⟩) (z:=1-P.resta d)
      (g:=fun j => ∑ i, if idD i j = k then peso P i j else 0)
      (le_max_left _ _) hLR (min_le_left _ _) (by norm_num) (by norm_num)
    have hd' : ∀ z : ℝ, z+d=d+z := fun z => add_comm z d
    simp only [densM,one_mul,add_zero,hd'] at s
    exact s (fun _ ht => (hm ht).1) (fun _ ht => (hm ht).2) (mDia hp d hd) (marD P k)
  · intro k
    let q := (k.val:ℝ)/n
    have h₁ : 0 ≤ q := (dual k).1
    have h₂ : q ≤ 2 := (dual k).2
    have hLR : max 0 (q-1) ≤ min 1 q :=
      max_le (le_min zero_le_one h₁) (le_min (by linarith) (by linarith))
    have hm {t : ℝ} (ht : t ∈ Icc (max 0 (q-1)) (min 1 q)) :
        q-t ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 := by
      obtain ⟨ha,hb⟩ := max_le_iff.mp ht.1
      obtain ⟨hc,he⟩ := le_min_iff.mp ht.2
      exact ⟨⟨by linarith,by linarith⟩,ha,hc⟩
    rw [sum_comm]
    have s := h hn (L:=⟨-1,q,1,0⟩) (z:=1-P.suma q)
      (g:=fun j => ∑ i, if idA i j = k then peso P i j else 0)
      (le_max_left _ _) hLR (min_le_left _ _) (by norm_num) (by norm_num)
    have hq' : ∀ z : ℝ, -z+q=q-z := by intro z;ring
    simp only [densM,one_mul,neg_one_mul,add_zero,hq'] at s
    exact s (fun _ ht => (hm ht).1) (fun _ ht => (hm ht).2) (mAnti hp q (dual k)) (marA P k)

end
end ReinasEnergia
