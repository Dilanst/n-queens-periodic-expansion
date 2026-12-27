import ReinasEnergia.GeoCentroMeta

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def geoId (j : Fin 6) : Fin 4 := if h : j.val < 2 then ⟨j.val,by omega⟩
  else if j.val < 4 then 2 else 3

theorem geoDist {i j : Fin 6} (h : enlace i j) : geoId i ≠ geoId j := by
  fin_cases i <;> fin_cases j <;> norm_num [geoId, enlace, detL, ax, ay] at * <;> decide

def SemiEnt (X : ℝ) := ∃ k : ℤ, X = k + 1/2

def TipoGeo (j : Fin 6) (X Y : ℝ) :=
  (geoId j = 0 ∧ SemiEnt X) ∨
  (geoId j = 1 ∧ SemiEnt Y) ∨
  (geoId j = 2 ∧ ∃ k : ℤ, X - Y = k ∧ k%2=(j.val:ℤ)%2) ∨
  (geoId j = 3 ∧ ∃ k : ℤ, X + Y = k ∧ k%2=(j.val:ℤ)%2)

theorem geoTipo {n : ℕ} (hn : 0 < n) {x : Linea} {X Y : ℝ} (hx : LineaDiscreta n x)
    (eq : ax x.1 * X + ay x.1 * Y = x.2) : TipoGeo x.1 (X*n) (Y*n) := by
  rcases x with ⟨i,t⟩
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h : (ax i * X + ay i * Y)*n = t*n := congrArg (fun a : ℝ => a*n) eq
  fin_cases i <;> norm_num [LineaDiscreta] at hx
  · obtain ⟨k,hk⟩ := hx
    refine Or.inl ⟨rfl, (k.val:ℤ), ?_⟩
    norm_num [ax, ay,hk,hn'] at h
    push_cast
    exact h
  · obtain ⟨k,hk⟩ := hx
    refine Or.inr (Or.inl ⟨rfl,(k.val:ℤ),?_⟩)
    norm_num [ax, ay,hk,hn'] at h
    push_cast
    exact h
  all_goals
    obtain ⟨k,_,hk,e⟩ := hx
    norm_num [ax,ay,e,hn'] at h
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,k,by linarith,by norm_num; exact hk⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,k,by linarith,by norm_num; exact hk⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,k,by linarith,by norm_num; exact hk⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,k,by linarith,by norm_num; exact hk⟩))

theorem geoTercios {X Y : ℝ} {a b : ℤ} (ha : X - Y = a) (hb : X + Y = b)
    (hh : a%2 ≠ b%2) : SemiEnt X ∧ SemiEnt Y := by
  have hx : (2:ℝ)*(((a+b)/2:ℤ):ℝ)+1 = (a:ℝ)+b := by
    exact_mod_cast (show (2:ℤ)*((a+b)/2)+1 = a+b from by omega)
  have hy : (2:ℝ)*(((b-a)/2:ℤ):ℝ)+1 = (b:ℝ)-a := by
    exact_mod_cast (show (2:ℤ)*((b-a)/2)+1 = b-a from by omega)
  exact ⟨⟨(a+b)/2,by linarith⟩,⟨(b-a)/2,by linarith⟩⟩

theorem geoPar {i j : Fin 6} {X Y : ℝ} (h : enlace i j)
    (a : TipoGeo i X Y) (b : TipoGeo j X Y) : SemiEnt X ∧ SemiEnt Y := by
  have ne := geoDist h
  have diff : (geoId i = 2 ∨ geoId i = 3) → (geoId j = 2 ∨ geoId j = 3) →
      (i.val : ℤ)%2 ≠ j.val%2 := by
    intro hi hj
    have hi' : ¬i.val < 2 := by
      intro hil
      simp only [geoId,dif_pos hil,Fin.ext_iff] at hi
      norm_num at hi
      omega
    have hj' : ¬j.val < 2 := by
      intro hjl
      simp only [geoId,dif_pos hjl,Fin.ext_iff] at hj
      norm_num at hj
      omega
    have := h.2
    omega
  rcases a with ⟨e,k,hk⟩|⟨e,k,hk⟩|⟨e,k,hk,ak⟩|⟨e,k,hk,ak⟩ <;>
    rcases b with ⟨d,l,hl⟩|⟨d,l,hl⟩|⟨d,l,hl,bl⟩|⟨d,l,hl,bl⟩
  · exact (ne (e.trans d.symm)).elim
  · exact ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  · exact ⟨⟨k,hk⟩,⟨k-l,by push_cast;linarith⟩⟩
  · exact ⟨⟨k,hk⟩,⟨l-k-1,by push_cast;linarith⟩⟩
  · exact ⟨⟨l,hl⟩,⟨k,hk⟩⟩
  · exact (ne (e.trans d.symm)).elim
  · exact ⟨⟨k+l,by push_cast;linarith⟩,⟨k,hk⟩⟩
  · exact ⟨⟨l-k-1,by push_cast;linarith⟩,⟨k,hk⟩⟩
  · exact ⟨⟨l,hl⟩,⟨l-k,by push_cast;linarith⟩⟩
  · exact ⟨⟨l+k,by push_cast;linarith⟩,⟨l,hl⟩⟩
  · exact (ne (e.trans d.symm)).elim
  · exact geoTercios hk hl (by rw [ak,bl]; exact diff (Or.inl e) (Or.inr d))
  · exact ⟨⟨l,hl⟩,⟨k-l-1,by push_cast;linarith⟩⟩
  · exact ⟨⟨k-l-1,by push_cast;linarith⟩,⟨l,hl⟩⟩
  · exact geoTercios hl hk (by rw [bl,ak]; exact Ne.symm (diff (Or.inr e) (Or.inl d)))
  · exact (ne (e.trans d.symm)).elim

theorem geoIndex {n : ℕ} (hn : 0 < n) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1)
    (hs : SemiEnt (t*n)) : ∃ i : Fin n, t = ((i.val:ℝ)+1/2)/n := by
  obtain ⟨k,hk⟩ := hs
  have hn' : (0:ℝ) < n := by positivity
  have h₀ : (-1:ℝ) < k := by linarith [mul_nonneg h.1 hn'.le]
  have h₁ : (k:ℝ) < n := by linarith [mul_le_mul_of_nonneg_right h.2 hn'.le]
  have k₀ : (-1:ℤ) < k := by exact_mod_cast h₀
  have k₁ : k < (n:ℤ) := by exact_mod_cast h₁
  refine ⟨⟨k.toNat,by omega⟩,(eq_div_iff hn'.ne').mpr ?_⟩
  have a : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
  exact hk.trans (by dsimp; rw [a])

theorem geoCentro : LeyGeoCentro := by
  intro n hn x y hx hy h
  obtain ⟨a,b⟩ := rectas x y h.1
  obtain ⟨s,t⟩ := geoPar h.1 (geoTipo hn hx a) (geoTipo hn hy b)
  obtain ⟨i,hi⟩ := geoIndex hn h.2.1 s
  obtain ⟨j,hj⟩ := geoIndex hn h.2.2 t
  exact ⟨i,j,hi,hj⟩

end
end ReinasEnergia
