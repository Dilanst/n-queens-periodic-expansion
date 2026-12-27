import ReinasMascara.HijaMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ} {g : Fin r → ℝ}
    {δ γ : ℝ} {e : Fin s}

/-- Una línea que sobrevive pierde sólo los cruces con las cuatro líneas de e.
Una masa que toque varias de ellas puede entrar varias veces en la cota. -/
theorem perdidaLinea (h : Banda a univ univ p g δ γ) (he : (a e).card = 4)
    (j : Fin r) (hj : j ∈ (a e)ᶜ) : margen a (retirados a e) p j ≤ 4*δ := by
  let f (i : Fin s) (k : Fin r) : ℝ := if j ∈ a i ∧ k ∈ a i then p i else 0
  have hf (i : Fin s) (k : Fin r) : 0 ≤ f i k :=
    ite_nonneg (h.pos i (mem_univ _)) le_rfl
  calc
    _ ≤ ∑ i : Fin s, ∑ k ∈ a e, f i k := by
      refine (sum_le_sum ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg fun k _ => hf i k))
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨k,hk⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hi).2
      obtain ⟨hki,hke⟩ := mem_inter.mp hk
      have hm := single_le_sum (f:=f i) (fun l _ => hf i l) hke
      simpa only [f,if_pos (And.intro hi' hki)] using hm
    _ = ∑ k ∈ a e, cruce a univ p j k := by
      rw [sum_comm]
      refine sum_congr rfl (fun k _ => ?_)
      rw [cruce,sum_filter]
    _ ≤ ∑ _k ∈ a e, δ := by
      refine sum_le_sum fun k hk => h.dos j (mem_univ _) k (mem_univ _) ?_
      exact fun h' => mem_compl.mp hj (h'.symm ▸ hk)
    _ = _ := by simp [he]

theorem lecturaCuadratica (v : Fin r → ℝ) (i : Fin s) (hi : (a i).card ≤ 4) :
    (lectura a v i)^2 ≤ 4 * ∑ j ∈ a i, (v j)^2 := by
  have h : (lectura a v i)^2 ≤ ((a i).card:ℝ) * ∑ j ∈ a i, (v j)^2 := by
    simpa only [lectura,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq (a i) (fun _ => (1:ℝ)) v
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (sum_nonneg fun _ _ => sq_nonneg _))

theorem margenPorCuadrados (I : Finset (Fin s)) (v : Fin r → ℝ) :
    (∑ i ∈ I, p i * ∑ j ∈ a i, (v j)^2) = ∑ j, margen a I p j * (v j)^2 := by
  calc
    _ = ∑ i ∈ I, ∑ j : Fin r, if j ∈ a i then p i * (v j)^2 else 0 := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [←sum_filter,mul_sum]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun j _ => ?_)
      rw [←sum_filter,margen,sum_mul]

theorem perdidaEnergia (h : Banda a univ univ p g δ γ) (he : (a e).card = 4)
    (v : Fin r → ℝ) (hv : calibre (a e)ᶜ g v) :
    energia a (retirados a e) p v ≤ 16*δ * ∑ j, (v j)^2 := by
  calc
    _ ≤ 4 * (∑ i ∈ retirados a e, p i * ∑ j ∈ a i, (v j)^2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (lecturaCuadratica v i (h.corta _ (mem_univ _))) (h.pos _ (mem_univ _))
    _ ≤ 4 * (∑ j, (4*δ) * (v j)^2) := by
      rw [margenPorCuadrados]
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
      intro j _
      by_cases hj : j ∈ (a e)ᶜ
      · exact mul_le_mul_of_nonneg_right (perdidaLinea h he j hj) (sq_nonneg _)
      · simp [hv.1 j hj]
    _ = _ := by rw [←mul_sum]; ring

/-- El calibre del hijo se conserva al extender con ceros. -/
theorem extiendeCalibre {v : Fin r → ℝ} {J : Finset (Fin r)} (h : calibre J g v) :
    calibre univ g v := by
  refine ⟨by simp, ?_⟩
  rw [←h.2]
  exact (sum_subset (subset_univ _) (fun j _ hj => by simp [h.1 j hj])).symm

theorem hija : LeyHija := by
  intro r s a p g δ γ e hd h hp he
  refine ⟨fun i _ => h.pos i (mem_univ _),fun i _ => h.corta i (mem_univ _),?_,
    fun i _ => h.nula i (mem_univ _),?_,?_,?_,?_⟩
  · intro i hi j hj
    apply mem_compl.mpr
    intro hj'
    exact mem_compl.mp hi
      (mem_filter.mpr ⟨mem_univ _,not_disjoint_iff_nonempty_inter.mpr ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩⟩)
  · have hn : (∑ j ∈ a e, g j) = 0 := h.nula e (mem_univ _)
    have hf := sum_add_sum_compl (a e) g
    rwa [hn,zero_add,h.sim] at hf
  · intro j hj
    have hall : margen a univ p j = 1 := hp j (mem_univ _)
    have hs : margen a (retirados a e) p j + margen a (retirados a e)ᶜ p j = 1 := by
      rw [←hall]
      simp only [margen,sum_filter]
      exact sum_add_sum_compl _ _
    have hpos : 0 ≤ margen a (retirados a e) p j := sum_nonneg fun i _ => h.pos i (mem_univ _)
    constructor
    · linarith only [perdidaLinea h he j hj,hs]
    · linarith only [hpos,hs]
  · intro j _ k _ hjk
    refine le_trans ?_ ((h.dos j (mem_univ _) k (mem_univ _) hjk).trans (by linarith only [hd]))
    unfold cruce
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
      (fun i _ _ => h.pos i (mem_univ _))
  · intro v hv
    have hg := h.gap v (extiendeCalibre hv)
    have hh : energia a (retirados a e) p v + energia a (retirados a e)ᶜ p v =
        energia a univ p v := sum_add_sum_compl _ _
    linarith only [perdidaEnergia h he v hv,hg,hh]

end
end ReinasMascara
