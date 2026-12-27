import ReinasMascara.Par
namespace ReinasMascara
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
open Filter
open scoped Topology
variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
    {x : Fin s → ℝ} {g : Fin r → ℝ} {δ γ : ℝ}

theorem calibreCerrado (J : Finset (Fin r)) (g : Fin r → ℝ) :
    IsClosed {v : Fin r → ℝ | calibre J g v} := by
  have he : {v : Fin r → ℝ | calibre J g v} =
      (⋂ j ∈ {j | j ∉ J}, {v : Fin r → ℝ | v j = 0}) ∩
      {v : Fin r → ℝ | (∑ j ∈ J, g j * v j) = 0} := by
    ext v
    simp [calibre]
  rw [he]
  apply IsClosed.inter
  · apply isClosed_biInter
    intro j _
    exact isClosed_eq (continuous_apply j) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

theorem existeEnCaja (a : Fin s → Finset (Fin r)) (I : Finset (Fin s)) (J : Finset (Fin r))
    (x : Fin s → ℝ) (g : Fin r → ℝ) :
    ∃ v : Fin r → ℝ, calibre J g v ∧ (∀ j, |v j| ≤ 1/4) ∧ valor a I J x v ≤ 0 ∧
      ∀ u, calibre J g u → (∀ j, |u j| ≤ 1/4) → valor a I J x v ≤ valor a I J x u := by
  let C := Set.Icc (fun _ : Fin r => -(1/4:ℝ)) (fun _ => (1/4:ℝ)) ∩
    {v : Fin r → ℝ | calibre J g v}
  have he (v : Fin r → ℝ) : v ∈ C ↔ calibre J g v ∧ (∀ j, |v j| ≤ 1/4) := by
    change ((∀ j, -(1/4:ℝ) ≤ v j) ∧ (∀ j, v j ≤ 1/4)) ∧ calibre J g v ↔ _
    constructor
    · exact fun h => ⟨h.2,fun j => abs_le.mpr ⟨h.1.1 j,h.1.2 j⟩⟩
    · exact fun h => ⟨⟨fun j => (abs_le.mp (h.2 j)).1,fun j => (abs_le.mp (h.2 j)).2⟩,h.1⟩
  have hc : IsCompact C := isCompact_Icc.inter_right (calibreCerrado J g)
  have h0 : (0 : Fin r → ℝ) ∈ C := (he _).mpr (by simp [calibre])
  have hcont : Continuous (valor a I J x) := by unfold valor lectura; fun_prop
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn ⟨_,h0⟩ hcont.continuousOn
  refine ⟨v, ((he v).mp hv).1, ((he v).mp hv).2,?_,fun u hu hU => hmin ((he u).mpr ⟨hu,hU⟩)⟩
  simpa [valor,lectura] using (show valor a I J x v ≤ valor a I J x 0 from hmin h0)

theorem cotaRecta (h : Banda a I J x g δ γ) (v u : Fin r → ℝ) (t : ℝ) :
    valor a I J x (fun j => v j + t*u j) - valor a I J x v ≤
      t*((∑ i ∈ I, cambia a x (fun j => v j + t*u j) i * lectura a u i) - ∑ j ∈ J, u j) := by
  have hl (i : Fin s) : lectura a (fun j => v j + t*u j) i = lectura a v i + t*lectura a u i :=
    by rw [lectura,lectura,lectura,sum_add_distrib,mul_sum]
  have hm : (∑ i ∈ I, x i * (Real.exp (lectura a (fun j => v j + t*u j) i) - 1)) -
      (∑ i ∈ I, x i * (Real.exp (lectura a v i) - 1)) ≤
      t * (∑ i ∈ I, cambia a x (fun j => v j + t*u j) i * lectura a u i) := by
    rw [←sum_sub_distrib,mul_sum]
    refine sum_le_sum ?_
    intro i hi
    rw [cambia,hl,Real.exp_add]
    have hu := mul_le_mul_of_nonneg_left (ReinasPaso.tangentes (t*lectura a u i)).2
      (mul_nonneg (h.pos i hi) (Real.exp_pos (lectura a v i)).le)
    linarith only [hu]
  unfold valor
  rw [sum_add_distrib,←mul_sum]
  linarith only [hm]

theorem estacionaCaja (h : Banda a I J x g δ γ) {v : Fin r → ℝ}
    (hv : calibre J g v) (hi : ∀ j, |v j| < 1/4)
    (hm : ∀ z, calibre J g z → (∀ j, |z j| ≤ 1/4) → valor a I J x v ≤ valor a I J x z)
    {u : Fin r → ℝ} (hu : calibre J g u) :
    (∑ i ∈ I, cambia a x v i * lectura a u i) - (∑ j ∈ J, u j) ≤ 0 := by
  let w : ℝ → Fin r → ℝ := fun t j => v j + t*u j
  let f : ℝ → ℝ := fun t => (∑ i ∈ I, cambia a x (w t) i * lectura a u i) - ∑ j ∈ J, u j
  have hw (t : ℝ) : calibre J g (w t) := by
    refine ⟨?_,?_⟩
    · intro j hj
      simp [w,hv.1 _ hj,hu.1 _ hj]
    · calc
        _ = (∑ j ∈ J, g j * v j) + t * (∑ j ∈ J, g j * u j) := by
          rw [mul_sum, ←sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          dsimp [w]
          ring
        _ = 0 := by rw [hv.2,hu.2];ring
  have hz : w 0 = v := by ext j; simp [w]
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, |w t j| ≤ 1/4 := by
    rw [Filter.eventually_all]
    intro j
    have hcont : Continuous (fun t => |w t j|) := by unfold w; fun_prop
    have hn : |w 0 j| < 1/4 := by rw [hz];exact hi j
    exact (hcont.continuousAt.eventually (eventually_lt_nhds hn)).mono fun _ h' => le_of_lt h'
  by_contra! h0
  have hp : 0 < f 0 := by dsimp only [f]; rw [hz]; exact h0
  have hc : Continuous f := by unfold f cambia lectura w; fun_prop
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t :=
    hc.continuousAt.eventually (eventually_gt_nhds hp)
  have hneg : ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨ht,hb⟩,ht'⟩ := (((he.and hg).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0)).and hneg).exists
  have hlt : t < 0 := ht'
  have le : 0 ≤ t * f t := (sub_nonneg.mpr (hm (w t) (hw t) hb)).trans (cotaRecta h v u t)
  exact (not_lt_of_ge le) (mul_neg_of_neg_of_pos hlt ht)

theorem minimo : LeyMinimo := by
  intro r s a I J x g δ γ h
  obtain ⟨v,hv,hbox,hm,hmin⟩ := existeEnCaja a I J x g
  refine ⟨v,hv,hbox,hm,?_⟩
  intro hi
  let y := cambia a x v
  let u := fun j => if j ∈ J then margen a I y j - 1 else 0
  have hu (j) (hj : j ∈ J) : u j = margen a I y j - 1 := if_pos hj
  have hcal : calibre J g u := by
    refine ⟨fun j hj => if_neg hj,?_⟩
    calc
      _ = (∑ j ∈ J, margen a I y j * g j) - ∑ j ∈ J, g j := by
        rw [←sum_sub_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [hu j hj];ring
      _ = 0 := by
        rw [←parMargen h.vive,h.sim,sub_zero]
        exact sum_eq_zero fun i hi' => by rw [h.nula i hi',mul_zero]
  have hle := estacionaCaja h hv hi hmin hcal
  rw [parMargen h.vive,←sum_sub_distrib] at hle
  have hsq : (∑ j ∈ J, (u j)^2) ≤ 0 := by
    apply le_trans (le_of_eq _) hle
    refine sum_congr rfl fun j hj => ?_
    rw [hu j hj]
    dsimp [y]
    ring
  intro j hj
  have hzero : (u j)^2 ≤ 0 := (single_le_sum (f:=fun k => (u k)^2)
    (fun k _ => sq_nonneg _) hj).trans hsq
  have hu0 : u j = 0 := by nlinarith
  exact sub_eq_zero.mp ((hu j hj).symm.trans hu0)

end
end ReinasMascara
