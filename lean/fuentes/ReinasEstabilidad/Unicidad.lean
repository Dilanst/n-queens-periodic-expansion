import ReinasEstabilidad.UnicidadMeta

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Filter Set
noncomputable section

theorem convergenciaNodal : LeyComparacionFisica → LeyConvergenciaNodal := by
  intro hcomp F hf hnorm ε he
  obtain ⟨C,_,hC⟩ := hcomp hf hnorm
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop (128:ℕ),eventually_ge_atTop N] with n hn hn'
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h : C/(n:ℝ)^2 ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_comm]
    exact (div_le_iff₀ he).mp (hN.le.trans
      ((show (N:ℝ) ≤ n by exact_mod_cast hn').trans (by nlinarith only [h1])))
  refine ⟨hn,?_⟩
  intro x hx heq
  obtain ⟨⟨hr,hc,hd,ha⟩,hp⟩ := hC hn hx heq
  exact ⟨⟨fun i => (hr i).trans h, fun j => (hc j).trans h,
    fun k => (hd k).trans h, fun k => (ha k).trans h⟩,fun i j => (hp i j).trans h⟩

/-- La cercanía en los mismos nodos para todo tamaño grande determina los
cuatro campos por continuidad, incluidos los extremos de sus dominios. -/
theorem coincidenPorAjuste {F G : Perfil} (hf : Fisico F) (hg : Fisico G)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Ajuste n F G ε) : Coinciden F G := by
  have determina {l r : ℝ} {d : ℕ → ℕ} {g : ∀ n, Fin (d n) → ℝ}
      (red : RedPrueba l r d g) {u v : ℝ → ℝ}
      (hu : ∃ B, Cero l r B u) (hv : ∃ B, Cero l r B v)
      (h₀ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i, |u (g n i) - v (g n i)| ≤ ε) :
      EqOn u v (Icc l r) := by
    obtain ⟨_,cu⟩ := hu
    obtain ⟨_,cv⟩ := hv
    have he := determinaRed red ((contDeControl cu).sub (contDeControl cv))
      (L:=atTop) le_rfl h₀
    intro t ht
    exact sub_eq_zero.mp (he t ht)
  have redD : RedPrueba (-1) 1 (fun n => 2*n) nd := by
    simpa only [nd,sub_eq_add_neg,show (-1:ℝ)+2 = 1 by norm_num] using redOblicua (-1)
  have redA : RedPrueba 0 2 (fun n => 2*n) na := by
    simpa only [na,zero_add,add_zero] using redOblicua 0
  exact ⟨determina redRC hf.r hg.r (fun ε he => (h ε he).mono fun _ ha => ha.1),
    determina redRC hf.c hg.c (fun ε he => (h ε he).mono fun _ ha => ha.2.1),
    determina redD hf.d hg.d (fun ε he => (h ε he).mono fun _ ha => ha.2.2.1),
    determina redA hf.s hg.s (fun ε he => (h ε he).mono fun _ ha => ha.2.2.2)⟩

/-- Se compara cada perfil con la misma tabla exacta del tamaño n.
De la existencia y unicidad discreta basta aquí la existencia. -/
theorem unicidadFisica : LeyComparacionFisica → LeyUnicidadFisica := by
  intro hcomp F G hf nf hg ng
  apply coincidenPorAjuste hf hg
  intro ε he
  have hε : 0 < ε/2 := by positivity
  filter_upwards [convergenciaNodal hcomp hf nf (ε/2) hε,
    convergenciaNodal hcomp hg ng (ε/2) hε] with n hF hG
  obtain ⟨x,⟨hx,heq⟩,_⟩ := unaTabla n hF.1
  have a := (hF.2 hx heq).1
  have b := (hG.2 hx heq).1
  have dos {u v w : ℝ} (hu : |w-u| ≤ ε/2) (hv : |w-v| ≤ ε/2) : |u-v| ≤ ε := by
    rw [abs_sub_comm] at hu
    exact (abs_sub_le u w v).trans ((add_le_add hu hv).trans_eq (add_halves ε))
  exact ⟨fun i => dos (a.1 i) (b.1 i), fun j => dos (a.2.1 j) (b.2.1 j),
    fun k => dos (a.2.2.1 k) (b.2.2.1 k),fun k => dos (a.2.2.2 k) (b.2.2.2 k)⟩

end
end ReinasEstabilidad
