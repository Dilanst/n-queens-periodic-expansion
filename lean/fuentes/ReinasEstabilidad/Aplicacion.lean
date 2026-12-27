import ReinasEstabilidad.AplicacionMetaV2

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasOperador ReinasTaylor ReinasGanancia ReinasL2
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {F : Perfil} {N : Nucleo Linea Espacio} {T C a : ℝ}

/-- La misma banda ampliada se usa para los cuatro tipos de línea y las casillas. -/
theorem ensanchaBanda {x : Tabla n} {l u L U : ℝ} (hx : Banda x l u)
    (hl : L ≤ l) (hu : u ≤ U) : Banda x L U := by
  have pasa {v : ℝ} (h : v ∈ Set.Icc l u) : v ∈ Set.Icc L U :=
    ⟨hl.trans h.1, h.2.trans hu⟩
  exact ⟨fun i => pasa (hx.r i), fun j => pasa (hx.c j), fun k => pasa (hx.d k),
    fun k => pasa (hx.a k), fun i j => pasa (hx.celda i j)⟩

theorem aplicaPerfil {e : ℝ} (ha : 0 ≤ a) (he : a ≤ e) (hn : 0 < n)
    {k : ℕ} (hk : k ≤ 1) :
    a*(1/(n:ℝ))^2 ≤ e*(1/(n:ℝ))^(k+1) := by
  have h1 : 1/(n:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n), one_mul]
    exact_mod_cast hn
  have h0 : 0 ≤ 1/(n:ℝ) := by positivity
  exact mul_le_mul he (pow_le_pow_of_le_one h0 h1 (by omega))
    (pow_nonneg h0 _) (ha.trans he)

theorem aplicaMargen (hs : LeyEstabilidad) (hb : LeyBandaExacta) (hz : LeyErrorCero)
    {L U B : ℝ} (hl : 0 < L) (hu : 0 < U) (hB : 0 ≤ B) (hn : 0 < n)
    {x y : Tabla n} (hx : Exacta x) (hr : x.r = x.c) (hy : y.r = y.c)
    (hc : Banda y L U) {k : ℕ} (hm : ErrorTabla y (B*(1/(n:ℝ))^(k+1))) (i j : Fin n) :
    |p x i j - p y i j| ≤ costeMargen a L U B * (1/(n:ℝ))^(k+1) := by
  have hp := hs hn (lt_min bajoPos hl) (lt_max_of_lt_right hu)
    (le_refl 0) (by positivity : 0 ≤ B*(1/(n:ℝ))^(k+1))
    (ensanchaBanda (hb hx) (min_le_left _ _) (le_max_left _ _))
    (ensanchaBanda hc (min_le_right _ _) (le_max_right _ _))
    (hz hx) hm hr hy
  refine (hp.2 i j).trans ?_
  rw [zero_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem aplicaOrdenes (hs : LeyEstabilidad) (hb : LeyBandaExacta) (hz : LeyErrorCero)
    (ha : 0 ≤ a)
    (hf : ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Exacta x → x.r = x.c →
      ∀ i j, |p x i j - peso F i j| ≤ a*(1/(n:ℝ))^2)
    (hc : PorCasillas F N T C a) :
    PorPerfil F N T C a ∧ PorMargenes F N T C a := by
  constructor
  · obtain ⟨n₀,h₀,h⟩ := hc a ha
    refine ⟨n₀,h₀,?_⟩
    intro n hn kn x hx hr k hk
    refine h n hn kn x hx hr _ k ?_ (fun _ => rfl)
    exact fun i j => (hf (h₀.trans hn) hx hr i j).trans (aplicaPerfil ha le_rfl kn hk)
  · intro L U B hl hu hB
    have he : a ≤ costeMargen a L U B := le_max_left _ _
    obtain ⟨n₀,h₀,h⟩ := hc _ (ha.trans he)
    refine ⟨n₀,h₀,?_⟩
    intro n hn kn x hx hr k y hy
    refine h n hn kn x hx hr _ k ?_ (fun hk => if_pos hk)
    intro i j
    split
    · exact (hf (h₀.trans hn) hx hr i j).trans (aplicaPerfil ha he kn (by omega))
    · obtain ⟨hy',hc',hm⟩ := hy (by omega)
      exact aplicaMargen hs hb hz hl hu hB kn hx hr hy' hc' hm i j

theorem aplicacion (hf : LeyComparacionFisica) (hs : LeyEstabilidad)
    (hb : LeyBandaExacta) (hz : LeyErrorCero) : LeyAplicacion := by
  refine ⟨unaTabla,?_⟩
  intro F hp hn
  obtain ⟨a,ha,hcomp⟩ := hf hp hn
  have hpesos {n : ℕ} (h : 128 ≤ n) {x : Tabla n} (hx : Exacta x)
      (hr : x.r = x.c) (i j : Fin n) :
      |p x i j - peso F i j| ≤ a*(1/(n:ℝ))^2 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    exact (hcomp h hx hr).2 i j
  obtain ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,aplica⟩ := inversaCasillas hp
  refine ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,?_⟩
  intro T C
  have casillas : PorCasillas F N T C a := by
    intro e he
    obtain ⟨m,H⟩ := aplica a e ha he
    refine ⟨max 128 m, le_max_left _ _, ?_⟩
    intro n h kn x hx hr v k hv hk
    exact H n (le_of_max_le_right h) kn (p x) v k
      (hpesos (le_of_max_le_left h) hx hr) hv hk
  exact ⟨a,ha,casillas,aplicaOrdenes hs hb hz ha hpesos casillas⟩

end
end ReinasEstabilidad
