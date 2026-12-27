import ReinasMomentos.RedDiscoMeta
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}
open ReinasOperador ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas


theorem radioRed : LeyRadioRed := by
  rintro F Y X V hV ι β S d w ⟨N,L,A,hL,hA,hw⟩ s e c
  have hu := altoPos
  have hr := analiticaP.1
  have hm : 0 < margenCauchy := by unfold margenCauchy; positivity
  have hs : Metric.closedBall (0:ℂ) margenCauchy ⊆ discoP :=
    Metric.closedBall_subset_ball (by unfold margenCauchy; linarith only [hr])
  suffices RadioUniforme c from ⟨this,sumaPorRadio this⟩
  apply (radioCauchy (M:=L*(A*(2*alto)^s.card)) (N:=max 128 N) hm (by positivity) ?_).2
  intro n hn hn'
  have hv := hV n (le_of_max_le_left hn)
  have H := hw n (le_of_max_le_right hn) hn'
  have hnr : (0:ℝ) < n := by exact_mod_cast hn'
  constructor
  · unfold productoC
    apply DifferentiableOn.div_const
    apply DifferentiableOn.sum
    intro i _
    apply DifferentiableOn.const_mul
    exact DifferentiableOn.finset_prod fun j _ =>
      (hv.2.2.2.2 (e n i j)).2.differentiableOn.mono hs
  intro t ht
  have ht' : ‖t‖ ≤ radioT bajo alto := by unfold margenCauchy at ht; linarith only [ht,hr]
  have hb := (hv.2.2.2.1 t ht').2.2
  unfold productoC
  rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => A*(2*alto)^s.card) fun i hi => ?_).trans ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_prod]
    refine mul_le_mul (H.2.2 i hi) ?_ (by positivity) hA
    simpa only [prod_const] using prod_le_prod
      (s:=s) (f:=fun j => ‖masaC (levanta (X n)) (V n t) (e n i j)‖)
      (g:=fun _ => 2*alto) (fun j _ => norm_nonneg _) (fun j _ => hb (e n i j))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right H.2.1 (by positivity : 0 ≤ A*(2*alto)^s.card)).trans_eq
    (by ring)

theorem discoTablero : LeyDiscoTablero := by
  obtain ⟨F,X,Y,hf,hg,hy,hx,_⟩ := alcance
  have he (n : ℕ) (hn : 128 ≤ n) := analiticaP.2 (by omega : 0 < n) (hx n hn).1
  choose v hv using he
  let V : ∀ n, ℂ → Indice n → ℂ := fun n => if h : 128 ≤ n then v n h else 0
  have hV : Familia X V := by
    intro n hn
    simp only [V,dif_pos hn]
    refine ⟨(hx n hn).1,(hx n hn).2,(hv n hn).2.2,?_,?_⟩
    · intro t ht
      obtain ⟨h₁,h₂,h₃⟩ := (hv n hn).1 t ht
      exact ⟨h₁,h₂,fun i => (h₃ i).2.2⟩
    · exact fun i => ⟨((hv n hn).2.1 i).1,((hv n hn).2.1 i).2.2⟩
  refine ⟨F,Y,X,V,hf,hg,hy,hV,?_,?_,?_⟩
  · intro n hn
    have h := hV n hn
    exact derivadaPotencial X (by omega : 0 < n) h.1 (V n) h.2.2.1
      (fun i => (h.2.2.2.2 i).1) (fun t ht => (h.2.2.2.1 t ht).2.1)
  · intro n hn t ht
    exact margenC (by omega : 0 < n) (hx n hn).1 ht _ ((hV n hn).2.2.2.1 t ht).1
  intro e c
  obtain ⟨hr,hb⟩ := radioRed hV
    (datosCuadrado (F:=F) (Y:=Y) (fun n hn => hy n (by omega))) parDoble e
  refine ⟨hr,hb,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  have hc (z : Fin n × Fin n) :
      masaC (levanta (X n)) (V n 0) (.inl z) = (p (X n) z.1 z.2 : ℂ) := by
    rw [(hV n hn).2.2.1,masaC,proyNula _ hp]
    simp only [Pi.zero_apply,sub_zero,add_zero,mul_one]
    rfl
  have h : productoC X V casillasDobles 2 parDoble pesoDoble e n 0 =
      (masaFisicaDos X n : ℂ) := by
    simp [productoC, e, casillasDobles,pesoDoble,parDoble,hc,prod_const,Fintype.sum_prod_type,
      masaFisicaDos,masaCuadrada]
  rw [h,Complex.ofReal_re]

theorem cruzCirculo : LeyCruzCirculo := by
  intro F X Y g hf hg hx hp I J M h A L R hi hj
  obtain ⟨t,ha,hb⟩ := cruzCompleta hf hg hx h hi hj
  have e := (momentoEnCirculo hf hg hx hp).1
  have e' : ErrorO 2 (fun n => observaDos Y (primeraPrueba g) n - observaDos Y (respuestaDos X) n) := by
    obtain ⟨C,N,hC,hc⟩ := e
    exact ⟨C,N,hC,fun n hn hn' => by rw [abs_sub_comm];exact hc n hn hn'⟩
  refine ⟨t,ha,?_⟩
  intro b h₀ h₁ c
  obtain ⟨hc,_,_,h₂,h₃⟩ := hb b h₀ h₁
  exact ⟨hc.trans ⟨pasaCorte e',pasaCorte e⟩,h₂,h₃⟩

end
end ReinasMomentos
