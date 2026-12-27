import ReinasNewton.RedFirmeMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasGanancia ReinasOperador ReinasExistencia Finset
noncomputable section
set_option maxHeartbeats 900000

theorem redFirme : LeyRedFirme := by
  intro F hf hg
  obtain ⟨N,hN,h⟩ := fuerte hf hg
  refine ⟨N,hN,?_⟩
  intro k
  obtain ⟨C,hC,hk⟩ := h k
  let E := alto * Real.exp 1 * (C+1)
  have hE : 0 < E := mul_pos (mul_pos altoPos (Real.exp_pos _)) (by positivity)
  refine ⟨E,hE,?_⟩
  intro ι β S s w e X Y d M L A hL hA hx ht hw f g U V q hq
  have hr : RedAcotada S s w f g d q (max M N) L A (max 1 (alto+E)) E := by
    apply redPorCasillas (X:=X) (Y:=Y) (k:=k) s e hL hA hE ht hw
    intro n hn hp
    obtain ⟨ha,hb,hc⟩ := hx n (le_of_max_le_left hn) hp
    refine ⟨ha,?_⟩
    intro i j
    let u : Indice n := .inl (i,j)
    obtain ⟨h₁,h₂⟩ := hk n (le_of_max_le_right hn) (Y n) hc (X n) ha hb u
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp
    have hlog : |Y n k u - levanta (X n) u| ≤ (C+1)/(n:ℝ)^(q+1) :=
      h₁.trans ((div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ hn' (show q+1 ≤ 2^(k+1) from hq))).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))
    refine (amplio (bandaLevanta ha u) hlog (h₂.trans (by norm_num))).trans_eq ?_
    rw [← mul_div_assoc,div_pow,one_pow,mul_one_div]
  exact ⟨hr,redEquivalente F hr⟩

theorem momentosFirmes : LeyMomentosFirmes := by
  intro F hf hg ι β X Y S d w hx datos s e k q hq U V
  obtain ⟨he,hr,ha⟩ := momentosProducto hf hg datos s e (fun _ => k) q
  obtain ⟨M,L,A,hL,hA,hM⟩ := datos
  obtain ⟨_,_,h⟩ := redFirme hf hg
  obtain ⟨_,_,hk⟩ := h k
  have hxy (n : ℕ) (hn : max M 128 ≤ n) (hp : 0 < n) :
      Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n) :=
    ⟨(hx n (le_of_max_le_right hn)).1,(hx n (le_of_max_le_right hn)).2,
      (hM n (le_of_max_le_left hn) hp).1⟩
  obtain ⟨_,herr,hrama,hcorte⟩ := hk (S:=S) s (w:=w) e (d:=d) hL hA hxy
    (fun n hn hp => (hM n (le_of_max_le_left hn) hp).2.1)
    (fun n hn hp => (hM n (le_of_max_le_left hn) hp).2.2) q hq
  refine ⟨?_,fun h' => hrama.mp (hr h'),fun a h' => (hcorte _).mp (ha a h')⟩
  simpa only [sub_add_sub_cancel] using sumarError herr he

theorem cortesFirmes : LeyCortesFirmes := by
  intro F hf hg ι β X Y S d w hx datos s e a ha U b
  have hc (q : ℕ) : Corte U (b q) q :=
    (momentosFirmes hf hg hx datos s e (Nat.log 2 q) q
      (Nat.lt_pow_succ_log_self (by decide) q)).2.2 (a q) (ha q)
  intro q
  have eq (i : ℕ) (hi : i ≤ q) : b i i = b q i :=
    unicidadCorte (hc i) (hc q) i le_rfl hi
  refine ⟨⟨fun i _ => (hc i).1 i le_rfl,?_⟩,eq⟩
  have hs : sumaMalla (fun i => b i i) q = sumaMalla (b q) q := by
    funext n
    unfold sumaMalla
    exact sum_congr rfl (fun i hi => congrArg (fun t : ℕ → ℝ => t n / (n:ℝ)^i)
      (eq i (Nat.le_of_lt_succ (mem_range.mp hi))))
  rw [hs]
  exact (hc q).2

end
end ReinasNewton
