import ReinasTercero.MargenD

/-! # Lema general: la suma en una etiqueta interior de un peso regular es regular

`mg_general` vale para cualquier red con una etiqueta interior que cumpla `mg_Datos`, con cualesquiera etiquetas
de fuera (también ninguna) y con valores en un espacio normado. Las mallas nuevas son los cruces de caras y
muros y las mallas que no dependen de la etiqueta interior. -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : Red (Option V)} {R' : Red V} {K : ℕ} {g : ℕ → (Option V → ℤ) → E} {k B : ℕ} {C : ℝ} {M : ℤ}
variable {N n : ℕ}

/-! ## 1. Muchos pasos con las etiquetas de fuera quietas -/

theorem mg_dentroMismo {m : ℕ} {y : Option V → ℤ} (h : ∀ F ∈ R.caras, 0 ≤ F.en n y ↔ 0 ≤ F.en m y) :
    R.dentro n y ↔ R.dentro m y := and_congr (forall₂_congr h) Iff.rfl

theorem mg_saltosCero (a : ℕ → ℤ → E) (k : ℕ) :
    ∀ i q, mg_saltos (List.replicate k 0) a i q = dif1^[k] (fun i => a i q) i := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro i q
    rw [List.replicate_succ,Function.iterate_succ_apply',dif1,← ih,← ih]
    show mg_saltos (List.replicate k 0) a (i+1) (q+0) - mg_saltos (List.replicate k 0) a i q = _
    rw [add_zero]

theorem mg_ponDoble (q p : ℤ) (x : V → ℤ) :
    (fun v => pon q x v + pon p (fun _ => 0) v + pon p (fun _ => 0) v) = pon (q+p+p) x := by
  rw [← mg_ponQuieto,← mg_ponQuieto]

theorem mg_difTres (D : mg_Datos R R' K) (h : mg_Cotas R g k B C M N) (hC : 0 ≤ C) (hn : N ≤ n) (hp : 0 < n)
    {T Q Z P : ℕ} {L : List ℤ} (hL : ∀ p ∈ L, R.licito (pon p fun _ => 0)) (hP : ∀ p ∈ L, |p| ≤ P) (hPB : P ≤ B)
    (h2 : ∀ F ∈ R.caras ++ R.muros, F.c none ≠ 0 → ∃ p, [p,p].Sublist L ∧ F.sube (pon p fun _ => 0) = 0)
    (h0 : (List.replicate k 0).Sublist L) (h00 : [(0:ℤ),0].Sublist L)
    (hT : P*L.length + 2*P + L.length ≤ T) (hQ : mg_giro (mg_formas R) * T ≤ Q)
    (hMQ : M + mg_giro (mg_formas R) * T ≤ Q) (hZ : P*L.length + 2*(K*L.length) ≤ Z) {M' : ℤ}
    (hM1 : M + mg_giro (mg_formas R) * T ≤ M') (hM2 : 2*(mg_giro (mg_formas R) * Q) ≤ M')
    (hn2 : 2*(mg_giro (mg_formas R)*mg_giro (mg_formas R)) + 2*(mg_giro (mg_formas R)*Q) < n) {x : V → ℤ}
    (hin : ∀ i ≤ L.length, R'.dentro (n+2*i) x) (hW : ∀ W ∈ R'.muros ++ R'.mallas, M' < |W.en n x|) :
    ‖(avance fun _ => 0)^[L.length] (mg_S (mg_H R g)) n x‖ ≤
      (2*K+2*Z+1)*n*(2^L.length*(C/(n:ℝ)^3)) + (mg_vivas R).length*(2*Q+1)*(2^L.length*(C/(n:ℝ)^2)) := by
  let a : ℕ → ℤ → E := fun i q => mg_H R g (n+2*i) (pon q x)
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hT' : (P:ℤ)*L.length + 2*P + L.length ≤ T := by exact_mod_cast hT
  have hP0 : (0:ℤ) ≤ P := Int.natCast_nonneg P
  have hPL : (0:ℤ) ≤ (P:ℤ)*L.length := by positivity
  have cerca {q q' : ℤ} (hq : |q'-q| ≤ T) (v : Option V) : |pon q' x v - pon q x v| ≤ T := by
    cases v
    · exact hq
    · simp [pon]
  -- una forma lejana conserva el signo, y un muro o una malla lejanos siguen lejos
  have sgn {F : Cara (Option V)} (hF : F ∈ mg_formas R) {q q' : ℤ} {j : ℕ} (hj : j ≤ T) (hq : |q'-q| ≤ T)
      (hl : (Q:ℤ) < |F.en n (pon q x)|) : 0 ≤ F.en n (pon q x) ↔ 0 ≤ F.en (n+2*j) (pon q' x) :=
    mg_signoLejos hF hQ hj (cerca hq) hl
  have lej {F : Cara (Option V)} (hF : F ∈ R.muros ++ R.mallas) {q q' : ℤ} {j : ℕ} (hj : j ≤ T)
      (hq : |q'-q| ≤ T) (hl : F.c none ≠ 0 → (Q:ℤ) < |F.en n (pon q x)|) : M < |F.en (n+2*j) (pon q' x)| := by
    have hF' : F ∈ mg_formas R := (List.mem_append.mp hF).elim mg_deMuro mg_deMalla
    have d := mg_deriva hF' (n := n) (j := j) (x := pon q x) (y := pon q' x) (T := T) (by exact_mod_cast hj)
      (cerca hq)
    have d1 := abs_sub_abs_le_abs_sub (F.en n (pon q x)) (F.en (n+2*j) (pon q' x))
    rw [abs_sub_comm] at d1
    have : M + mg_giro (mg_formas R) * T < |F.en n (pon q x)| := by
      by_cases c0 : F.c none = 0
      · rw [mg_enMuerta c0]
        refine hM1.trans_lt (hW _ ?_)
        exact (List.mem_append.mp hF).elim (fun h => List.mem_append_left _ (D.muros F h c0))
          fun h => List.mem_append_right _ (D.mallas F h c0)
      · exact hMQ.trans_lt (hl c0)
    linarith
  rw [mg_quieta (mg_finitaH D) L hp x]
  refine mg_cuenta hp (fun q hq => ?_) mg_vivasNo (x := x) (Q := Q) (by positivity) (by positivity)
    (fun q hq => ?_) fun q => ?_
  · -- fuera de la caja
    have := mg_parte (P := P) hP0 (a := a) (A := 0) le_rfl (List.nil_sublist L) hP (q := q)
      fun j hj q' hq' => by
      have hj' : (K:ℤ)*j ≤ K*L.length := by exact_mod_cast Nat.mul_le_mul_left K (by simpa using hj)
      have hZ' : (P:ℤ)*L.length + 2*(K*L.length) ≤ Z := by exact_mod_cast hZ
      have h1 := abs_sub_abs_le_abs_sub q q'
      rw [abs_sub_comm] at h1
      have h3 : mg_H R g (n+2*j) (pon q' x) = 0 := by
        refine mg_fuera D (by omega) ?_
        show _ < |q'|
        have : (K:ℤ)*(n+2*j:ℕ) = K*n+2*(K*j) := by push_cast; ring
        rw [this]; linarith
      show ‖mg_H R g (n+2*j) (pon q' x)‖ ≤ 0
      rw [h3,norm_zero]
    rw [mul_zero] at this
    exact norm_le_zero_iff.mp this
  · -- lejos de todas las formas
    refine mg_parte (P := P) hP0 (a := a) (by positivity) h0 hP fun j hj q' hq' => ?_
    rw [List.length_replicate] at hj
    have hjT : ∀ i ≤ k, j+i ≤ T := fun i hi => by
      have : L.length ≤ T := by omega
      omega
    have hqT : |q'-q| ≤ T := by linarith [(Int.natCast_nonneg L.length : (0:ℤ) ≤ L.length)]
    have e (i : ℕ) : n+2*j+2*i = n+2*(j+i) := by ring
    rw [mg_saltosCero,← quietoSucesion (mg_H R g),quietoCero]
    refine (mg_pasoQuieto h hC (n := n+2*j) (by omega) (by omega) (fun i hi => mg_dentroMismo fun F hF => ?_)
      fun W hW' => ?_).trans (masDiv hC hp _)
    · by_cases c0 : F.c none = 0
      · exact iff_of_true (mg_caraQuieta D hF c0 (hin j (by omega)) q')
          (by rw [e]; exact mg_caraQuieta D hF c0 (hin (j+i) (by omega)) q')
      · have hl := hq F (mg_viva (mg_deCara hF) c0)
        rw [e]
        exact (sgn (mg_deCara hF) (hjT 0 (Nat.zero_le _)) hqT hl).symm.trans
          (sgn (mg_deCara hF) (hjT i hi) hqT hl)
    · exact lej hW' (hjT 0 (Nat.zero_le _)) hqT fun c0 => hq W (mg_viva ((List.mem_append.mp hW').elim mg_deMuro
        mg_deMalla) c0)
  · -- en general: dos pasos paralelos a las caras y muros cercanos
    obtain ⟨p,hpL,hpar⟩ : ∃ p, [p,p].Sublist L ∧ ∀ F ∈ R.caras ++ R.muros, F.c none ≠ 0 →
        |F.en n (pon q x)| ≤ Q → F.sube (pon p fun _ => 0) = 0 := by
      by_cases hc : ∃ F ∈ R.caras ++ R.muros, F.c none ≠ 0 ∧ |F.en n (pon q x)| ≤ Q
      · obtain ⟨F,hF,c0,hF'⟩ := hc
        obtain ⟨p,hp1,hp2⟩ := h2 F hF c0
        exact ⟨p,hp1,fun G hG _ hG' => mg_separa (mg_deDos hF) (mg_deDos hG) c0 hF' hG' hn2
          (fun hc => hM2.trans_lt (hW _ (List.mem_append_right _ (D.cruces F hF G hG hc)))) hp2⟩
      · push_neg at hc
        exact ⟨0,h00,fun F hF c0 hF' => absurd hF' (not_le.mpr (hc F hF c0))⟩
    have hpm : p ∈ L := hpL.subset List.mem_cons_self
    have hpP := hP p hpm
    have hpl := hL p hpm
    refine mg_parte (P := P) hP0 (a := a) (by positivity) hpL hP fun j hj q' hq' => ?_
    have hj : j+2 ≤ L.length := hj
    have hLT : L.length ≤ T := by omega
    have hL0 : (0:ℤ) ≤ L.length := Int.natCast_nonneg _
    have hq0 : |q'-q| ≤ T := by linarith
    have hq1 : |q'+p-q| ≤ T := by
      rw [abs_le] at hq' hpP ⊢; constructor <;> linarith [hq'.1,hq'.2,hpP.1,hpP.2]
    have hq2 : |q'+p+p-q| ≤ T := by
      rw [abs_le] at hq' hpP ⊢; constructor <;> linarith [hq'.1,hq'.2,hpP.1,hpP.2]
    have e : mg_saltos [p,p] a j q' =
        avance (pon p fun _ => 0) (avance (pon p fun _ => 0) (mg_H R g)) (n+2*j) (pon q' x) := by
      simp only [avance,mg_ponQuieto,mg_ponDoble]; rfl
    rw [e]
    have i1 : R.dentro (n+2*j) (pon q' x) ↔ R.dentro (n+2*j+2) fun v => pon q' x v + pon p (fun _ => 0) v :=
      mg_dentroIff hpl fun F hF => by
        by_cases c0 : F.c none = 0
        · rw [mg_ponQuieto]
          exact iff_of_true (mg_caraQuieta D hF c0 (hin j (by omega)) q')
            (mg_caraQuieta D hF c0 (hin (j+1) (by omega)) (q'+p))
        · by_cases c : |F.en n (pon q x)| ≤ Q
          · rw [mg_enPaso,hpar F (List.mem_append_left _ hF) c0 c,add_zero]
          · rw [mg_ponQuieto]
            exact (sgn (mg_deCara hF) (by omega) hq0 (not_le.mp c)).symm.trans
              (sgn (j := j+1) (mg_deCara hF) (by omega) hq1 (not_le.mp c))
    refine (mg_pasoDos h hC (n := n+2*j) (by omega) (by omega) (mg_cotaPon (hpP.trans (by exact_mod_cast hPB))
      (by simp)) (mg_cotaPon (hpP.trans (by exact_mod_cast hPB)) (by simp)) hpl hpl i1 i1 (i1.trans
      (mg_dentroIff hpl fun F hF => ?_)) fun W hW' => ?_).trans (masDiv hC hp _)
    · by_cases c0 : F.c none = 0
      · rw [mg_ponQuieto,mg_ponDoble]
        exact iff_of_true (mg_caraQuieta D hF c0 (hin (j+1) (by omega)) (q'+p))
          (mg_caraQuieta D hF c0 (hin (j+2) (by omega)) (q'+p+p))
      · by_cases c : |F.en n (pon q x)| ≤ Q
        · have := mg_enPaso F (n+2*j+2) (fun v => pon q' x v + pon p (fun _ => 0) v) (pon p fun _ => 0)
          rw [hpar F (List.mem_append_left _ hF) c0 c,add_zero] at this
          exact iff_of_eq (congrArg (0 ≤ ·) this.symm)
        · rw [mg_ponQuieto,mg_ponDoble]
          exact (sgn (j := j+1) (mg_deCara hF) (by omega) hq1 (not_le.mp c)).symm.trans
            (sgn (j := j+2) (mg_deCara hF) (by omega) hq2 (not_le.mp c))
    · by_cases c : W.c none ≠ 0 ∧ |W.en n (pon q x)| ≤ Q
      · have := hpar W (List.mem_append_right _ hW') c.1 c.2
        exact Or.inr ⟨this,this⟩
      · exact Or.inl (lej (List.mem_append_left _ hW') (by omega) hq0 fun c0 => lt_of_not_ge fun h => c ⟨c0,h⟩)

/-! ## 2. Los pasos y las mallas nuevas -/

/-- Dos pasos paralelos a cada forma de la lista. -/
theorem mg_lista (R : Red (Option V)) (L : List (Cara (Option V)))
    (h : ∀ F ∈ L, F.c none ≠ 0 → ∃ p, R.licito (pon p fun _ => 0) ∧ F.sube (pon p fun _ => 0) = 0) :
    ∃ l : List ℤ, (∀ p ∈ l, R.licito (pon p fun _ => 0)) ∧
      ∀ F ∈ L, F.c none ≠ 0 → ∃ p, [p,p].Sublist l ∧ F.sube (pon p fun _ => 0) = 0 := by
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons F L ih =>
    obtain ⟨l,h1,h2⟩ := ih fun G hG => h G (List.mem_cons_of_mem _ hG)
    by_cases c0 : F.c none = 0
    · refine ⟨l,h1,fun G hG hG0 => ?_⟩
      rcases List.mem_cons.mp hG with rfl | hG
      · exact absurd c0 hG0
      · exact h2 G hG hG0
    · obtain ⟨p,hp,hp'⟩ := h F List.mem_cons_self c0
      refine ⟨p::p::l,fun r hr => ?_,fun G hG hG0 => ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hp
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hp
          · exact h1 r hr
      · rcases List.mem_cons.mp hG with rfl | hG
        · exact ⟨p,((List.nil_sublist l).cons₂ p).cons₂ p,hp'⟩
        · obtain ⟨r,hr,hr'⟩ := h2 G hG hG0
          exact ⟨r,(hr.cons p).cons p,hr'⟩

theorem mg_cotaPasos (l : List ℤ) : ∃ P : ℕ, ∀ p ∈ l, |p| ≤ P := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P+p.natAbs,fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · push_cast; linarith [(Int.natCast_nonneg P : (0:ℤ) ≤ P)]
    · push_cast; linarith [hP r hr,abs_nonneg p]

/-- Las mallas nuevas: los cruces de caras y muros, y las mallas sin etiqueta interior. -/
def mg_mallas (R : Red (Option V)) : List (Cara V) :=
  (((R.caras ++ R.muros) ×ˢ (R.caras ++ R.muros)).map (fun p => mg_cruce p.1 p.2) ++
    (R.mallas.filter fun F => F.c none = 0).map mg_res).filter fun W => W.c ≠ 0

theorem mg_mallasNo : ∀ W ∈ mg_mallas R, W.c ≠ 0 := fun W hW => by simpa using (List.mem_filter.mp hW).2

theorem mg_cruceEsta {F G : Cara (Option V)} (hF : F ∈ R.caras ++ R.muros) (hG : G ∈ R.caras ++ R.muros)
    (h : (mg_cruce F G).c ≠ 0) : mg_cruce F G ∈ mg_mallas R :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨(F,G),List.mem_product.mpr ⟨hF,hG⟩,rfl⟩),
    by simpa using h⟩

theorem mg_mallaEsta (hR : ∀ W ∈ R.mallas, W.c ≠ 0) {F : Cara (Option V)} (hF : F ∈ R.mallas)
    (h : F.c none = 0) : mg_res F ∈ mg_mallas R := by
  refine List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨F,List.mem_filter.mpr ⟨hF,by simpa⟩,
    rfl⟩),?_⟩
  have : (mg_res F).c ≠ 0 := fun h0 => hR F hF (by
    funext v; cases v
    · exact h
    · exact congrFun h0 _)
  simpa using this

/-! ## 3. El lema general -/

theorem mg_crece (D : mg_Datos R R' K) (hg : Regular R g) : mg_Crece R' (mg_S (mg_H R g)) := by
  obtain ⟨k,hg⟩ := hg
  obtain ⟨l,hl,hl2⟩ := mg_lista R (R.caras ++ R.muros) D.paralelo
  have hcero : R.licito (pon 0 fun _ => 0) := D.licito _ fun π _ => by simp
  let L := l ++ List.replicate (k+2) 0
  have hL : ∀ p ∈ L, R.licito (pon p fun _ => 0) := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact hl p hp
    · rw [List.eq_of_mem_replicate hp]; exact hcero
  obtain ⟨P,hP⟩ := mg_cotaPasos L
  refine ⟨L.length,fun B₀ => ?_⟩
  obtain ⟨P₀,he⟩ := D.extremos B₀
  let B := B₀+P₀+P
  obtain ⟨C,M,N,hC,h⟩ := hg B
  let κ := mg_giro (mg_formas R)
  have hκ : 0 ≤ κ := mg_giroPos _
  let T := P*L.length + 2*P + L.length + 2*B + 2
  let Q := M.toNat + (κ*T).toNat
  have hκT : 0 ≤ κ*T := by positivity
  have hQ : κ*T ≤ Q := by simp only [Q]; push_cast; omega
  have hMQ : M + κ*T ≤ Q := by simp only [Q]; push_cast; omega
  obtain ⟨M₁,N₁,he⟩ := he Q
  let Z := P*L.length + 2*(K*L.length) + 4*K + 2*B
  let Y : ℝ := (2*K+2*Z+1) + (mg_vivas R).length*(2*Q+1)*2
  have hY : 0 ≤ Y := by positivity
  have hY1 : (2*K+1:ℝ) ≤ Y := by
    have : (0:ℝ) ≤ 2*Z := by positivity
    have : (0:ℝ) ≤ (mg_vivas R).length*(2*Q+1)*2 := by positivity
    simp only [Y]; linarith
  have p2 : (1:ℝ) ≤ 2^L.length := one_le_pow₀ one_le_two
  have hYC : Y*C ≤ Y*(2^L.length*C) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hC p2) hY
  refine ⟨Y*(2^L.length*C),max M₁ (max (M+κ*T) (2*(κ*Q))),N+N₁+(2*(κ*κ)+2*(κ*Q)+1).toNat,by positivity,
    fun n hn hp x => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have n1 : N ≤ n := by omega
  have n2 : n ≥ N₁ := by omega
  have n3 : 2*(κ*κ)+2*(κ*Q) < n := by omega
  have hB₀ : ((B₀:ℕ):ℤ) ≤ B := by exact_mod_cast (by omega : B₀ ≤ B)
  have hP₀ : ((P₀:ℕ):ℤ) ≤ B := by exact_mod_cast (by omega : P₀ ≤ B)
  have hTB : 2*B ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have hZ1 : 4*K+2*B ≤ Z := by omega
  refine ⟨fun _ => ?_,fun s hs hls ha hb => ?_,fun s t hs ht hls hlt ha hb hb' hc hW => ?_,fun hin hW => ?_⟩
  · refine (mg_difCero D h hC n1 hp x).trans (mul_le_mul_of_nonneg_right ?_ hx.le)
    exact (mul_le_mul_of_nonneg_right hY1 hC).trans hYC
  · refine (mg_difUno D h hC n1 hp hTB hT2 hQ hZ1 (fun v => (hs v).trans hB₀) hls ha hb).trans (le_trans ?_ hYC)
    refine le_of_eq ?_
    simp only [Y]; field_simp; ring
  · obtain ⟨p,p',hp1,hp2,hp3,hp4,hf⟩ := he n n2 x s t hs ht hls hlt ha fun W hW' =>
      (hW W hW').imp (lt_of_le_of_lt (le_max_left _ _)) id
    refine (mg_difDos D h hC n1 hp hTB hT2 hQ (by linarith) hZ1 (mg_cotaPon (hp1.trans hP₀) fun v =>
      (hs v).trans hB₀) (mg_cotaPon (hp2.trans hP₀) fun v => (ht v).trans hB₀) hp3 hp4 ha hb hb' hc
      (fun W hW' => (hW W hW').imp (lt_of_le_of_lt ((by linarith : M ≤ M+κ*T).trans ((le_max_left _ _).trans
        (le_max_right _ _)))) id) hf).trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hYC hx.le))
    simp only [Y]; field_simp; ring
  · refine (mg_difTres (T := T) (Q := Q) (Z := Z) D h hC n1 hp hL hP (by omega) (fun F hF c0 => ?_)
      ((List.replicate_sublist_replicate 0).mpr (by omega) |>.trans (List.sublist_append_right _ _))
      ((List.replicate_sublist_replicate (m := 2) (0:ℤ)).mpr (by omega)
        |>.trans (List.sublist_append_right _ _))
      (by omega) hQ hMQ (by omega) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans
      (le_max_right _ _)) n3 hin hW).trans ?_
    · obtain ⟨p,hp1,hp2⟩ := hl2 F hF c0
      exact ⟨p,hp1.trans (List.sublist_append_left _ _),hp2⟩
    · have aux : 0 ≤ (mg_vivas R).length*(2*Q+1)*(2^L.length*(C/(n:ℝ)^2)) := by positivity
      calc _ = (2*K+2*Z+1)*(2^L.length*C)/(n:ℝ)^2 + (mg_vivas R).length*(2*Q+1)*(2^L.length*(C/(n:ℝ)^2)) := by
            congr 1; field_simp; ring
        _ ≤ (2*K+2*Z+1)*(2^L.length*C)/(n:ℝ)^2 + 2*((mg_vivas R).length*(2*Q+1)*(2^L.length*(C/(n:ℝ)^2))) := by
            linarith
        _ = _ := by simp only [Y]; ring

/-- LEMA GENERAL. La suma normalizada en la etiqueta interior de un peso regular es regular. -/
theorem mg_general (D : mg_Datos R R' K) (hg : Regular R g) :
    Regular R' fun n x => (1/(n:ℝ)) • mg_S (mg_H R g) n x := (mg_crece D hg).regular

end
end ReinasTercero
