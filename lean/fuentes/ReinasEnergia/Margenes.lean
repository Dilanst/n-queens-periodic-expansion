import ReinasEnergia.Base
import ReinasEnergia.MargenesResto

namespace ReinasEnergia
open ReinasGanancia ReinasTaylor ReinasOperador Set Finset
noncomputable section
set_option maxHeartbeats 650000

def campoM (P : Perfil) (x y : ℝ) : ℝ :=
  (P.fila x * P.columna y) * (P.resta (x-y) * P.suma (x+y))

def CotaM (P : Perfil) (B : ℝ) : Prop :=
  ∀ l r : ℝ, ∀ x y : ℝ → ℝ,
    (∀ t ∈ Icc l r, x t ∈ Icc (0:ℝ) 1) → (∀ t ∈ Icc l r, y t ∈ Icc (0:ℝ) 1) →
    Lip l r 1 x → Lip l r 1 y → Cero l r B (fun t => campoM P (x t) (y t))

private theorem compM {f z : ℝ → ℝ} {l r u v B : ℝ} (hf : Cero u v B f)
    (h : ∀ t ∈ Icc l r, z t ∈ Icc u v) (hz : Lip l r 2 z) :
    Cero l r (B*2) (fun t => f (z t)) := by
  refine ⟨mul_nonneg hf.1 (by norm_num),fun t ht => (hf.2.1 _ (h t ht)).trans (by linarith [hf.1]),?_⟩
  intro a ha b hb
  rw [mul_assoc]
  exact (hf.2.2 _ (h a ha) _ (h b hb)).trans (mul_le_mul_of_nonneg_left (hz a ha b hb) hf.1)

private theorem prodM {f g : ℝ → ℝ} {l r B C : ℝ} (hf : Cero l r B f)
    (hg : Cero l r C g) : Cero l r (2*B*C) (fun t => f t * g t) := by
  simpa only [zero_add,pow_one] using (show Cero l r (2^(0+1)*B*C) (fun t => f t * g t) from
    productoSuave (p := 0) hf hg)

theorem cotaMGeneral {P : Perfil} {R C D S : ℝ} (hr : Cero 0 1 R P.fila)
    (hc : Cero 0 1 C P.columna) (hd : Cero (-1) 1 D P.resta)
    (hs : Cero 0 2 S P.suma) : ∃ B, CotaM P B := by
  refine ⟨2*(2*(R*2)*(C*2))*(2*(D*2)*(S*2)),?_⟩
  intro l r x y hx hy h₁ h₂
  refine prodM (prodM (compM hr hx ?_) (compM hc hy ?_))
    (prodM (compM (z := fun t => x t - y t) hd ?_ ?_)
           (compM (z := fun t => x t + y t) hs ?_ ?_))
  · intro a ha b hb
    exact (h₁ a ha b hb).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  · intro a ha b hb
    exact (h₂ a ha b hb).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  · intro t ht
    dsimp only
    exact ⟨by linarith [(hx t ht).1,(hy t ht).2],by linarith [(hx t ht).2,(hy t ht).1]⟩
  · intro a ha b hb
    rw [show x b-y b - (x a-y a) = (x b-x a) - (y b-y a) by ring]
    exact (abs_sub _ _).trans (by linarith only [h₁ a ha b hb,h₂ a ha b hb])
  · intro t ht
    dsimp only
    exact ⟨by linarith [(hx t ht).1,(hy t ht).1],by linarith [(hx t ht).2,(hy t ht).2]⟩
  · intro a ha b hb
    rw [show x b+y b - (x a+y a) = (x b-x a) + (y b-y a) by ring]
    exact (abs_add_le _ _).trans (by linarith only [h₁ a ha b hb,h₂ a ha b hb])

theorem cotaM {P : Perfil} (hp : Fisico P) : ∃ B, CotaM P B := by
  obtain ⟨R,hr⟩ := hp.r
  obtain ⟨C,hc⟩ := hp.c
  obtain ⟨D,hd⟩ := hp.d
  obtain ⟨S,hs⟩ := hp.s
  exact cotaMGeneral hr hc hd hs

private theorem unoM (l r : ℝ) : Lip l r 1 (fun t => t) := by
  intro a _ b _
  rw [one_mul]

private theorem fijaM (l r z : ℝ) : Lip l r 1 (fun _ => z) := by
  intro a _ b _
  rw [sub_self,abs_zero,one_mul]; exact abs_nonneg _

private theorem areaM {f g : ℝ → ℝ} {l r I w σ : ℝ} (h : Area l r f I)
    (h₀ : 0 < I+σ) (hw : w = (I+σ)⁻¹) (hg : ∀ t, g t = w * f t) :
    Area l r g (1 - σ*w) := by
  have h₁ : w*I = 1 - σ*w := by
    have h₂ : w*(I+σ) = 1 := by rw [hw, inv_mul_cancel₀ h₀.ne']
    linarith
  rw [← h₁,show g = fun t => w * f t from funext hg]
  exact escalarArea h w

theorem mRow {P : Perfil} (hp : Fisico P) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    Area 0 1 (campoM P x) 1 := by
  obtain ⟨I,h,h₀,hw⟩ := hp.fila x (by simpa using hx)
  have e := areaM (g := campoM P x) h h₀ hw (by intro y; unfold campoM; ring)
  simpa only [zero_mul,sub_zero] using e

theorem mCol {P : Perfil} (hp : Fisico P) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    Area 0 1 (fun x => campoM P x y) 1 := by
  obtain ⟨I,h,h₀,hw⟩ := hp.columna y (by simpa using hy)
  have e := areaM (g := fun x => campoM P x y) h h₀ hw (by intro x; unfold campoM; ring)
  simpa only [zero_mul,sub_zero] using e

theorem mDia {P : Perfil} (hp : Fisico P) (d : ℝ) (hd : d ∈ Icc (-1:ℝ) 1) :
    Area (max 0 (-d)) (min 1 (1-d)) (fun y => campoM P (d+y) y) (1-P.resta d) := by
  obtain ⟨I,h,h₀,hw⟩ := hp.resta d (by simpa using hd)
  have e := areaM (g := fun y => campoM P (d+y) y) h h₀ hw (by
    intro y
    dsimp only [campoM]
    rw [add_sub_cancel_right,show d+y+y = d+2*y by ring]; ring)
  simpa only [one_mul] using e

theorem mAnti {P : Perfil} (hp : Fisico P) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 2) :
    Area (max 0 (q-1)) (min 1 q) (fun y => campoM P (q-y) y) (1-P.suma q) := by
  obtain ⟨I,h,h₀,hw⟩ := hp.suma q (by simpa using hq)
  have e := areaM (g := fun y => campoM P (q-y) y) h h₀ hw (by
    intro y
    dsimp only [campoM]
    rw [sub_add_cancel,show q-y-y = q-2*y by ring]; ring)
  simpa only [one_mul] using e

theorem marCelda {n : ℕ} (j : Fin n) :
    0 ≤ (j.val:ℝ)/n ∧ ((j.val:ℝ)+1)/n ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast j.isLt)⟩

theorem marCentro {n : ℕ} (j : Fin n) : medio j ∈ Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold medio
  exact ⟨by positivity, le_trans (div_le_div_of_nonneg_right (by linarith) hn.le) (marCelda j).2⟩

theorem marD {n : ℕ} (P : Perfil) (k : Fin (2*n)) :
    let d := (k.val:ℝ)/n-1
    CeldasMargen (max 0 (-d)) (min 1 (1-d)) (fun y => campoM P (d+y) y)
     (fun j => ∑ i : Fin n, if idD i j = k then peso P i j else 0) := by
  intro d j
  dsimp only
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hN : (n:ℝ)/n = 1 := div_self hn.ne'
  by_cases hex : ∃ i : Fin n, idD i j = k
  · obtain ⟨i,hi⟩ := hex
    have ht : n + i.val = k.val + j.val := by
      have hk := congrArg Fin.val hi
      change n + i.val - j.val = k.val at hk
      omega
    have he : d + (j.val:ℝ)/n = (i.val:ℝ)/n := by
      have h : (n:ℝ) + i.val = (k.val:ℝ)+j.val := by exact_mod_cast ht
      dsimp only [d]
      calc
        _ = ((k.val:ℝ)+j.val)/n - 1 := by ring
        _ = _ := by rw [← h,add_div,hN];ring
    have hr : d + ((j.val:ℝ)+1)/n = ((i.val:ℝ)+1)/n := by rw [add_div,←add_assoc,he,add_div]
    left
    refine ⟨max_le (marCelda j).1 (by linarith only [he,(marCelda i).1]),
      le_min (marCelda j).2 (by linarith only [hr,(marCelda i).2]),?_⟩
    have hc : d + medio j = medio i := by unfold medio;rw [add_div,←add_assoc,he,add_div]
    rw [Finset.sum_eq_single i,if_pos hi]
    · change peso P i j = campoM P (d+medio j) (medio j)
      rw [hc];rfl
    · intro t _ hne
      apply if_neg
      intro hg
      have ht' := congrArg Fin.val hg
      change n + t.val - j.val = k.val at ht'
      exact hne (Fin.ext (by omega))
    · simp
  · right
    refine ⟨?_,sum_eq_zero fun i _ => if_neg (fun h => hex ⟨i,h⟩)⟩
    have dis : k.val+j.val+1 ≤ n ∨ 2*n ≤ k.val+j.val := by
      by_contra! hab
      apply hex
      refine ⟨⟨k.val+j.val-n,by omega⟩,Fin.ext ?_⟩
      change n + (k.val+j.val-n) - j.val = k.val
      omega
    rcases dis with h|h
    · left
      apply le_trans _ (le_max_right (0:ℝ) (-d))
      have hb : (k.val:ℝ) + j.val + 1 ≤ n := by exact_mod_cast h
      have hb' := div_le_div_of_nonneg_right hb hn.le
      rw [hN,add_div,add_div] at hb'
      rw [add_div]; dsimp only [d];linarith only [hb']
    · right
      apply le_trans (min_le_right (1:ℝ) (1-d))
      have hb : 2*(n:ℝ) ≤ k.val + (j.val:ℝ) := by exact_mod_cast h
      have hb' := div_le_div_of_nonneg_right hb hn.le
      rw [mul_div_assoc,hN,add_div] at hb'
      dsimp only [d];linarith only [hb']

theorem marA {n : ℕ} (P : Perfil) (k : Fin (2*n)) :
    let q := (k.val:ℝ)/n
    CeldasMargen (max 0 (q-1)) (min 1 q) (fun y => campoM P (q-y) y)
     (fun j => ∑ i : Fin n, if idA i j = k then peso P i j else 0) := by
  intro q j
  dsimp only
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hN : (n:ℝ)/n = 1 := div_self hn.ne'
  by_cases hex : ∃ i : Fin n, idA i j = k
  · obtain ⟨i,hi⟩ := hex
    have ht : i.val+j.val+1=k.val := congrArg Fin.val hi
    have he : q = ((i.val:ℝ)+1)/n + (j.val:ℝ)/n := by
      have h : (i.val:ℝ)+j.val+1 = k.val := by exact_mod_cast ht
      dsimp only [q]
      rw [← h];ring
    have hr : q = (i.val:ℝ)/n + ((j.val:ℝ)+1)/n := by rw [he];ring
    left
    refine ⟨max_le (marCelda j).1 (by linarith only [he,(marCelda i).2]),
      le_min (marCelda j).2 (by linarith only [hr,(marCelda i).1]),?_⟩
    have hc : q - medio j = medio i := by unfold medio;rw [he];ring
    rw [Finset.sum_eq_single i,if_pos hi]
    · change peso P i j = campoM P (q-medio j) (medio j)
      rw [hc];rfl
    · intro t _ hne
      apply if_neg
      intro hg
      have ht' : t.val+j.val+1=k.val := congrArg Fin.val hg
      exact hne (Fin.ext (by omega))
    · simp
  · right
    refine ⟨?_,sum_eq_zero fun i _ => if_neg (fun h => hex ⟨i,h⟩)⟩
    have dis : n+j.val+1 ≤ k.val ∨ k.val ≤ j.val := by
      by_contra! hab
      apply hex
      refine ⟨⟨k.val-j.val-1,by omega⟩,Fin.ext ?_⟩
      change (k.val-j.val-1) + j.val + 1 = k.val
      omega
    rcases dis with h|h
    · left
      apply le_trans _ (le_max_right (0:ℝ) (q-1))
      have hb : (n:ℝ)+j.val+1 ≤ k.val := by exact_mod_cast h
      have hb' := div_le_div_of_nonneg_right hb hn.le
      rw [add_div,add_div,hN] at hb'
      rw [add_div];dsimp only [q];linarith only [hb']
    · right
      apply le_trans (min_le_right (1:ℝ) q)
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) hn.le

/-- Una sola constante sirve para todas las fibras axiales y oblicuas.
Se incluyen los dos índices vacíos. -/
def Errores (n : ℕ) (P : Perfil) (R C D A : ℝ → ℝ) (ε : ℝ) : Prop :=
  (∀ i : Fin n, |(1/(n:ℝ)) * (∑ j : Fin n, peso P i j) - R (medio i)| ≤ ε) ∧
  (∀ j : Fin n, |(1/(n:ℝ)) * (∑ i : Fin n, peso P i j) - C (medio j)| ≤ ε) ∧
  (∀ k : Fin (2*n), |(1/(n:ℝ)) * (∑ i : Fin n, ∑ j : Fin n,
    if idD i j = k then peso P i j else 0) - D ((k.val:ℝ)/n-1)| ≤ ε) ∧
  (∀ k : Fin (2*n), |(1/(n:ℝ)) * (∑ i : Fin n, ∑ j : Fin n,
    if idA i j = k then peso P i j else 0) - A ((k.val:ℝ)/n)| ≤ ε)

theorem mallaGeneral {P : Perfil} {B : ℝ} (hB : CotaM P B)
    (R C D A : ℝ → ℝ)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, Area 0 1 (campoM P x) (R x))
    (hc : ∀ y ∈ Icc (0:ℝ) 1, Area 0 1 (fun x => campoM P x y) (C y))
    (hd' : ∀ d ∈ Icc (-1:ℝ) 1, Area (max 0 (-d)) (min 1 (1-d))
      (fun y => campoM P (d+y) y) (D d))
    (ha' : ∀ q ∈ Icc (0:ℝ) 2, Area (max 0 (q-1)) (min 1 q)
      (fun y => campoM P (q-y) y) (A q)) :
    ∀ n : ℕ, 0 < n → Errores n P R C D A (B/n) := by
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have dual (k : Fin (2*n)) : (k.val:ℝ)/n ∈ Icc (0:ℝ) 2 :=
    ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine restoMargen (g := peso P i) hn le_rfl zero_le_one le_rfl ?_ (hr (medio i) (marCentro i)) ?_
    · exact hB 0 1 (fun _ => medio i) (fun t => t)
        (fun _ _ => marCentro i) (fun _ ht => ht) (fijaM _ _ _) (unoM _ _)
    · exact fun j => Or.inl ⟨(marCelda j).1,(marCelda j).2,rfl⟩
  · intro j
    refine restoMargen (g := fun i => peso P i j) hn le_rfl zero_le_one le_rfl ?_ (hc (medio j) (marCentro j)) ?_
    · exact hB 0 1 (fun t => t) (fun _ => medio j)
        (fun _ ht => ht) (fun _ _ => marCentro j) (unoM _ _) (fijaM _ _ _)
    · exact fun i => Or.inl ⟨(marCelda i).1,(marCelda i).2,rfl⟩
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
    refine restoMargen hn (le_max_left _ _) hLR (min_le_left _ _) ?_ (hd' d hd) (marD P k)
    refine hB _ _ (fun t => d+t) (fun t => t)
      (fun _ ht => (hm ht).1) (fun _ ht => (hm ht).2) ?_ (unoM _ _)
    intro x _ y _
    rw [one_mul,add_sub_add_left_eq_sub]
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
    refine restoMargen hn (le_max_left _ _) hLR (min_le_left _ _) ?_ (ha' q (dual k)) (marA P k)
    refine hB _ _ (fun t => q-t) (fun t => t)
      (fun _ ht => (hm ht).1) (fun _ ht => (hm ht).2) ?_ (unoM _ _)
    intro x _ y _
    rw [one_mul,show q-y-(q-x) = -(y-x) by ring,abs_neg]

theorem margenesConResto {P : Perfil} (hp : Fisico P) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → Margenes n P (B/n) := by
  obtain ⟨B,hB⟩ := cotaM hp
  exact ⟨B,mallaGeneral hB (fun _ => 1) (fun _ => 1) (fun d => 1-P.resta d)
    (fun q => 1-P.suma q) (mRow hp) (mCol hp) (mDia hp) (mAnti hp)⟩

theorem margenes : LeyMargenes := by
  intro P hp ε hε
  obtain ⟨B,hB⟩ := margenesConResto hp
  obtain ⟨N,hN⟩ := exists_nat_gt (B/ε)
  refine ⟨N,?_⟩
  intro n h hn
  have hle : B/(n:ℝ) ≤ ε := by
    rw [div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast hn), mul_comm]
    exact (div_le_iff₀ hε).mp (hN.le.trans (by exact_mod_cast h))
  obtain ⟨hr,hc,hd,ha⟩ := hB n hn
  exact ⟨fun i => (hr i).trans hle, fun j => (hc j).trans hle,
    fun k => (hd k).trans hle, fun k => (ha k).trans hle⟩

end
end ReinasEnergia
