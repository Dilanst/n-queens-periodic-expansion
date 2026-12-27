import ReinasNewton.CriterioMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem juntaCiclica {a b : ℕ → ℝ} (ha : Ciclica a) (hb : Ciclica b) :
    Ciclica (fun n => a n + b n) := by
  obtain ⟨p,hp,he⟩ := ha
  obtain ⟨q,hq,hf⟩ := hb
  refine ⟨q*p,Nat.mul_pos hq hp,?_⟩
  intro n
  have periodoMultiplo {g : ℕ → ℝ} {l : ℕ} (h : Periodo g l) (u : ℕ) : Periodo g (u*l) := by
    intro v
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]
  change a (n+q*p) + b (n+q*p) = a n + b n
  have h := periodoMultiplo hf p n
  rw [Nat.mul_comm p q] at h
  rw [periodoMultiplo he q n,h]

theorem recobraMomento {W : ℕ → ℝ} {M a b : ℕ → ℕ → ℝ}
    (h : ErrorO 4 (fun n => W n - sumaMalla (enPares M) 3 n))
    (ha : Corte (M 0) a 3) (h₀ : Ciclica (b 0)) (h₁ : Ciclica (b 1)) :
    Corte W (dosTerminos a b) 3 ↔ Corte (M 1) b 1 := by
  have e (n : ℕ) : sumaMalla (enPares M) 3 n = M 0 n + M 1 n / (n:ℝ)^2 := by
    rw [sumaPares]
    norm_num [sum_range_succ]
  have ea (n : ℕ) : sumaMalla (dosTerminos a b) 3 n =
      sumaMalla a 3 n + sumaMalla b 1 n / (n:ℝ)^2 := by
    norm_num [sumaMalla,sum_range_succ,dosTerminos]
    ring
  have hc (i : ℕ) (hi : i ≤ 3) : Ciclica (dosTerminos a b i) := by
    unfold dosTerminos
    split
    · exact ha.1 _ hi
    apply juntaCiclica (ha.1 i hi)
    rcases show i-2 = 0 ∨ i-2 = 1 by omega with h'|h'
    · rwa [h']
    rwa [h']
  have he : ErrorO 4 (fun n => W n - (sumaMalla a 3 n + M 1 n / (n:ℝ)^2)) := by
    have z := sumarError h ha.2
    convert z using 1
    funext n
    rw [e]
    ring
  constructor
  · intro hw
    refine ⟨?_,?_⟩
    · intro i hi
      rcases show i = 0 ∨ i = 1 by omega with h₀'|h₁'
      · rwa [h₀']
      rwa [h₁']
    obtain ⟨C,N,hC,hc'⟩ := hw.2
    obtain ⟨D,L,hD,hd'⟩ := he
    refine ⟨C+D,max N L,add_nonneg hC hD,?_⟩
    intro n hn hp
    have hn' : (0:ℝ) < n := by exact_mod_cast hp
    have hh := (abs_sub _ _).trans (add_le_add (hc' n (le_of_max_le_left hn) hp)
      (hd' n (le_of_max_le_right hn) hp))
    dsimp only at hh ⊢
    rw [ea,show W n - (sumaMalla a 3 n + sumaMalla b 1 n / (n:ℝ)^2) -
      (W n - (sumaMalla a 3 n + M 1 n / (n:ℝ)^2)) =
      (M 1 n - sumaMalla b 1 n) / (n:ℝ)^2 by ring,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)^2),div_le_iff₀ (by positivity)] at hh
    apply hh.trans
    exact le_of_eq (by field_simp; ring)
  intro hb
  refine ⟨hc,?_⟩
  have z := sumarError he (desplazar hb.2 2)
  convert z using 1
  funext n
  rw [ea]
  ring

theorem primerMomento : LeyPrimerMomento := by
  intro F hf hg ι β X Y S d w hx hd s e U V M a b ha h₀ h₁
  have hU := (momentosFirmes hf hg hx hd s e 1 3 (by decide)).1
  have hV := (momentosProducto hf hg hd s e (fun _ => 1) 3).1
  exact ⟨recobraMomento hV ha h₀ h₁, recobraMomento hU ha h₀ h₁⟩

end
end ReinasNewton
