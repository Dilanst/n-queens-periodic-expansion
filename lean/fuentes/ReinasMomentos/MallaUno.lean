import ReinasMomentos.MallaMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

def ewS (s : ℕ) : ℝ := if s = 0 then 1 else if s = 1 then -1/2 else if s = 2 then 1/12 else 0

theorem ewTresS : PesosEuler 3 ewS := by
  intro s hs
  interval_cases s <;> norm_num [ewS, sum_range_succ, Nat.factorial]

theorem ewUnoS : PesosEuler 1 ewS := fun _ hs => ewTresS _ (hs.trans (by decide))

theorem cargaTresS : carga 3 ewS = 19/12 := by
  norm_num [carga, ewS, sum_range_succ,abs_div]

theorem cargaUnoS : carga 1 ewS = 3/2 := by
  norm_num [carga, ewS, sum_range_succ,abs_div]

variable {n : ℕ}

theorem tapaTresS (hn : 0 < n) (F : Campos) (x : ℝ) :
    evalExt F 3 n ewS x (x+(1/2)/n) = F 0 x - F 2 x / 24 / (n:ℝ)^2 := by
  rw [reagrupar _ _ _ _ _ _ hn]
  norm_num [extremo, ewS, sum_range_succ, Nat.factorial]
  ring

theorem tapaUnoS (hn : 0 < n) (F : Campos) (x : ℝ) :
    evalExt F 1 n ewS x (x+(1/2)/n) = F 0 x := by
  rw [reagrupar _ _ _ _ _ _ hn]
  norm_num [extremo, ewS, sum_range_succ, Nat.factorial]

theorem paredTresS (hn : 0 < n) (F : Campos) (x : ℝ) :
    evalExt F 3 n ewS x (x+1/n) = F 0 x + F 1 x / 2 / n + F 2 x / 12 / (n:ℝ)^2 := by
  rw [reagrupar _ _ _ _ _ _ hn]
  norm_num [extremo, ewS, sum_range_succ, Nat.factorial]
  ring

def centroNatS (n i : ℕ) := (0:ℝ)+(1/2)/n + (i:ℝ)/n

theorem desdoblaS (f : ℝ → ℝ) (n : ℕ) :
    centroS f n = (∑ i ∈ range n, f (centroNatS n i)) / (n:ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (centroNatS n i))]
  simp only [centroS,medio,centroNatS,zero_add,add_div,add_comm]

theorem limitesS (i : Fin n) : medio i ∈ Set.Ioo (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast i.pos
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨by unfold medio; positivity,(div_lt_iff₀ hn).mpr (by linarith)⟩

theorem centroComunS {p : ℕ} {M : ℝ} {F : Campos} (ha : Acotado p 0 1 M F)
    (he : PesosEuler p ewS) (hp : 1 ≤ p) (hn : 0 < n) :
    |centroS (F 1) n - (evalExt F p n ewS 1 (1+(1/2)/n) -
        evalExt F p n ewS 0 (0+(1/2)/n))| ≤
    (1-0+2)*carga p ewS * M / (n:ℝ)^(p+1) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have heq : (0:ℝ)+(1/2)/n+(n:ℝ)/n = 1+(1/2)/n := by rw [div_self h.ne']; ring
  have hle : (1/2:ℝ)/n ≤ 1/n := div_le_div_of_nonneg_right (by norm_num) h.le
  have H := recinto (m:=n) ha he hp hn zero_le_one (0+(1/2)/n)
    (by positivity) (by simpa using hle)
    (by rw [heq]; exact le_add_of_nonneg_right (by positivity))
    (by rw [heq]; linarith only [hle])
  rw [heq] at H
  rw [desdoblaS]
  exact H

theorem centroUnoS {M : ℝ} {F : Campos} (ha : Acotado 1 0 1 M F) (hn : 0 < n) :
    |centroS (F 1) n - areaS F| ≤ 5*M/(n:ℝ)^2 := by
  have H := centroComunS ha ewUnoS le_rfl hn
  rw [tapaUnoS hn,tapaUnoS hn,cargaUnoS] at H
  exact H.trans (div_le_div_of_nonneg_right (by linarith only [ha.1.noNeg]) (by positivity))

theorem aCorteS {f : ℕ → ℝ} {A B C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, 0 < n → |f n - (A + B / (n:ℝ)^2)| ≤ C/(n:ℝ)^4) :
    Corte f (coefS A B) 3 := by
  refine ⟨fun i _ => ⟨1,by decide, fun _ => rfl⟩,C,0,hc,?_⟩
  intro n _ hn
  simpa [sumaMalla, coefS, sum_range_succ] using h n hn

theorem centroTresS : LeyCentroS := by
  intro F M ha
  suffices h : ∀ n : ℕ, 0 < n →
      |centroS (F 1) n - (areaS F + bordeS F / (n:ℝ)^2)| ≤ 5*M/(n:ℝ)^4 from
    ⟨h,aCorteS (by linarith only [ha.1.noNeg]) h⟩
  intro n hn
  have H := centroComunS ha ewTresS (by decide) hn
  rw [tapaTresS hn,tapaTresS hn,cargaTresS] at H
  rw [show areaS F + bordeS F / (n:ℝ)^2 =
    F 0 1 - F 2 1 / 24 / (n:ℝ)^2 - (F 0 0 - F 2 0 / 24 / (n:ℝ)^2) by
      unfold areaS bordeS; ring]
  exact H.trans (div_le_div_of_nonneg_right (by linarith only [ha.1.noNeg]) (by positivity))

end
end ReinasMomentos

