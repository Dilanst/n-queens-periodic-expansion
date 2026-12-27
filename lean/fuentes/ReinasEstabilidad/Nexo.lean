import ReinasEstabilidad.NexoMeta
import ReinasEstabilidad.Pulso
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

theorem armaEnlace {ι : Type} [Fintype ι] [DecidableEq ι]
    {q : ℕ} {W H G J : Matrix ι ι ℝ} {a e M T C B : ℝ}
    (hp : 0 < n) (hm : MallaInv H J (1/(n:ℝ)) T C)
    (ha : 0 ≤ a) (he : 0 ≤ e) (_hb : 0 ≤ B) (hh : Entradas H M)
    (hW : Entradas (W-H) (a*(1/(n:ℝ))^2))
    (hG : Entradas (W-G) (e*(1/(n:ℝ))^(q+1))) (h0 : 1 ≤ q ∨ G = H)
    (hc : 6*costeT T C (6*(a+e))*(1/(n:ℝ)) ≤ 1/2) :
    JuntaInversa n q B (max B (max T (M+(a+e)))) |costeCampo T C a e q| W G J := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h1 : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ)<n)).mpr (by simpa)
  have ht := transferir hm h1 ha he hc hW hG h0
  obtain ⟨X,hl,hx,extra⟩ := ht
  let D := max B (max T (M+(a+e)))
  have hg : Entradas G D := by
    have hh' := (cercania hm.positivo h1 ha he hW hG h0).2.1
    intro i j
    have hi := hh' i j
    rw [Matrix.sub_apply] at hi
    calc
      |G i j| = |H i j + (G i j - H i j)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ M+(a+e) := add_le_add (hh i j)
        (hi.trans (mul_le_of_le_one_right (add_nonneg ha he) (pow_le_one₀ hm.positivo.le h1)))
      _ ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨X,hl,hx,fun E hE i j => ?_⟩
  have hD : T ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  exact ⟨{ ι := ι, i := i, j := j, E := E, F := W, G := G, J := J, X := X,
           T := T, D := C, a := a, e := e, tam := hm.tam,
           hE := fun u v => (hE u v).trans (le_max_left _ _), hG := hg,
           hJ := fun u v => (hm.cota u v).trans hD, inversa := hl,
           transf := ⟨X,hl,hx,extra⟩, cota := le_abs_self _, exacta := rfl, corta := rfl }⟩

theorem nexo : LeyNexo := by
  intro F hf hn
  obtain ⟨δ,_,_,hδ⟩ := datosFisicos hf
  obtain ⟨N,M,hH,hc,hq,hK,hM,hm⟩ := mallaFisica hf hδ
  obtain ⟨a,ha,hs⟩ := comparacionFisica hf hn
  obtain ⟨N₁,hN,hk⟩ := ordenCorto hf hn
  refine ⟨N,hH,hc,hq,hK,?_⟩
  intro k q hq' B hB
  obtain ⟨E,hE,he⟩ := hk k
  let e := max E a
  have he' : 0 ≤ e := ha.trans (le_max_right _ _)
  let T := costeHilbert δ M (3*M)
  let C := costeHJ M T
  obtain ⟨N₂,h₂⟩ := exists_nat_gt (12*costeT T C (6*(a+e)))
  refine ⟨max B (max T (M+(a+e))),|costeCampo T C a e q|,max N₁ N₂,
    hB.trans (le_max_left _ _),abs_nonneg _,hN.trans (le_max_left _ _),?_⟩
  intro n h kn Y hY x hx hg
  have h₁ : N₁ ≤ n := le_of_max_le_left h
  have h₀ := hN.trans h₁
  have hh := hm n kn
  rw [hH] at hh
  have hp : (0:ℝ) < n := by exact_mod_cast kn
  have near (i j : Fin n) : |p x i j - peso F i j| ≤ a*(1/(n:ℝ))^2 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact (hs h₀ hx hg).2 i j
  apply armaEnlace kn hh ha he' hB
  · exact fun i j => hM.2.1 _ _
  · rw [← pesosPerfil kn F]
    exact (pesosEntradas kn (p x) (peso F) (by positivity)).mpr near
  · apply (pesosEntradas kn (p x) _ (by positivity)).mpr
    intro i j
    by_cases hz : q = 0
    · rw [nodosNewton,if_pos hz]
      exact (near i j).trans (aplicaPerfil ha (le_max_right _ _) kn (by omega))
    · rw [nodosNewton,if_neg hz]
      exact (he n h₁ Y hY x hx hg q hq' i j).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rcases Nat.eq_zero_or_pos q with hz|hz
    · right
      rw [nodosNewton,if_pos hz,pesosPerfil]
    exact Or.inl hz
  · have hbig : (N₂:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right h : N₂ ≤ n)
    rw [← mul_div_assoc,div_le_iff₀ hp]
    change 6 * costeT T C (6*(a+e)) * 1 ≤ _
    linarith only [h₂,hbig]

end
end ReinasEstabilidad
