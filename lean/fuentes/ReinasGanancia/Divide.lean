import ReinasGanancia.EnunciadosPuente
import ReinasTaylor.Indices
import ReinasExistencia.Fases

namespace ReinasGanancia
open ReinasTaylor Finset

/-- Se corta la malla abierta en la primera pared interior. Se conserva
el punto de la pared exactamente en las clases en que pertenece a la red. -/
theorem divide : LeyDivide := by
  intro p g f
  have sumar {X Y : ℕ → ℝ} (hX : Piezas p X) (hY : Piezas p Y) :
      Piezas p (fun n => X n + Y n) := by
    let H : ℕ → ℕ → ℝ := fun i => if i = 0 then X else Y
    have eq : (fun n => X n + Y n) = (fun n => ∑ i ∈ range 2, H i n) := by
      funext n
      simp [H, sum_range_succ]
    rw [eq]
    apply Piezas.suma
    intro i _
    by_cases hi : i = 0
    · simpa only [H, if_pos hi] using hX
    · simpa only [H, if_neg hi] using hY
  -- Los índices absolutos identifican el mismo punto en mallas contiguas.
  let red (q : Malla) (n : ℕ) : Finset ℤ :=
    (range (q.cuenta n)).image (fun k : ℕ => q.ini n + (k:ℤ))
  have pertenece (q : Malla) {n : ℕ} (hn : 0 < n) (i : ℤ) :
      i ∈ red q n ↔ q.A*n < i*q.D+q.E ∧ i*q.D+q.E < q.C*n := by
    rw [indices q n i hn]
    simp only [red, mem_image, mem_range, eq_comm]
  have expresa (q : Malla) (n : ℕ) :
      q.suma f n = (∑ i ∈ red q n, f (((i:ℝ)+(q.E:ℝ)/q.D)/n)) / (n:ℝ) := by
    unfold Malla.suma red
    have hinj : Function.Injective (fun k : ℕ => q.ini n + (k:ℤ)) := by
      intro k j h
      exact_mod_cast add_left_cancel h
    rw [sum_image hinj.injOn]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    unfold Malla.inicio
    push_cast
    congr 1
    ring
  have partir (N : ℕ) :
      ∀ q : Malla, q.C-q.A ≤ (N:ℤ) →
      (∀ i : ℤ, q.A ≤ i → i < q.C → Piezas p ((celda q.D q.E i q.positivo).suma f)) →
      Piezas p (q.suma f) := by
    induction N with
    | zero =>
      intro q hN
      have := q.orden
      omega
    | succ N ih =>
      intro q hN hc
      let K := q.A+1
      let iz := celda q.D q.E q.A q.positivo
      have hiz : Piezas p (iz.suma f) := hc q.A le_rfl q.orden
      have hAK : q.A < K := by unfold K; omega
      have hKC : K ≤ q.C := q.orden
      rcases hKC.eq_or_lt with hEq | hlt
      · have misma : iz = q := by
          cases q with
          | mk A C D E hd ho =>
            change A+1 = C at hEq
            subst C
            rfl
        rw [← misma]
        exact hiz
      let de : Malla := ⟨K, q.C, q.D, q.E, q.positivo, hlt⟩
      have hde : Piezas p (de.suma f) := by
        apply ih de
        · change q.C-K ≤ (N:ℤ)
          omega
        · exact fun i hKi hiC => hc i (hAK.le.trans hKi) hiC
      let muro := ReinasExistencia.lecturaFase K (-q.E) q.D 1
        (f ((K:ℝ)/q.D)) (fun _ => 0)
      have hmuro : Piezas p (fun n => muro n / n) :=
        Piezas.punto muro (ReinasExistencia.lectura_ciclica _ _ _ _ _ _ q.positivo one_pos)
      have eq : q.suma f = fun n => iz.suma f n + de.suma f n + muro n / n := by
        funext n
        by_cases hn : n = 0
        · subst n
          simp [Malla.suma]
        have hn' := Nat.pos_of_ne_zero hn
        have hnZ : (0:ℤ) < n := by exact_mod_cast hn'
        have h₁ := mul_lt_mul_of_pos_right hAK hnZ
        have h₂ := mul_lt_mul_of_pos_right hlt hnZ
        let T : ℤ := K*n-q.E
        let punto : Finset ℤ := if T%q.D = 0 then {T/q.D} else ∅
        have hit (h : T%q.D = 0) : T/q.D*q.D + q.E = K*n := by
          have he := Int.ediv_add_emod' T q.D
          rw [h, add_zero] at he
          rw [he]
          unfold T
          omega
        have enPunto (i : ℤ) : i ∈ punto ↔ i*q.D+q.E = K*n := by
          by_cases h : T%q.D = 0
          · simp only [punto, if_pos h, mem_singleton]
            constructor
            · rintro rfl
              exact hit h
            · intro hi
              exact mul_right_cancel₀ q.positivo.ne' (add_right_cancel (hi.trans (hit h).symm))
          · simp only [punto, if_neg h, Finset.not_mem_empty, false_iff]
            intro hi
            apply h
            apply Int.emod_eq_zero_of_dvd
            refine ⟨i, ?_⟩
            unfold T
            rw [← hi]
            ring
        have enIz (i : ℤ) : i ∈ red iz n ↔ q.A*n < i*q.D+q.E ∧ i*q.D+q.E < K*n :=
          pertenece iz hn' i
        have enDe (i : ℤ) : i ∈ red de n ↔ K*n < i*q.D+q.E ∧ i*q.D+q.E < q.C*n :=
          pertenece de hn' i
        have union : red q n = (red iz n ∪ red de n) ∪ punto := by
          ext i
          rw [pertenece q hn', mem_union, mem_union, enIz, enDe, enPunto]
          omega
        have disj : Disjoint (red iz n) (red de n) := by
          refine Finset.disjoint_left.mpr ?_
          intro i hi hj
          have hl := (enIz i).mp hi
          have hr := (enDe i).mp hj
          omega
        have disjP : Disjoint (red iz n ∪ red de n) punto := by
          refine Finset.disjoint_left.mpr ?_
          intro i hi hp
          rw [mem_union, enIz, enDe] at hi
          rw [enPunto] at hp
          omega
        have peso : (∑ i ∈ punto, f (((i:ℝ)+(q.E:ℝ)/q.D)/n)) = muro n := by
          simp only [muro, ReinasExistencia.lecturaFase, ReinasExistencia.faseAfin, mul_one,
            ← sub_eq_add_neg]
          change _ = if T%q.D = 0 then f ((K:ℝ)/q.D) else 0
          by_cases h : T%q.D = 0
          · simp only [punto, if_pos h, sum_singleton]
            have hv : ((T/q.D:ℤ):ℝ)*q.D+q.E = (K:ℝ)*n := by exact_mod_cast hit h
            have hd : (0:ℝ) < q.D := by exact_mod_cast q.positivo
            have hnR : (0:ℝ) < n := by exact_mod_cast hn'
            congr 1
            field_simp
            rw [hv]
            ring
          · simp [punto, h]
        rw [expresa q, expresa iz, expresa de, union, sum_union disjP, sum_union disj,
          peso, ← add_div, ← add_div]
        rfl
      rw [eq]
      exact sumar (sumar hiz hde) hmuro
  exact partir (g.C-g.A).toNat g (by omega)

end ReinasGanancia
