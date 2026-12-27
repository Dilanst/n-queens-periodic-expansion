import ReinasMomentos.MallaPerfilMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

open ReinasGanancia ReinasEstabilidad

theorem dentroCeldaS (g : Malla) (i : ℤ) (hi : g.A ≤ i) (hj : i < g.C) :
    let t := ReinasGanancia.celda g.D g.E i g.positivo
    g.iz ≤ t.iz ∧ t.de ≤ g.de := by
  have hp : (0:ℝ) < g.D := by exact_mod_cast g.positivo
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) hp.le,
    div_le_div_of_nonneg_right (by exact_mod_cast (show i+1 ≤ g.C by omega)) hp.le⟩

/-- Refinar para una sección y multiplicar por su peso en cada celda.
Los cruces siguientes se alinean sobre esa misma celda, sin suponer
que las rectas tengan una partición común de antemano. -/
theorem seccionesS : LeySeccionesS := by
  classical
  intro P hP β s L g a p A hs ha
  induction s using Finset.induction_on generalizing g a A with
  | empty =>
    simp only [prod_empty,mul_one]
    exact Piezas.tramo g a A (uniforme (datosRed g).1 ha)
  | @insert j s hj ih =>
    obtain ⟨hr,ht⟩ := hs j (mem_insert_self j s)
    obtain ⟨q,hq,clean⟩ := alinea g (L j) hr ht (p+1)
    obtain ⟨B,_,ad⟩ := seccionesAdmisibles hP (p+1)
    rw [← (conservaEscala g q hq).2.2]
    apply divide
    intro i lo up
    let t := ReinasGanancia.celda (q*g.D) (q*g.E) i (mul_pos hq g.positivo)
    have hsub : g.iz ≤ t.iz ∧ t.de ≤ g.de := by
      rw [← (conservaEscala g q hq).1,← (conservaEscala g q hq).2.1]
      exact dentroCeldaS (escala g q hq) i lo up
    have ht' : ∀ k ∈ s, RacionalL (L k) ∧ EnTablero t (L k) := by
      intro k hk
      obtain ⟨hrk,hk'⟩ := hs k (mem_insert_of_mem hk)
      exact ⟨hrk,fun z hz => hk' z ⟨hsub.1.trans hz.1,hz.2.trans hsub.2⟩⟩
    have hL := ad (L:=L j) (datosRed t).1
      (le_max_left |(L j).sx| |(L j).sy|) (le_max_right _ _) (clean i lo up)
    have hw := productoSuave (restringeSuave ha hsub.1 hsub.2) (pesoFisico hL)
    simpa only [prod_insert hj, mul_assoc] using ih t _ _ ht' hw

theorem inicialS : LeyInicialS := by
  intro P Y hf hg β s L a e hs ha hy u
  obtain ⟨N,hN⟩ := hy
  let f (x : ℝ) := a x * ∏ j ∈ s, densidad P (L j) x
  have eq (n : ℕ) (hn : N ≤ n) (hp : 0 < n) : u n = centroS f n := by
    obtain ⟨ht,he⟩ := hN n hn hp
    simp only [u,momentoProducto,productoRed,zero_div,pow_zero, Nat.factorial_zero,
      Nat.cast_one,div_one,mul_one,normalizada,pow_one,centroS]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    unfold f
    congr 1
    refine prod_congr rfl ?_
    intro j hj
    change Real.exp (Y n 0 (.inl ((e n i j).1,(e n i j).2))) = densidad P (L j) (medio i)
    rw [(fotoInicial hf hg hp ht).1]
    simp only [peso,densidad,(he i j hj).1,(he i j hj).2]
  have hr (p : ℕ) : ReinasOperador.Rama P p u := by
    obtain ⟨A,hA⟩ := ha p
    have ha' : Suave centrosClase.iz centrosClase.de (p+1) A a := by
      simpa [centrosClase,Malla.iz,Malla.de] using hA
    have ht : Piezas p (centrosClase.suma f) := seccionesS hf s L centrosClase a p A hs ha'
    rw [sumaMismoS] at ht
    refine ramaCercana (U:=centroS f) ⟨0,N,le_rfl,?_⟩ (.anterior (.hoja (.lista ht)))
    intro n hn hp
    simp only [eq n hn hp,sub_self,abs_zero,zero_div,le_rfl]
  obtain ⟨A,hA⟩ := compatible (fun _ => u) (fun _ _ p => ReinasOperador.rama hf (hr p))
  exact ⟨A 1,fun p => ⟨hA 1 le_rfl p,hr p⟩⟩

end
end ReinasMomentos

