import ReinasDiscrepancia.RectasMeta
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem extDos {α : Type} {u v : Bool → α} (a : Bool) (h : u a = v a)
    (h' : u (!a) = v (!a)) : u = v := by
  funext i
  cases i <;> cases a <;> first | exact h | exact h'

theorem toque : LeyToque := by
  intro n i j e
  have he (f : Cuadro n → Fin n × Fin n × Fin n)
      (h : ∀ x y : Cuadro n, toca i j x e → toca i j y e → f x = f y → x = y) :
      ((univ : Finset (Cuadro n)).filter (fun x => toca i j x e)).card ≤ n^3 := by
    calc
      _ ≤ (univ : Finset (Fin n × Fin n × Fin n)).card := by
        apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
        exact fun x hx y hy => h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      _ = _ := by simp [pow_succ,mul_assoc]
  rcases e with a|b|⟨⟨a,b⟩,d⟩
  · apply he (fun x => (x.1 (!a),x.2 false,x.2 true))
    intro x y hx hy hay
    simp only [Prod.mk.injEq] at hay
    exact Prod.ext (extDos a (hx.trans hy.symm) hay.1) (extDos false hay.2.1 hay.2.2)
  · apply he (fun x => (x.2 (!b),x.1 false,x.1 true))
    intro x y hx hy hay
    simp only [Prod.mk.injEq] at hay
    exact Prod.ext (extDos false hay.2.1 hay.2.2) (extDos b (hx.trans hy.symm) hay.1)
  · apply he (fun x => (x.1 (!a),x.2 b,x.2 (!b)))
    intro x y hx hy hay
    simp only [Prod.mk.injEq] at hay
    refine Prod.ext (extDos a ?_ hay.1) (extDos b hay.2.1 hay.2.2)
    have heq := hay.2.1
    cases d <;> simp only [toca,idD,idA,Fin.ext_iff] at hx hy heq ⊢ <;> omega

theorem rectas : LeyRectas := by
  intro n L T i j
  constructor
  · intro x hx
    obtain ⟨ho,hr,hc,ha⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,ho,fun a => (mem_sdiff.mp (hr a)).1,
      fun b => (mem_sdiff.mp (hc b)).1,fun p hp => (ha p hp).trans sdiff_subset⟩
  let S := fun e => (univ : Finset (Cuadro n)).filter (fun x => toca i j x e)
  apply le_trans (b := (univ.biUnion S).card) (card_le_card ?_)
  · have hc : (univ : Finset Toque).card = 12 := by
      simp [Toque,Esquina]
    simpa [hc] using card_biUnion_le_card_mul univ S (n^3) (fun e _ => toque i j e)
  intro x hx
  obtain ⟨hm,hno⟩ := mem_sdiff.mp hx
  obtain ⟨ho,hr,hc,ha⟩ := (mem_filter.mp hm).2
  by_contra hf
  have none (e : Toque) : ¬toca i j x e := fun h =>
    hf (mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  apply hno
  refine mem_filter.mpr ⟨mem_univ _,ho,fun a => mem_sdiff.mpr ⟨hr a,?_⟩,
    fun b => mem_sdiff.mpr ⟨hc b,?_⟩,?_⟩
  · rw [filasOriginales]
    exact none (.inl a)
  · rw [colOriginal]
    exact none (.inr (.inl b))
  · rintro ⟨a,b⟩ hab l hl
    refine mem_sdiff.mpr ⟨ha _ hab hl,?_⟩
    intro ht
    change l ∈ cuatro (x.1 a) (x.2 b) at hl
    rcases tipoComun (mem_inter.mpr ⟨hl,ht⟩) with h|h|h|h
    · exact none (.inl a) (Fin.ext h.2)
    · exact none (.inr (.inl b)) (Fin.ext h.2)
    · exact none (.inr (.inr ((a,b),false))) (Fin.ext h.2)
    · exact none (.inr (.inr ((a,b),true))) (Fin.ext h.2)

theorem reduccion : LeyReduccion := by
  intro n t π z h hz
  obtain ⟨_,he⟩ := leeHijo (π:=π) (z:=restringe π t z) (y:=z) h (mem_filter.mpr ⟨memPleno.mpr hz,rfl⟩)
  have hf := inserta π h (restringe π t z) (z (π ⟨t,h⟩))
  rw [he] at hf
  unfold vivas
  rw [hf]
  ext j
  simp only [mem_sdiff]
  tauto
end
end ReinasDiscrepancia
