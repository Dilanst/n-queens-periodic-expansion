import ReinasTercero.HilosB

/-! # Hilos, parte C: el núcleo de la composición y los núcleos por niveles

El núcleo de la composición de dos hilos es el producto normalizado de los dos, sumado en la línea intermedia.
Un núcleo entre líneas es de nivel j si es, exactamente, una suma finita de hilos de nivel j. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G H : Fam}

/-! ## 1. El núcleo de la composición -/

/-- El punto con los dos extremos y el interior dados. -/
def hi_z {Y : Type} (l m : ℤ) (y : Y → ℤ) : Bool ⊕ Y → ℤ := Sum.elim (fun b => if b then m else l) y

theorem hi_valorEs (h : Hilo F G) (n : ℕ) (l m : ℤ) : h.valor n l m = (1/(n:ℝ))^Fintype.card h.Y *
    ∑ y ∈ cajaT h.Y h.radio n, if h.red.dentro n (hi_z l m y) then h.peso n (hi_z l m y) else 0 := rfl

section Valor
variable {A : Hilo F H} {B : Hilo H G} {t : Bool}

theorem hi_zA (l m : ℤ) (y : Option (A.Y ⊕ B.Y) → ℤ) :
    (fun v => hi_z l m y (hi_iA A B v)) = hi_z l (y none) fun a => y (some (.inl a)) := by
  funext v; rcases v with (_ | _) | v <;> rfl

theorem hi_zB (l m : ℤ) (y : Option (A.Y ⊕ B.Y) → ℤ) :
    (fun v => hi_z l m y (hi_iB A B v)) = hi_z (y none) m fun b => y (some (.inr b)) := by
  funext v; rcases v with (_ | _) | v <;> rfl

/-- El interior de la composición: la línea intermedia y los dos interiores. -/
def hi_junta (q : ℤ × (A.Y → ℤ) × (B.Y → ℤ)) : Option (A.Y ⊕ B.Y) → ℤ
  | none => q.1
  | some (.inl a) => q.2.1 a
  | some (.inr b) => q.2.2 b

theorem hi_enCaja {h : Hilo F G} (b : hi_Base h) {n : ℕ} (hn : 0 < n) {l m : ℤ} {y : h.Y → ℤ}
    (hy : h.red.dentro n (hi_z l m y)) (hl : l ∈ lineasFis n F) (hm : m ∈ lineasFis n G) :
    y ∈ cajaT h.Y h.radio n := by
  have k := b.caja n _ hn ((hi_redTDentro h n _).mpr ⟨hy,hl,hm⟩)
  exact enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (k (.inr v)))

theorem hi_compValor (a : hi_Base A) (b : hi_Base B) (ht : t = true → hi_RangoDer A ∧ hi_RangoIzq B)
    (hf : t = false → hi_AcotaDer A ∨ hi_AcotaIzq B) {n : ℕ} (hn : 0 < n) {l m : ℤ} (hl : l ∈ lineasFis n F)
    (hm : m ∈ lineasFis n G) : (hi_comp A B t).valor n l m =
      (1/(n:ℝ)) * ∑ p ∈ lineasFis n H, A.valor n l p * B.valor n p m := by
  have cd : Fintype.card (hi_comp A B t).Y = Fintype.card A.Y + Fintype.card B.Y + 1 := by
    change Fintype.card (Option (A.Y ⊕ B.Y)) = _
    rw [Fintype.card_option,Fintype.card_sum]
  have e (p : ℤ) : A.valor n l p * B.valor n p m = (1/(n:ℝ))^Fintype.card A.Y * (1/(n:ℝ))^Fintype.card B.Y *
      ∑ q ∈ cajaT A.Y A.radio n ×ˢ cajaT B.Y B.radio n,
        if A.red.dentro n (hi_z l p q.1) ∧ B.red.dentro n (hi_z p m q.2) then
          A.peso n (hi_z l p q.1) * B.peso n (hi_z p m q.2) else 0 := by
    rw [hi_valorEs,hi_valorEs,mul_mul_mul_comm,sum_mul_sum,sum_product]
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    by_cases h1 : A.red.dentro n (hi_z l p y) <;> by_cases h2 : B.red.dentro n (hi_z p m y') <;> simp [h1,h2]
  simp only [e]
  rw [← mul_sum,← sum_product',hi_valorEs,cd,pow_succ,pow_add]
  have k : ∑ y ∈ cajaT (hi_comp A B t).Y (hi_comp A B t).radio n,
      (if (hi_comp A B t).red.dentro n (hi_z l m y) then (hi_comp A B t).peso n (hi_z l m y) else 0) =
      ∑ q ∈ lineasFis n H ×ˢ (cajaT A.Y A.radio n ×ˢ cajaT B.Y B.radio n),
        if A.red.dentro n (hi_z l q.1 q.2.1) ∧ B.red.dentro n (hi_z q.1 m q.2.2) then
          A.peso n (hi_z l q.1 q.2.1) * B.peso n (hi_z q.1 m q.2.2) else 0 := by
    rw [← sum_filter,← sum_filter]
    have pe (y : Option (A.Y ⊕ B.Y) → ℤ) : (hi_comp A B t).peso n (hi_z l m y) =
        A.peso n (hi_z l (y none) fun a => y (some (.inl a))) *
          B.peso n (hi_z (y none) m fun b => y (some (.inr b))) := by
      rw [← hi_zA l m y,← hi_zB l m y]; rfl
    have de (y : Option (A.Y ⊕ B.Y) → ℤ) : (hi_comp A B t).red.dentro n (hi_z l m y) ↔
        A.red.dentro n (hi_z l (y none) fun a => y (some (.inl a))) ∧
          B.red.dentro n (hi_z (y none) m fun b => y (some (.inr b))) ∧
            (t = true → y none ∈ lineasFis n H) := by
      rw [← hi_zA l m y,← hi_zB l m y]; exact hi_compDentro n _
    refine sum_nbij' (fun y => (y none,fun a => y (some (.inl a)),fun b => y (some (.inr b)))) hi_junta
      ?_ ?_ ?_ ?_ ?_
    · intro y hy
      have hy := (mem_filter.mp hy).2
      have r := hi_compRango hf hy hl hm
      obtain ⟨h1,h2,_⟩ := (de y).mp hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨r,mem_product.mpr
        ⟨hi_enCaja a hn h1 hl r,hi_enCaja b hn h2 r hm⟩⟩,h1,h2⟩
    · rintro ⟨p,y,y'⟩ hq
      obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
      have hp := (mem_product.mp h0).1
      have d : (hi_comp A B t).red.dentro n (hi_z l m (hi_junta (A := A) (B := B) (p,y,y'))) :=
        (de _).mpr ⟨h1,h2,fun _ => hp⟩
      exact mem_filter.mpr ⟨hi_enCaja (hi_compBase a b ht hf) hn d hl hm,d⟩
    · intro y _
      funext o; rcases o with _ | (_ | _) <;> rfl
    · rintro ⟨p,y,y'⟩ _; rfl
    · intro y _; exact pe y
  rw [k]
  ring

end Valor

/-! ## 2. Núcleos por niveles -/

/-- Un hilo de nivel j. -/
def hi_Nivel (j : ℕ) (h : Hilo F G) : Prop := hi_Base h ∧ (2 ≤ j → hi_S1 h) ∧ (3 ≤ j → hi_S2 h)

/-- El núcleo es una suma finita de hilos de nivel j, exacta en las líneas del tablero. -/
def hi_En (j : ℕ) (F G : Fam) (f : ℕ → ℤ → ℤ → ℝ) : Prop :=
  ∃ L : List (Hilo F G), (∀ h ∈ L, hi_Nivel j h) ∧ ∀ n, 0 < n → ∀ l ∈ lineasFis n F, ∀ m ∈ lineasFis n G,
    f n l m = (L.map fun h => h.valor n l m).sum

section Nivel
variable {i j k : ℕ} {f g : ℕ → ℤ → ℤ → ℝ}

theorem hi_En.igual (h : hi_En j F G f)
    (e : ∀ n, 0 < n → ∀ l ∈ lineasFis n F, ∀ m ∈ lineasFis n G, g n l m = f n l m) : hi_En j F G g := by
  obtain ⟨L,hL,r⟩ := h
  exact ⟨L,hL,fun n hn l hl m hm => (e n hn l hl m hm).trans (r n hn l hl m hm)⟩

theorem hi_En.baja (h : hi_En j F G f) (hi : i ≤ j) : hi_En i F G f := by
  obtain ⟨L,hL,r⟩ := h
  exact ⟨L,fun q hq => ⟨(hL q hq).1,fun a => (hL q hq).2.1 (a.trans hi),fun a => (hL q hq).2.2 (a.trans hi)⟩,r⟩

theorem hi_En.uno {h : Hilo F G} (b : hi_Nivel j h) : hi_En j F G h.valor :=
  ⟨[h],fun q hq => by rw [List.mem_singleton.mp hq]; exact b,fun n _ l _ m _ => by simp⟩

theorem hi_enCero : hi_En j F G fun _ _ _ => 0 :=
  ⟨[],fun _ hq => absurd hq List.not_mem_nil,fun _ _ _ _ _ _ => rfl⟩

theorem hi_En.mas (hf : hi_En j F G f) (hg : hi_En j F G g) : hi_En j F G fun n l m => f n l m + g n l m := by
  obtain ⟨L,hL,r⟩ := hf
  obtain ⟨L',hL',r'⟩ := hg
  exact ⟨L ++ L',fun q hq => (List.mem_append.mp hq).elim (hL q) (hL' q),fun n hn l hl m hm => by
    beta_reduce
    rw [r n hn l hl m hm,r' n hn l hl m hm,List.map_append,List.sum_append]⟩

theorem hi_En.suma {ι : Type} (s : Finset ι) {φ : ι → ℕ → ℤ → ℤ → ℝ} (h : ∀ a ∈ s, hi_En j F G (φ a)) :
    hi_En j F G fun n l m => ∑ a ∈ s, φ a n l m := by
  induction s using Finset.induction_on with
  | empty => simpa using hi_enCero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).mas (ih fun b hb => h b (mem_insert_of_mem hb))

theorem hi_En.lista {ι : Type*} (L : List ι) {φ : ι → ℕ → ℤ → ℤ → ℝ} (h : ∀ a ∈ L, hi_En j F G (φ a)) :
    hi_En j F G fun n l m => (L.map fun a => φ a n l m).sum := by
  induction L with
  | nil => simpa using hi_enCero
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).mas (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- El mismo hilo con el peso por un número. -/
def hi_veces (c : ℝ) (h : Hilo F G) : Hilo F G := { h with peso := fun n x => c * h.peso n x }

theorem hi_vecesGlobal (c : ℝ) (h : Hilo F G) (a b : ℤ) : (hi_veces c h).global a b = h.global a b := by
  funext v; rcases v with (_ | _) | _ <;> rfl

theorem hi_vecesBlo (c : ℝ) {h : Hilo F G} {Q : (Bool ⊕ h.Y → ℤ) → Prop} (k : hi_Blo h Q) :
    hi_Blo (hi_veces c h) Q := by
  obtain ⟨p,hp,q,hq,l,r⟩ := k
  exact ⟨p,hp,q,hq,by rw [hi_vecesGlobal]; exact l,by rw [hi_vecesGlobal]; exact r⟩

theorem hi_vecesNivel (c : ℝ) {h : Hilo F G} (b : hi_Nivel j h) : hi_Nivel j (hi_veces c h) := by
  obtain ⟨b,b1,b2⟩ := b
  refine ⟨⟨b.caja,b.regular.co_escala c,b.quieto,fun p hp q hq => ?_,b.uno,
    fun C hC C' hC' l => (b.dos C hC C' hC' l).imp (hi_vecesBlo c) id,fun W hW => ?_,fun W hW => ?_,
    b.der.imp (fun k C hC C' hC' l => (k C hC C' hC' l).imp (hi_vecesBlo c) id) id,
    b.izq.imp (fun k C hC C' hC' l => (k C hC C' hC' l).imp (hi_vecesBlo c) id) id⟩,b1,
    fun h3 C hC C' hC' l => (b2 h3 C hC C' hC' l).imp (hi_vecesBlo c) id⟩
  · rw [hi_vecesGlobal]; exact b.bloque p hp q hq
  · obtain ⟨p,hp,q,hq,k⟩ := b.muros W hW
    exact ⟨p,hp,q,hq,by rw [hi_vecesGlobal]; exact k⟩
  · obtain ⟨p,q,k⟩ := b.trans W hW
    exact ⟨p,q,by rw [hi_vecesGlobal]; exact k⟩

theorem hi_vecesValor (c : ℝ) (h : Hilo F G) (n : ℕ) (l m : ℤ) :
    (hi_veces c h).valor n l m = c * h.valor n l m := by
  have e : (hi_veces c h).valor n l m = (1/(n:ℝ))^Fintype.card h.Y *
      ∑ y ∈ cajaT h.Y h.radio n, if h.red.dentro n (hi_z l m y) then c * h.peso n (hi_z l m y) else 0 := rfl
  rw [e,hi_valorEs h,mul_left_comm]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [mul_ite,mul_zero]

theorem hi_En.escala (h : hi_En j F G f) (c : ℝ) : hi_En j F G fun n l m => c * f n l m := by
  obtain ⟨L,hL,r⟩ := h
  refine ⟨L.map (hi_veces c),fun q hq => ?_,fun n hn l hl m hm => ?_⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hi_vecesNivel c (hL p hp)
  · beta_reduce
    rw [r n hn l hl m hm,List.map_map]
    simp only [Function.comp_def,hi_vecesValor]
    exact (List.sum_map_mul_left L (fun h => h.valor n l m) c).symm

/-- Dos hilos de niveles i y j compuestos dan uno de nivel i + j, hasta tres. -/
theorem hi_hiloPor {A : Hilo F H} {B : Hilo H G} (a : hi_Nivel i A) (b : hi_Nivel j B) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hk : k ≤ i+j) (h3 : k ≤ 3) :
    hi_En k F G fun n l m => (1/(n:ℝ)) * ∑ p ∈ lineasFis n H, A.valor n l p * B.valor n p m := by
  obtain ⟨t,ht,hf⟩ : ∃ t : Bool, (t = true → hi_RangoDer A ∧ hi_RangoIzq B) ∧
      (t = false → hi_AcotaDer A ∨ hi_AcotaIzq B) := by
    by_cases q : hi_RangoDer A ∧ hi_RangoIzq B
    · exact ⟨true,fun _ => q,fun h => by cases h⟩
    · refine ⟨false,fun h => (by cases h),fun _ => ?_⟩
      rcases not_and_or.mp q with q | q
      · exact Or.inl (a.1.der.resolve_left q)
      · exact Or.inr (b.1.izq.resolve_left q)
  have q : hi_Nivel k (hi_comp A B t) := ⟨hi_compBase a.1 b.1 ht hf,fun _ => hi_compS1 a.1 b.1,fun h =>
    hi_compS2 a.1 b.1 ht (by
      by_cases i2 : 2 ≤ i
      · exact Or.inl (a.2.1 i2)
      · exact Or.inr (b.2.1 (by omega)))⟩
  exact (hi_En.uno q).igual fun n hn l hl m hm => (hi_compValor a.1 b.1 ht hf hn hl hm).symm

theorem hi_En.por (hf : hi_En i F H f) (hg : hi_En j H G g) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : k ≤ i+j)
    (h3 : k ≤ 3) : hi_En k F G fun n l m => (1/(n:ℝ)) * ∑ p ∈ lineasFis n H, f n l p * g n p m := by
  obtain ⟨L,hL,r⟩ := hf
  obtain ⟨L',hL',r'⟩ := hg
  let ψ (a : Hilo F H) (b : Hilo H G) (n : ℕ) (l m : ℤ) : ℝ :=
    (1/(n:ℝ)) * ∑ p ∈ lineasFis n H, a.valor n l p * b.valor n p m
  have y (a : Hilo F H) (ha : a ∈ L) : hi_En k F G fun n l m => (L'.map fun b => ψ a b n l m).sum :=
    hi_En.lista L' (φ := ψ a) fun b hb => hi_hiloPor (hL a ha) (hL' b hb) hi hj hk h3
  have z : hi_En k F G fun n l m => (L.map fun a => (L'.map fun b => ψ a b n l m).sum).sum :=
    hi_En.lista L (φ := fun (a : Hilo F H) n l m => (L'.map fun b => ψ a b n l m).sum) y
  refine z.igual fun n hn l hl m hm => ?_
  have s1 {ι : Type 1} (L : List ι) (φ : ι → ℤ → ℝ) : (L.map fun a => ∑ p ∈ lineasFis n H, φ a p).sum =
      ∑ p ∈ lineasFis n H, (L.map fun a => φ a p).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]
  simp only [ψ,List.sum_map_mul_left,s1]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [r n hn l hl p hp,r' n hn p hp m hm,List.sum_map_mul_right]

end Nivel

end
end ReinasTercero
