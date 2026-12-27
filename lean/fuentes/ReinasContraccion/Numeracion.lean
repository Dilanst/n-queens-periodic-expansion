import ReinasTransferencias.Wick
import Mathlib.Data.Finset.Sym

/-! Composiciones con etiquetas inyectivas como multiconjuntos con
soporte ordenado. La cantidad de ordenaciones cancela el factorial. -/
namespace ReinasContraccion.Numeracion
open Finset ReinasTransferencias ReinasCatalogo ReinasCatalogo.Masa
open ReinasCatalogo.Piernas
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 2400000
set_option maxRecDepth 2700

variable {α : Type} [Fintype α] [DecidableEq α] {d n : ℕ}

def nivel (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (Multiset ι) :=
  (univ : Finset (Sym ι d)).image (fun s => s.val)

theorem miembro {u : Multiset α} : u ∈ nivel α d ↔ u.card = d := by
  constructor
  · intro h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact s.property
  · intro h
    exact mem_image.mpr ⟨⟨u,h⟩,mem_univ _,rfl⟩

abbrev Orden (ι : Type) := Sigma (fun v : ℕ => Fin v → ι)
abbrev Fuente (ι : Type) (d : ℕ) := Sigma (fun c : Composition d => Fin c.length → ι)
abbrev Destino (ι : Type) := Sigma (fun _ : Multiset ι => Orden ι)

def formas (T : Finset α) (n : ℕ) : Finset (Orden α) :=
  ((etiquetas α n).filter (fun f => univ.image f = T)).map
    ⟨fun f => ⟨n,f⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

theorem admisible {T : Finset α} {z : Orden α} :
    z ∈ formas T T.card ↔ Function.Injective z.2 ∧ univ.image z.2 = T := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    exact ⟨Wick.numeracion.mp (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  · rintro ⟨hi,he⟩
    have ht : T.card = z.1 := by rw [← he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
    rw [ht]
    exact mem_map.mpr ⟨z.2,mem_filter.mpr ⟨Wick.numeracion.mpr hi,he⟩,rfl⟩

theorem multiplicidad (T : Finset α) : (formas T T.card).card = T.card.factorial := by
  rw [formas,card_map]
  exact Wick.multiplicidad (T := T) rfl

def origen (ι : Type) [Fintype ι] (d : ℕ) : Finset (Fuente ι d) :=
  (univ : Finset (Composition d)).sigma (fun c => etiquetas ι c.length)

def destino (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (Destino ι) :=
  (nivel ι d).sigma (fun u => formas u.toFinset u.toFinset.card)

def masa (c : Composition d) (f : Fin c.length → α) :=
  univ.val.map (fun i => f (c.index i))

omit [Fintype α] in
theorem cuenta (c : Composition d) {f : Fin c.length → α} (hf : Function.Injective f)
    (i : Fin c.length) : (masa c f).count (f i) = c.blocksFun i := by
  rw [masa,Multiset.count_map]
  change ((univ : Finset (Fin d)).filter (fun a => f i = f (c.index a))).card = _
  have hs : ((univ : Finset (Fin d)).filter (fun a => f i = f (c.index a))) =
      univ.image (c.embedding i) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,hf.eq_iff]
    rw [← c.mem_range_embedding_iff']
    simp [Set.mem_range]
  rw [hs,card_image_of_injective _ (c.embedding i).injective,card_univ,Fintype.card_fin]

omit [Fintype α] in
theorem soporte (c : Composition d) {f : Fin c.length → α} (hf : Function.Injective f) :
    (masa c f).toFinset = univ.image f := by
  ext a
  rw [Multiset.mem_toFinset]
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
    exact mem_image.mpr ⟨c.index i,mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [← Multiset.count_pos,cuenta c hf]
    exact c.one_le_blocksFun i

def orden (x : Fuente α d) : Orden α := ⟨x.1.length,x.2⟩
def empaqueta (x : Fuente α d) : Destino α := ⟨masa x.1 x.2,orden x⟩

theorem pertenece (x : Fuente α d) (hx : x ∈ origen α d) :
    empaqueta x ∈ destino α d := by
  have hf := Wick.numeracion.mp (mem_sigma.mp hx).2
  exact mem_sigma.mpr ⟨miembro.mpr (by simp [empaqueta,masa]),
    admisible.mpr ⟨hf,(soporte x.1 hf).symm⟩⟩

def bloques (u : Multiset α) (z : Orden α) := List.ofFn (fun i => u.count (z.2 i))

theorem recupera (x : Fuente α d) (hx : x ∈ origen α d) :
    bloques (empaqueta x).1 (empaqueta x).2 = x.1.blocks := by
  have hf := Wick.numeracion.mp (mem_sigma.mp hx).2
  change List.ofFn (fun i => (masa x.1 x.2).count (x.2 i)) = _
  simp_rw [cuenta x.1 hf]
  exact x.1.ofFn_blocksFun

theorem inyectiva (x : Fuente α d) (hx : x ∈ origen α d)
    (y : Fuente α d) (hy : y ∈ origen α d) (he : empaqueta x = empaqueta y) :
    x = y := by
  have hc : x.1 = y.1 := by
    apply Composition.ext
    rw [← recupera x hx,← recupera y hy,he]
  have hf := congrArg (fun t : Destino α => t.2) he
  obtain ⟨c,f⟩ := x
  obtain ⟨e,g⟩ := y
  change c = e at hc
  subst e
  change (⟨c.length,f⟩ : Orden α) = ⟨c.length,g⟩ at hf
  have h : f = g := eq_of_heq (Sigma.mk.inj hf).2
  rw [h]

omit [Fintype α] [DecidableEq α] in
theorem extiende (z : Orden α) (h : n = z.1) : ∃ f : Fin n → α, (⟨n,f⟩ : Orden α) = z := by
  subst n
  exact ⟨z.2,rfl⟩

theorem sobre (y : Destino α) (hy : y ∈ destino α d) :
    ∃ x ∈ origen α d, empaqueta x = y := by
  obtain ⟨u,z⟩ := y
  have hu : u.card = d := miembro.mp (mem_sigma.mp hy).1
  have hz : Function.Injective z.2 ∧ univ.image z.2 = u.toFinset :=
    admisible.mp (mem_sigma.mp hy).2
  have hp : ∀ {m}, m ∈ bloques u z → 0 < m := by
    intro m hm
    unfold bloques at hm
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hm
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hz.2 ▸
      (mem_image_of_mem z.2 (mem_univ i) : z.2 i ∈ univ.image z.2)))
  have ht : (bloques u z).sum = d := by
    rw [bloques,List.sum_ofFn,← sum_image (f := u.count) hz.1.injOn,hz.2,
      Multiset.toFinset_sum_count_eq,hu]
  let c : Composition d := ⟨bloques u z,hp,ht⟩
  have hc : c.length = z.1 := by
    change (bloques u z).length = _
    simp [bloques]
  obtain ⟨f,hf⟩ := extiende z hc
  have hg : Function.Injective f ∧ univ.image f = u.toFinset := by
    rw [← hf] at hz
    exact hz
  have hb : List.ofFn (fun i => u.count (f i)) = List.ofFn c.blocksFun := by
    rw [c.ofFn_blocksFun]
    change bloques u (⟨c.length,f⟩ : Orden α) = bloques u z
    rw [hf]
  have he : masa c f = u := by
    apply Multiset.ext.mpr
    intro a
    by_cases ha : a ∈ u.toFinset
    · rw [← hg.2] at ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      rw [cuenta c hg.1]
      exact (congrFun (List.ofFn_injective hb) i).symm
    · have hn : a ∉ (masa c f).toFinset := by rw [soporte c hg.1,hg.2]; exact ha
      rw [Multiset.count_eq_zero.mpr (fun h => hn (Multiset.mem_toFinset.mpr h)),
        Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h))]
  refine ⟨⟨c,f⟩,mem_sigma.mpr ⟨mem_univ _,Wick.numeracion.mpr hg.1⟩,?_⟩
  change (⟨masa c f,⟨c.length,f⟩⟩ : Destino α) = _
  rw [he,hf]

theorem producto (c : Composition d) {f : Fin c.length → α} (hf : Function.Injective f) :
    (∏ i, coef (c.blocksFun i)) = ∏ a : α, coef ((masa c f).count a) := by
  have he : (∏ i, coef (c.blocksFun i)) =
      ∏ a ∈ (masa c f).toFinset, coef ((masa c f).count a) := by
    rw [soporte c hf,prod_image hf.injOn]
    exact prod_congr rfl fun i _ => by rw [cuenta c hf]
  rw [he]
  refine prod_subset (subset_univ _) fun a _ ha => ?_
  rw [Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h)),coef]

def valor (F : Multiset α → ℂ) (u : Multiset α) :=
  ((u.toFinset.card.factorial : ℂ)⁻¹ * (∏ a : α, coef (u.count a))) * F u

theorem agrupa (F : Multiset α → ℂ) (d : ℕ) :
    (∑ c : Composition d, ∑ f ∈ etiquetas α c.length,
      ((c.length.factorial : ℂ)⁻¹ * (∏ i, coef (c.blocksFun i))) * F (masa c f)) =
    ∑ u ∈ nivel α d, (∏ a : α, coef (u.count a)) * F u := by
  calc
    _ = ∑ y ∈ destino α d, valor F y.1 := by
      rw [sum_sigma' (σ := fun c : Composition d => Fin c.length → α)
        (univ : Finset (Composition d)) (fun c => etiquetas α c.length)
        (fun c f => ((c.length.factorial : ℂ)⁻¹ * (∏ i, coef (c.blocksFun i))) * F (masa c f))]
      refine sum_bij (fun x _ => empaqueta x) pertenece inyectiva ?_ ?_
      · intro y hy
        obtain ⟨x,hx,he⟩ := sobre y hy
        exact ⟨x,hx,he⟩
      rintro ⟨c,f⟩ hx
      have hf : Function.Injective f := Wick.numeracion.mp (mem_sigma.mp hx).2
      have hc : (masa c f).toFinset.card = c.length := by
        rw [soporte c hf,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
      change ((c.length.factorial : ℂ)⁻¹ * (∏ i, coef (c.blocksFun i))) *
        F (masa c f) = valor F (masa c f)
      rw [valor,hc,producto c hf]
    _ = _ := by
      rw [destino,sum_sigma]
      refine sum_congr rfl fun u _ => ?_
      have hn : (u.toFinset.card.factorial : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos _).ne'
      change (∑ _ ∈ formas u.toFinset u.toFinset.card, valor F u) = _
      rw [sum_const,multiplicidad,nsmul_eq_mul,valor,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem ordenada {k : ℕ} (p : ℕ) (F : Multiset (Lado k) → ℂ) :
    (∑ c : Composition (2*p), ∑ f ∈ etiquetas (Lado k) c.length,
      Wick.pondera c.length p c f * F (univ.val.map (fun i => f (c.index i)))) =
    ∑ u ∈ nivel (Lado k) (2*p), (∏ i : Lado k, coef (u.count i)) * F u := by
  simpa only [Wick.pondera,vertice,Algebra.id.map_eq_id,RingHom.id_apply,one_mul,masa]
    using agrupa F (2*p)

end Trabajo
end
end ReinasContraccion.Numeracion
