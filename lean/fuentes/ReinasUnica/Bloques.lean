import ReinasUnica.Particion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Logic.Equiv.Fintype

namespace ReinasUnica
namespace Puertos
open Finset
noncomputable section
open scoped Classical
variable {V P χ : Type} [Fintype V] [DecidableEq V] [Inhabited χ]
  {v : P → V} {admisible : P → P → χ → Prop} {r : V}
/-- Lectura de la serie auxiliar después de cobrar todos los factores
    locales. Es válida para campos y contactos de distinto grado. -/
def lectura (W : PowerSeries ℂ) (g : ℕ) : ℂ := PowerSeries.coeff ℂ g W

theorem lecturaProducto (W Z : PowerSeries ℂ) (g : ℕ) :
    lectura (W*Z) g = ReinasCorrespondencia.estrella (lectura W) (lectura Z) g := by
  unfold lectura ReinasCorrespondencia.estrella
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem gradoJunta (φ : ∀ i : V, ({p // v p = i} → P × χ) → PowerSeries ℂ)
    (S : Finset V) (A : Pieza v admisible r S) (B : Pareo v admisible Sᶜ) (g : ℕ) :
    lectura (pesoLocal v φ univ (junta ⟨S,A,B⟩).val) g =
      ReinasCorrespondencia.estrella (lectura (pesoLocal v φ S A.val.val))
        (lectura (pesoLocal v φ Sᶜ B.val)) g := by
  rw [pesoJunta,lecturaProducto]

end
end Puertos

namespace Bloques
open Finset Puertos
open ReinasMarca (Separadas Desmonta)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

/- Las componentes con nombres se registran como bloques disjuntos.
La decoración D puede contener todo un diagrama conexo en sus nombres
locales. Dos bloques pueden tener la misma decoración. El factor libre
sin marca y sin nombres se cobra una vez en el resto. -/
variable {α D : Type} [DecidableEq α] {s t : Finset α}
  {L C : ℕ → D → Prop} {A : Finset α → D → Prop}

abbrev Familia (A : Finset α → D → Prop) (s : Finset α) :=
  {H : Finset (Finset α × D) //
    (∀ b ∈ H, b.1.Nonempty ∧ b.1 ⊆ s ∧ A b.1 b.2) ∧
    (∀ x ∈ s, ∃! b, b ∈ H ∧ x ∈ b.1)}

abbrev Libres (L : ℕ → D → Prop) (s : Finset α) :=
  Familia (fun b => L b.card) s

omit [DecidableEq α] in
theorem igualBloque (F : Familia A s) {b c : Finset α × D}
    (hb : b ∈ F.val) (hc : c ∈ F.val) {x : α} (hx : x ∈ b.1) (hy : x ∈ c.1) :
    b = c :=
  (F.property.2 x ((F.property.1 b hb).2.1 hx)).unique ⟨hb,hx⟩ ⟨hc,hy⟩

def cambia (e : Equiv.Perm α) := Equiv.prodCongr e.finsetCongr (Equiv.refl D)

omit [DecidableEq α] in
theorem pertenece (e : Equiv.Perm α) (x : α) (b : Finset α × D) :
    e x ∈ (cambia e b).1 ↔ x ∈ b.1 := by
  change e.toEmbedding x ∈ b.1.map e.toEmbedding ↔ _
  exact mem_map' _

def renombra (e : Equiv.Perm α) (he : ∀ x, e x ∈ t ↔ x ∈ s)
    (F : Libres L s) : Libres L t := by
  refine ⟨(cambia (D:=D) e).finsetCongr F.val,?_,?_⟩
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hc
    obtain ⟨⟨x,hx⟩,hs,hL⟩ := F.property.1 b hb
    refine ⟨⟨e x,(pertenece e x b).mpr hx⟩,?_,?_⟩
    · intro y hy
      obtain ⟨z,rfl⟩ := e.surjective y
      exact (he z).mpr (hs ((pertenece e z b).mp hy))
    · change L (b.1.map e.toEmbedding).card b.2
      rwa [card_map]
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨b,⟨hb,hx⟩,hu⟩ := F.property.2 x ((he x).mp hy)
    refine ⟨cambia e b,⟨mem_map.mpr ⟨b,hb,rfl⟩,(pertenece e x b).mpr hx⟩,?_⟩
    rintro c ⟨hc,hxc⟩
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hc
    exact congrArg (cambia (D:=D) e) (hu d ⟨hd,(pertenece e x d).mp hxc⟩)

def transporte (e : Equiv.Perm α) (he : ∀ x, e x ∈ t ↔ x ∈ s) :
    Libres L s ≃ Libres L t where
  toFun := renombra e he
  invFun := renombra e.symm (by intro x; simpa using (he (e.symm x)).symm)
  left_inv F := Subtype.ext ((cambia (D:=D) e).finsetCongr.symm_apply_apply F.val)
  right_inv F := Subtype.ext ((cambia (D:=D) e).finsetCongr.apply_symm_apply F.val)

variable [Fintype α]

def canonico (h : s.card = t.card) : Equiv.Perm α :=
  (Fintype.equivOfCardEq (α:=↥s) (β:=↥t) (by simpa using h)).extendSubtype

theorem canonicoMem (h : s.card = t.card) (x : α) : canonico h x ∈ t ↔ x ∈ s := by
  let e : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa using h)
  exact ⟨fun hx => Classical.byContradiction fun hn => e.extendSubtype_not_mem x hn hx,
    fun hx => e.extendSubtype_mem x hx⟩

def reordena (L : ℕ → D → Prop) (h : s.card = t.card) : Libres L s ≃ Libres L t :=
  transporte (canonico h) (canonicoMem h)

def valor (w : D → PowerSeries ℂ) (F : Familia A s) := ∏ b ∈ F.val, w b.2

theorem valorReordena (w : D → PowerSeries ℂ) (h : s.card = t.card) (F : Libres L s) :
    valor w (reordena L h F) = valor w F := by
  change (∏ b ∈ F.val.map (cambia (D:=D) (canonico h)).toEmbedding, w b.2) = _
  rw [prod_map]
  rfl

section
omit [Fintype α]
variable {r : α} {B : Finset α}

theorem noRaiz (hr : r ∈ B) (F : Libres L (s \ B)) {b : Finset α × D} (hb : b ∈ F.val) :
    r ∉ b.1 := fun h => (mem_sdiff.mp ((F.property.1 b hb).2.1 h)).2 hr

theorem ajeno (hr : r ∈ B) (d : D) (F : Libres L (s \ B)) : (B,d) ∉ F.val :=
  fun h => noRaiz hr F h hr

def agrega (hr : r ∈ B) (hs : B ⊆ s)
    (hL : ∀ b : Finset α, r ∉ b → A b = L b.card)
    (d : D) (hd : A B d) (F : Libres L (s \ B)) : Familia A s := by
  refine ⟨insert (B,d) F.val,?_,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨⟨r,hr⟩,hs,hd⟩
    obtain ⟨hn,ht,hb'⟩ := F.property.1 b hb
    rw [hL b.1 (noRaiz hr F hb)]
    exact ⟨hn,ht.trans sdiff_subset,hb'⟩
  · intro x hx
    by_cases h : x ∈ B
    · refine ⟨(B,d),⟨mem_insert_self _ _,h⟩,?_⟩
      rintro b ⟨hb,hx'⟩
      rcases mem_insert.mp hb with rfl|hb
      · rfl
      exact ((mem_sdiff.mp ((F.property.1 b hb).2.1 hx')).2 h).elim
    obtain ⟨b,⟨hb,hb'⟩,hu⟩ := F.property.2 x (mem_sdiff.mpr ⟨hx,h⟩)
    refine ⟨b,⟨mem_insert_of_mem hb,hb'⟩,?_⟩
    rintro c ⟨hc,hc'⟩
    rcases mem_insert.mp hc with rfl|hc
    · exact (h hc').elim
    exact hu c ⟨hc,hc'⟩

def quita (F : Familia A s) (b : Finset α × D) (hb : b ∈ F.val) (hr : r ∈ b.1)
    (hL : ∀ B : Finset α, r ∉ B → A B = L B.card) : Libres L (s \ b.1) := by
  refine ⟨F.val.erase b,?_,?_⟩
  · intro c hc
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    obtain ⟨hn,hs,hA⟩ := F.property.1 c hc'
    have hdis : ∀ x ∈ c.1, x ∉ b.1 :=
      fun _ hx hy => hne (igualBloque F hc' hb hx hy)
    rw [hL c.1 (fun hh => hdis r hh hr)] at hA
    exact ⟨hn,fun x hx => mem_sdiff.mpr ⟨hs hx,hdis x hx⟩,hA⟩
  · intro x hx
    obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
    obtain ⟨c,⟨hc,hc'⟩,hu⟩ := F.property.2 x hy
    have hne : c ≠ b := by rintro rfl; exact hz hc'
    exact ⟨c,⟨mem_erase.mpr ⟨hne,hc⟩,hc'⟩,fun d hd => hu d ⟨(mem_erase.mp hd.1).2,hd.2⟩⟩
end

/-- Se trabaja en un alfabeto finito que admite los a nombres y una
    raíz exterior. Los bloques ajenos a la raíz usan siempre L. -/
structure Corte (L C : ℕ → D → Prop) (A : Finset α → D → Prop) (s : Finset α)
    (base : ℕ → Finset α) (a : ℕ) where
  r : α
  f : Fin a ↪ α
  nuevo : r ∉ univ.map f
  soporte : s = insert r (univ.map f)
  tam : ∀ i ≤ a, (base i).card = i
  otros : ∀ B : Finset α, r ∉ B → A B = L B.card
  raiz : ∀ S : Finset (Fin a), A (insert r (S.map f)) = C S.card

abbrev Raices (C : ℕ → D → Prop) (i : ℕ) := {d // C i d}

namespace Corte
variable {base : ℕ → Finset α} {a : ℕ} (R : Corte L C A s base a)

def bloque (S : Finset (Fin a)) := insert R.r (S.map R.f)

omit [Fintype α] in
theorem noViejo (S : Finset (Fin a)) : R.r ∉ S.map R.f :=
  fun h => R.nuevo (map_subset_map.mpr (subset_univ S) h)

omit [Fintype α] in
theorem raizEn (S : Finset (Fin a)) : R.r ∈ R.bloque S := mem_insert_self _ _

omit [Fintype α] in
theorem contenido (S : Finset (Fin a)) : R.bloque S ⊆ s :=
  calc
    _ ⊆ insert R.r (univ.map R.f) := insert_subset_insert R.r (map_subset_map.mpr (subset_univ S))
    _ = s := R.soporte.symm

omit [Fintype α] in
theorem tarjeta (S : Finset (Fin a)) : (base (a-S.card)).card = (s \ R.bloque S).card := by
  have hs : s.card = a+1 := by
    rw [R.soporte,card_insert_of_not_mem R.nuevo,card_map,card_univ,Fintype.card_fin]
  rw [R.tam _ (Nat.sub_le _ _),card_sdiff (R.contenido S),hs,
    bloque,card_insert_of_not_mem (R.noViejo S),card_map]
  omega

def arma : Separadas (fun k => Libres L (base k)) (Raices C) a → Familia A s
  | ⟨S,d,F⟩ => agrega (R.raizEn S) (R.contenido S) R.otros d.val
      (by rw [bloque,R.raiz]; exact d.property) (reordena L (R.tarjeta S) F)

theorem armaVal (S : Finset (Fin a)) (d : Raices C S.card) (F : Libres L (base (a-S.card))) :
    (R.arma ⟨S,d,F⟩).val =
      insert (R.bloque S,d.val) (reordena L (R.tarjeta S) F).val := rfl

theorem armaInyectiva : Function.Injective R.arma := by
  rintro ⟨S,d,F⟩ ⟨T,e,G⟩ h
  have hb : (R.bloque S,d.val) = (R.bloque T,e.val) := by
    refine igualBloque (R.arma ⟨S,d,F⟩) ?_ ?_ (R.raizEn S) (R.raizEn T)
    · rw [armaVal]
      exact mem_insert_self _ _
    · rw [h,armaVal]
      exact mem_insert_self _ _
  have hS : S = T := by
    have hst := congrArg (fun b : Finset α × D => b.1.erase R.r) hb
    simpa only [bloque,erase_insert (R.noViejo S),erase_insert (R.noViejo T),map_inj] using hst
  subst T
  have hd : d = e := Subtype.ext (congrArg Prod.snd hb)
  subst e
  have hh := congrArg (fun H : Familia A s => H.val.erase (R.bloque S,d.val)) h
  change (R.arma ⟨S,d,F⟩).val.erase _ = (R.arma ⟨S,d,G⟩).val.erase _ at hh
  rw [armaVal,armaVal,erase_insert (ajeno (R.raizEn S) _ _),
    erase_insert (ajeno (R.raizEn S) _ _)] at hh
  have he : F = G := (reordena L (R.tarjeta S)).injective (Subtype.ext hh)
  rw [he]

theorem armaSobreyectiva : Function.Surjective R.arma := by
  intro H
  have hr : R.r ∈ s := R.contenido ∅ (R.raizEn ∅)
  obtain ⟨⟨B,d⟩,⟨hb,hx⟩,_⟩ := H.property.2 _ hr
  change R.r ∈ B at hx
  let S := univ.filter fun i => R.f i ∈ B
  have he : B = R.bloque S := by
    ext y
    constructor
    · intro hy
      have hy' : y ∈ s := (H.property.1 (B,d) hb).2.1 hy
      rw [R.soporte] at hy'
      rcases mem_insert.mp hy' with rfl|hm
      · exact R.raizEn S
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
      exact mem_insert_of_mem (mem_map_of_mem R.f (mem_filter.mpr ⟨hi,hy⟩))
    intro hy
    rcases mem_insert.mp hy with rfl|hm
    · exact hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
    exact (mem_filter.mp hi).2
  rw [he] at hb
  have hd : C S.card d := by
    rw [← R.raiz S]
    exact (H.property.1 _ hb).2.2
  let F := quita H _ hb (R.raizEn S) R.otros
  let E := reordena L (R.tarjeta S)
  refine ⟨⟨S,⟨d,hd⟩,E.symm F⟩,Subtype.ext ?_⟩
  rw [armaVal,E.apply_symm_apply]
  exact insert_erase hb

def reconstruye : Separadas (fun k => Libres L (base k)) (Raices C) a ≃ Familia A s :=
  Equiv.ofBijective R.arma ⟨R.armaInyectiva,R.armaSobreyectiva⟩

theorem peso (w : D → PowerSeries ℂ) (S : Finset (Fin a))
    (d : Raices C S.card) (F : Libres L (base (a-S.card))) :
    valor w (R.reconstruye ⟨S,d,F⟩) = w d.val * valor w F := by
  change (∏ b ∈ (R.arma ⟨S,d,F⟩).val, w b.2) = _
  rw [armaVal,prod_insert (ajeno (R.raizEn S) _ _)]
  exact congrArg (w d.val * ·) (valorReordena w (R.tarjeta S) F)

end Corte

variable {N a : ℕ}

/-- El nombre a queda reservado a la raíz. Cuando la marca es exterior,
    los demás nombres dan exactamente el grado a. -/
def indices (N a : ℕ) := univ.filter fun i : Fin (N+1) => i.val < a

def punto (N a : ℕ) : Fin (N+1) := ⟨min a N,by omega⟩

def incluye (h : a ≤ N) : Fin a ↪ Fin (N+1) :=
  ⟨fun i => ⟨i.val,by omega⟩,
    fun _ _ hi => Fin.ext (congrArg (fun j : Fin (N+1) => j.val) hi)⟩

theorem indicesMap (h : a ≤ N) : indices N a = univ.map (incluye h) := by
  ext i
  constructor
  · intro hi
    exact mem_map.mpr ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,Fin.ext rfl⟩
  intro hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _,j.isLt⟩

theorem puntoFuera (h : a ≤ N) : punto N a ∉ univ.map (incluye h) := by
  rw [← indicesMap h]
  simp [indices,punto,min_eq_left h]

theorem puntoNuevo (h : a ≤ N) :
    indices N (a+1) = insert (punto N a) (univ.map (incluye h)) := by
  rw [← indicesMap h]
  ext i
  simp only [indices,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,punto,min_eq_left h]
  omega

def regla (N : ℕ) (L C : ℕ → D → Prop) (a : ℕ) (B : Finset (Fin (N+1))) :=
  if punto N a ∈ B then C (B.card-1) else L B.card

def corteMarca (L C : ℕ → D → Prop) (h : a ≤ N) :
    Corte L C (regla N L C a) (indices N (a+1)) (indices N) a where
  r := punto N a
  f := incluye h
  nuevo := puntoFuera h
  soporte := puntoNuevo h
  tam i hi := by rw [indicesMap (hi.trans h),card_map,card_univ,Fintype.card_fin]
  otros B hb := if_neg hb
  raiz S := by
    have hx : punto N a ∉ S.map (incluye h) :=
      fun t => puntoFuera h (map_subset_map.mpr (subset_univ S) t)
    rw [regla,if_pos (mem_insert_self _ _),card_insert_of_not_mem hx,card_map,Nat.add_sub_cancel]

def corteInsercion (L : ℕ → D → Prop) (h : a < N) :
    Corte L (fun i => L (i+1)) (fun B => L B.card) (indices N (a+1)) (indices N) a where
  r := punto N a
  f := incluye h.le
  nuevo := puntoFuera h.le
  soporte := puntoNuevo h.le
  tam i hi := by rw [indicesMap (hi.trans h.le),card_map,card_univ,Fintype.card_fin]
  otros _ _ := rfl
  raiz S := by
    have hx : punto N a ∉ S.map (incluye h.le) :=
      fun t => puntoFuera h.le (map_subset_map.mpr (subset_univ S) t)
    rw [card_insert_of_not_mem hx,card_map]

def pesoSin (N : ℕ) (L : ℕ → D → Prop) (w : D → PowerSeries ℂ) (f : PowerSeries ℂ)
    (a : ℕ) (F : Libres L (indices N a)) := lectura (valor w F * f)

def pesoUna (N : ℕ) (L C : ℕ → D → Prop) (w : D → PowerSeries ℂ) (f : PowerSeries ℂ)
    (a : ℕ) (F : Familia (regla N L C a) (indices N (a+1))) := lectura (valor w F * f)

def pesoRaiz (C : ℕ → D → Prop) (w : D → PowerSeries ℂ)
    (i : ℕ) (d : Raices C i) := lectura (w d.val)

/-- La serie libre f queda en la parte sin la marca, incluso con S lleno. -/
theorem desmontaMarca (N G : ℕ) (L C : ℕ → D → Prop) (w : D → PowerSeries ℂ)
    (f : PowerSeries ℂ) :
    CortaMarca (pesoSin N L w f) (pesoUna N L C w f) (pesoRaiz C w) N G := by
  intro a ha
  refine ⟨(corteMarca L C ha).reconstruye,?_⟩
  intro S d F g _
  unfold pesoUna pesoRaiz pesoSin
  rw [Corte.peso,mul_assoc,lecturaProducto]

/-- El mismo modelo de partición, con una de las inserciones como raíz. -/
theorem desmontaInsercion (N G : ℕ) (L : ℕ → D → Prop) (w : D → PowerSeries ℂ)
    (f : PowerSeries ℂ) :
    Desmonta (pesoSin N L w f) (pesoRaiz (fun i => L (i+1)) w) N G := by
  intro a ha
  refine ⟨(corteInsercion L ha).reconstruye,?_⟩
  intro S d F g _
  unfold pesoRaiz pesoSin
  rw [Corte.peso,mul_assoc,lecturaProducto]

end
end Bloques
end ReinasUnica
