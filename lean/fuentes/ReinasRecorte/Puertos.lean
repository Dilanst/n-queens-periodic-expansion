import ReinasRecorte.Marcas
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option

/-! Recuento uniforme para puertos numerados. Se conserva el emparejamiento
como función en el mismo tipo de puerto usado por ReinasCoste. Al quitar
cada par sólo se elige el compañero del primer puerto. -/
namespace ReinasRecorte
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 600000

def Empareja {α : Type*} (s : Finset α) (f : α → α) : Prop :=
  (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) ∧ ∀ x ∉ s, f x = x

theorem coberturaPares {α : Type*} (K n : ℕ) (hK : 0 < K) (s : Finset α)
    (hs : s.card ≤ K) (hn : s.card ≤ 2*n) :
    ∃ F : Finset (α → α), F.card ≤ K^n ∧ ∀ f, Empareja s f → f ∈ F := by
  have vacio : ∀ k (t : Finset α), t = ∅ →
      ∃ F : Finset (α → α), F.card ≤ K^k ∧ ∀ f, Empareja t f → f ∈ F := by
    intro k t ht
    refine ⟨{id}, ?_, ?_⟩
    · rw [card_singleton]
      exact Nat.one_le_pow k K hK
    · intro f hf
      exact mem_singleton.mpr (funext fun x => hf.2 x (by simp [ht]))
  induction n generalizing s with
  | zero => exact vacio 0 s (card_eq_zero.mp (by omega))
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · exact vacio _ s h
    let t := s.erase x
    have ht : t.card = s.card - 1 := card_erase_of_mem hx
    have paso : ∀ y ∈ t, ∃ F : Finset (α → α), F.card ≤ K^n ∧
        ∀ f, Empareja (t.erase y) f → f ∈ F := by
      intro y hy
      have he := card_erase_of_mem hy
      exact ih _ (by omega) (by omega)
    choose! F hF hmem using paso
    let adj := fun (y : α) (g : α → α) (z : α) =>
      if z = x then y else if z = y then x else g z
    refine ⟨t.biUnion (fun y => (F y).image (adj y)), ?_, ?_⟩
    · calc
        _ ≤ ∑ y ∈ t, ((F y).image (adj y)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ t, K^n := sum_le_sum fun y hy => card_image_le.trans (hF y hy)
        _ = t.card * K^n := by simp
        _ ≤ K ^ (n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    · intro f hf
      let y := f x
      obtain ⟨hy, hyx, hne⟩ := hf.1 x hx
      have hyt : y ∈ t := mem_erase.mpr ⟨hne, hy⟩
      let g := fun z => if z ∈ t.erase y then f z else z
      have hg : Empareja (t.erase y) g := by
        refine ⟨?_, fun z hz => if_neg hz⟩
        intro z hz
        obtain ⟨hz1, hz2, hz3⟩ := show z ≠ y ∧ z ≠ x ∧ z ∈ s by
          simpa only [t, mem_erase] using hz
        obtain ⟨hfz, hzz, hne'⟩ := hf.1 z hz3
        have hfx : f z ≠ x := fun e => hz1 (by simpa only [e] using hzz.symm)
        have hfy : f z ≠ y := fun e => hz2 (by rw [← hzz, e]; exact hyx)
        have hfmem : f z ∈ t.erase y := mem_erase.mpr ⟨hfy, mem_erase.mpr ⟨hfx, hfz⟩⟩
        simp only [g, if_pos hz, if_pos hfmem]
        exact ⟨hfmem, hzz, hne'⟩
      refine mem_biUnion.mpr ⟨y, hyt, mem_image.mpr ⟨g, hmem y hyt _ hg, ?_⟩⟩
      funext z
      by_cases hxz : z = x
      · simp [adj, hxz, y]
      by_cases hyz : z = y
      · change (if z = x then y else if z = y then x else g z) = f z
        rw [if_neg hxz, if_pos hyz, hyz]
        exact hyx.symm
      by_cases hzs : z ∈ s
      · simp [adj, hxz, hyz, g, t, hzs]
      · simp [adj, hxz, hyz, g, t, hzs, hf.2 z hzs]

section
open ReinasCoste

/-- Los dos recuentos a partir de la ley de tamaño ya verificada. -/
theorem puertosFisicos {D : Diagrama} {j : ℕ} (hv : D.Valido) (hc : D.Conexo)
    (hj : 0 < j) (hd : D.coste = (j : ℤ)) :
    D.Puertos.card ≤ 46*j ∧ (∑ k ∈ range D.m, D.puertos k) ≤ 28*j := by
  obtain ⟨hq, hk⟩ := tamanoFinal D hv hc (by omega)
  let nudos := D.Puertos.filter fun p => p.esNudo = true
  let sitios := D.Puertos.filter fun p => p.esNudo = false
  have hn : nudos.card ≤ 4*D.q + 1 + 2*D.k := fn_nudoP hv
  have hs : sitios.card ≤ 4*D.q + 1 := fn_noNudo D
  constructor
  · have hu : D.Puertos ⊆ nudos ∪ sitios := by
      intro p hp
      cases h : p.esNudo <;> simp [nudos, sitios, hp, h]
    have := (card_le_card hu).trans (card_union_le _ _)
    omega
  · let S : Finset (Σ _ : ℕ, ℕ) :=
      (range D.m).sigma (fun k => range (D.puertos k))
    have hS : S.card = ∑ k ∈ range D.m, D.puertos k := by
      simp [S, card_sigma]
    let u : (Σ _ : ℕ, ℕ) → Puerto := fun x => .nudo x.1 x.2
    have hu : Function.Injective u := by
      rintro ⟨i,a⟩ ⟨k,b⟩ he
      obtain ⟨rfl,rfl⟩ := Puerto.nudo.inj he
      rfl
    have hsub : S.image u ⊆ nudos := by
      intro p hp
      obtain ⟨⟨k,l⟩, h, rfl⟩ := mem_image.mp hp
      simp only [S, mem_sigma, mem_range] at h
      exact mem_filter.mpr ⟨(nudo_mem D k l).mpr h, rfl⟩
    have ht := card_le_card hsub
    rw [card_image_of_injective _ hu] at ht
    omega

def factNudos (D : Diagrama) : ℕ :=
  ∏ k ∈ range D.m, (D.puertos k).factorial

theorem nudosFisicos {D : Diagrama} {j : ℕ} (hv : D.Valido) (hc : D.Conexo)
    (hj : 0 < j) (hd : D.coste = (j : ℤ)) : factNudos D ≤ (28*j)^(28*j) := by
  have ht := (puertosFisicos hv hc hj hd).2
  calc
    _ ≤ ∏ k ∈ range D.m, (28*j)^(D.puertos k) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro k hk
      have hi := single_le_sum (f := D.puertos) (fun _ _ => Nat.zero_le _) hk
      exact (D.puertos k).factorial_le_pow.trans (Nat.pow_le_pow_left (hi.trans ht) _)
    _ = (28*j)^(∑ k ∈ range D.m, D.puertos k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) ht

theorem parFisico {D : Diagrama} (hv : D.Valido) : Empareja D.Puertos D.par := by
  refine ⟨fun x hx => ?_, fun x hx => (v_fuera hv hx).1⟩
  obtain ⟨hp,hpp,hne,_⟩ := v_par hv hx
  exact ⟨hp,hpp,hne⟩

/-- Dentro de una decoración fija, cada emparejamiento aparece como mucho
una vez. Los pesos pueden depender de todos los grados y de la asignación. -/
theorem cuentaDecoracion (j : ℕ) (hj : 0 < j) (S : Finset Diagrama)
    (hS : ∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j:ℤ))
    (hP : ∀ D ∈ S, ∀ E ∈ S, D.Puertos = E.Puertos)
    (hinj : Set.InjOn Diagrama.par S) : S.card ≤ (46*j)^(23*j) := by
  rcases S.eq_empty_or_nonempty with he | ⟨D,hD⟩
  · simp [he]
  obtain ⟨hv,hc,hd⟩ := hS D hD
  have ht := (puertosFisicos hv hc hj hd).1
  obtain ⟨F,hF,hmem⟩ := coberturaPares (46*j) (23*j) (by omega) D.Puertos ht (by omega)
  have hsub : S.image Diagrama.par ⊆ F := by
    intro f hf
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
    exact hmem _ (by rw [hP D hD E hE]; exact parFisico (hS E hE).1)
  have hu := (card_le_card hsub).trans hF
  rw [card_image_of_injOn hinj] at hu
  exact hu

/-- Todas las listas de valencias positivas de suma a lo sumo b, incluida
la lista vacía. No se cobra una elección en 0…b por cada nudo. -/
def listasNudos : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | b+1 => listasNudos b ∪ (Icc 1 (b+1)).biUnion fun v =>
    (composiciones v (b+1)).toFinset

theorem listasCard (b : ℕ) : (listasNudos b).card ≤ 2^b := by
  induction b with
  | zero => simp [listasNudos]
  | succ b ih =>
    rw [listasNudos]
    refine (card_union_le _ _).trans ((Nat.add_le_add ih
      (card_biUnion_le.trans (sum_le_sum fun _ _ => List.toFinset_card_le _))).trans ?_)
    rw [longitudCostes, pow_succ, Nat.mul_two]

theorem listaComposicion (L : List ℕ) (h : ∀ i ∈ L, 0 < i) :
    L ∈ composiciones L.length L.sum := by
  induction L with
  | nil => simp [composiciones]
  | cons i L ih =>
    have hi := h i (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    rw [List.length_cons, List.sum_cons, composiciones]
    refine List.mem_flatMap.mpr ⟨i-1, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨L, ?_, ?_⟩⟩
    · rw [show i + L.sum - (i - 1 + 1) = L.sum by omega]
      exact ht
    · rw [show i-1+1=i by omega]

theorem listaMenor (L : List ℕ) (h : ∀ i ∈ L, 0 < i) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have := h i (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    rw [List.length_cons, List.sum_cons]
    omega

theorem listaMem (b : ℕ) (L : List ℕ) (h : ∀ i ∈ L, 0 < i) (hs : L.sum ≤ b) :
    L ∈ listasNudos b := by
  have hl := listaMenor L h
  induction b with
  | zero =>
    have h0 : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h0, listasNudos]
  | succ b ih =>
    rw [listasNudos]
    by_cases t : L.sum ≤ b
    · exact mem_union_left _ (ih t)
    have hpos : 0 < L.length := by
      cases L with
      | nil => simp at t
      | cons => simp
    refine mem_union_right _ (mem_biUnion.mpr
      ⟨L.length, mem_Icc.mpr ⟨hpos,by omega⟩, List.mem_toFinset.mpr ?_⟩)
    rw [← show L.sum = b+1 by omega]
    exact listaComposicion L h

def largos (D : Diagrama) := (List.range D.m).map D.puertos

theorem largosSuma (D : Diagrama) :
    (largos D).sum = ∑ k ∈ range D.m, D.puertos k := by
  have aux : ∀ n, ((List.range n).map D.puertos).sum = ∑ k ∈ range n, D.puertos k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.sum_range_succ, sum_range_succ, ih]
  exact aux D.m

abbrev BaseForma (b : ℕ) := (Fin b → Finset Fam) × (Fin b → Fam) × Option Fam
abbrev Forma (b : ℕ) := BaseForma b × ℕ × List ℕ

def forma (b : ℕ) (D : Diagrama) : Forma b :=
  ((fun i => D.dirs i, fun k => D.fam k, D.marca), D.q, largos D)

def formas (b : ℕ) : Finset (Forma b) :=
  univ ×ˢ ((range (b+1)) ×ˢ listasNudos b)

theorem formaMem {D : Diagrama} {j : ℕ} (hv : D.Valido) (hc : D.Conexo)
    (hj : 0 < j) (hd : D.coste = (j : ℤ)) :
    forma (28*j) D ∈ formas (28*j) := by
  have hq := (tamanoFinal D hv hc (by omega)).1
  have hs := (puertosFisicos hv hc hj hd).2
  rw [← largosSuma] at hs
  refine mem_product.mpr ⟨mem_univ _, mem_product.mpr
    ⟨mem_range.mpr (show D.q < 28*j+1 by omega), listaMem _ _ ?_ hs⟩⟩
  intro i hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  have := v_puertos hv (List.mem_range.mp hk)
  omega

theorem formaIgual {b : ℕ} {D E : Diagrama} (hD : D.Valido) (hE : E.Valido)
    (hm : D.m ≤ b) (hq : D.q ≤ b) (he : forma b D = forma b E) :
    D.Puertos = E.Puertos ∧ (D.par = E.par → D.tipo = E.tipo → D = E) := by
  simp only [forma, Prod.mk.injEq] at he
  obtain ⟨⟨h1,h2,h3⟩,h4,h5⟩ := he
  have h6 : D.m = E.m := by simpa [largos] using congrArg List.length h5
  have hdir : D.dirs = E.dirs := by
    funext i
    by_cases hi : i < b
    · exact congrFun h1 ⟨i,hi⟩
    · rw [v_dirs hD (by omega), v_dirs hE (by omega)]
  have hfam : D.fam = E.fam := by
    funext i
    by_cases hi : i < b
    · exact congrFun h2 ⟨i,hi⟩
    · rw [(v_norm hD (by omega)).2, (v_norm hE (by omega)).2]
  have hpu : D.puertos = E.puertos := by
    funext i
    by_cases hi : i < D.m
    · have hi' : i < E.m := by omega
      have hget := congrArg (fun L : List ℕ => L[i]?) h5
      simpa [largos, hi, hi'] using hget
    · rw [(v_norm hD (by omega)).1, (v_norm hE (by omega)).1]
  refine ⟨?_, fun hp ht => Diagrama.ext h4 hdir h6 hfam hpu h3 hp ht⟩
  unfold Diagrama.Puertos Diagrama.puertosSitio Diagrama.puertosNudo Diagrama.puertosMarca
  rw [h4, hdir, h6, hpu, h3]

def baseFormas : ℕ := 16^28 * (4^28 * 5) * (2^28 * 2^28)

theorem formasCard (j : ℕ) (hj : 0 < j) : (formas (28*j)).card ≤ baseFormas^j := by
  have h5 : 5 ≤ (5:ℕ)^j := by
    have aux : (5:ℕ)^1 ≤ 5^j := Nat.pow_le_pow_right (by decide) hj
    simpa using aux
  have h2 : ∀ b : ℕ, b+1 ≤ 2^b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ]; omega
  have h4 : Fintype.card Fam = 4 := rfl
  have h16 : Fintype.card (Finset Fam) = 16 := by rw [Fintype.card_finset,h4]; rfl
  unfold formas baseFormas
  simp only [card_product, card_univ, card_range, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_option, h16, h4, BaseForma]
  simp only [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl h5))
    (Nat.mul_le_mul (h2 _) (listasCard _))

def tiposCampo (D : Diagrama) : Finset Puerto := D.Puertos.filter (fun p => D.tipo p = .campo)

theorem tiposIguales {D E : Diagrama} (hD : D.Valido) (hE : E.Valido)
    (he : tiposCampo D = tiposCampo E) : D.tipo = E.tipo := by
  have iffCampo : ∀ F : Diagrama, F.Valido → ∀ p, p ∈ tiposCampo F ↔ F.tipo p = .campo := by
    intro F hv p
    by_cases h : p ∈ F.Puertos
    · simp [tiposCampo, h]
    · simp [tiposCampo, h, (v_fuera hv h).2]
  funext p
  have ht : D.tipo p = .campo ↔ E.tipo p = .campo := by
    rw [← iffCampo _ hD p, ← iffCampo _ hE p, he]
  cases hd : D.tipo p <;> cases he' : E.tipo p <;> simp [hd, he'] at ht ⊢

theorem cardFibras {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β)
    (L : ℕ) (h : ∀ x ∈ S, f x ∈ T)
    (hL : ∀ y ∈ T, (S.filter fun x => f x = y).card ≤ L) :
    S.card ≤ T.card * L := by
  rw [card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) (fun x hx => h x hx)]
  simpa using sum_le_sum hL

theorem cuentaForma (j : ℕ) (hj : 0 < j) (S : Finset Diagrama)
    (hS : ∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j:ℤ))
    (hP : ∀ D ∈ S, ∀ E ∈ S, forma (28*j) D = forma (28*j) E) :
    S.card ≤ 2^(46*j) * (46*j)^(23*j) := by
  rcases S.eq_empty_or_nonempty with he | ⟨D,hD⟩
  · simp [he]
  obtain ⟨hv,hc,hd⟩ := hS D hD
  have ht := (puertosFisicos hv hc hj hd).1
  have he : ∀ F ∈ S, ∀ E ∈ S, F.Puertos = E.Puertos ∧
      (F.par = E.par → F.tipo = E.tipo → F = E) := by
    intro F hF E hE
    obtain ⟨hf,hc',hd'⟩ := hS F hF
    have ⟨hq,hk⟩ := tamanoFinal F hf hc' (by omega)
    have hm := fn_m_le hf
    exact formaIgual hf (hS E hE).1 (by omega) (by omega) (hP F hF E hE)
  have hset : ∀ F ∈ S, tiposCampo F ∈ D.Puertos.powerset := by
    intro F hF
    rw [mem_powerset, (he D hD F hF).1]
    exact filter_subset _ _
  have ht' : D.Puertos.powerset.card ≤ 2^(46*j) := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) ht
  refine (cardFibras S _ tiposCampo ((46*j)^(23*j)) hset ?_).trans
    (Nat.mul_le_mul_right _ ht')
  intro y _
  refine cuentaDecoracion j hj _ (fun F h => hS F (mem_filter.mp h).1)
    (fun F h E h' => (he F (mem_filter.mp h).1 E (mem_filter.mp h').1).1) ?_
  intro F hF E hE hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hF
  obtain ⟨h3,h4⟩ := mem_filter.mp hE
  exact (he F h1 E h3).2 hp (tiposIguales (hS F h1).1 (hS E h3).1 (h2.trans h4.symm))

def baseDiagramas : ℕ := baseFormas * 2^46

theorem cuentaDiagramas (j : ℕ) (hj : 0 < j) (S : Finset Diagrama)
    (hS : ∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j:ℤ)) :
    S.card ≤ baseDiagramas ^ j * (46*j)^(23*j) := by
  have hset : ∀ D ∈ S, forma (28*j) D ∈ formas (28*j) := by
    intro D hD
    obtain ⟨hv,hc,hd⟩ := hS D hD
    exact formaMem hv hc hj hd
  have hlim : (formas (28*j)).card * (2^(46*j) * (46*j)^(23*j)) ≤
      baseDiagramas ^ j * (46*j)^(23*j) := by
    unfold baseDiagramas
    rw [mul_pow baseFormas, ← pow_mul, mul_assoc _ (2^(46*j))]
    exact Nat.mul_le_mul_right _ (formasCard j hj)
  refine (cardFibras S _ (forma (28*j)) _ hset ?_).trans hlim
  intro y _
  refine cuentaForma j hj _ (fun D h => hS D (mem_filter.mp h).1) ?_
  intro D hD E hE
  exact (mem_filter.mp hD).2.trans (mem_filter.mp hE).2.symm

/-- Hipótesis local. Se exige la cota de las asignaciones de cada red,
sin ninguna hipótesis sobre su número ni sobre los productos de marcas. -/
def Asignaciones (N G j : ℕ) (C s : ℝ) (X : Serie2) : Prop :=
  ∃ (S : Finset Diagrama) (W : Diagrama → Serie2),
    (∀ D ∈ S, D.Valido ∧ D.Conexo ∧ D.coste = (j : ℤ)) ∧
    (∀ D ∈ S, masa N G (W D) ≤ C ^ j * (factNudos D : ℝ) / s ^ j) ∧
    X = fun a g => ∑ D ∈ S, W D a g

theorem cotaConexa {N G j : ℕ} {C s : ℝ} {X : Serie2} (hj : 0 < j)
    (hC : 0 ≤ C) (hs : 0 < s) (h : Asignaciones N G j C s X) :
    masa N G X ≤ bruto (baseDiagramas * C) s j := by
  obtain ⟨S,W,hS,hW,rfl⟩ := h
  have hnum : (S.card : ℝ) ≤ (baseDiagramas:ℝ)^j * (46 * (j:ℝ))^(23*j) := by
    exact_mod_cast cuentaDiagramas j hj S hS
  let F := C^j * (28 * (j:ℝ))^(28*j) / s^j
  have hF : 0 ≤ F := by unfold F; positivity
  have h1 : ∀ D ∈ S, masa N G (W D) ≤ F := by
    intro D hD
    obtain ⟨hv,hc,hd⟩ := hS D hD
    have ht : (factNudos D:ℝ) ≤ (28 * (j:ℝ))^(28*j) := by
      exact_mod_cast nudosFisicos hv hc hj hd
    exact (hW D hD).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
  calc
    _ ≤ ∑ D ∈ S, F := (masaFin N G S W).trans (sum_le_sum h1)
    _ = (S.card:ℝ) * F := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hnum hF).trans (le_of_eq (by
      unfold F bruto
      rw [mul_pow (baseDiagramas:ℝ)]
      ring))

theorem desdeAsignaciones {N J : ℕ} {C s : ℝ} {R : ℕ → ℕ → ℂ}
    (hC : 0 ≤ C) (hs : 0 < s) (U V : ℕ → Serie2)
    (h : ∀ j, 0 < j → j ≤ ReinasOperador.costeMax N J →
      Asignaciones N (ReinasOperador.gradoAux N J) j C s (U j) ∧
      Asignaciones N (ReinasOperador.gradoAux N J) j C s (V j))
    (hr : ∀ i < ReinasOperador.costeMax N J - J, ∀ a < N,
      R i a = ∑ g ∈ range (ReinasOperador.gradoAux N J + 1), marca U V (J+1+i) (a+1) g) :
    DatosCoste N J (baseDiagramas * C) s R := by
  refine ⟨U, V, ?_, hr⟩
  intro j hj hi
  exact ⟨cotaConexa hj hC hs (h j hj hi).1, cotaConexa hj hC hs (h j hj hi).2⟩

end
end
end ReinasRecorte
