import CatalogoR6D

/-! Catálogo, quinta parte: todos los diagramas de una forma, con posiciones y líneas fijas,
son la suma de emparejamientos conexos de sus puertos con el campo completo. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasMarca
open ReinasRecorte hiding forma
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open ReinasC2Pesos.Ventanas (todos signo mem_todos)
open ReinasC2Pesos.Puertos (elige elecciones)
open ReinasC2Pesos.Parejas (forma modelo conexas criterio porGrado)
open ReinasC2Conjunto.Puertos (alCatalogo ida envia recibe)
open ReinasC2Radios (Wick.pareos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (D : Diagrama)

/-- Las condiciones de un diagrama que no dependen del emparejamiento. -/
def Buena : Prop :=
  (∀ i < D.q, (D.dirs i).card = 3 ∨ (D.dirs i).card = 4) ∧ (∀ i, D.q ≤ i → D.dirs i = ∅) ∧
  (∀ k < D.m, 3 ≤ D.puertos k) ∧ (∀ k, D.m ≤ k → D.puertos k = 0 ∧ D.fam k = .R) ∧
  (∀ F, D.marca = some F → F = .R ∨ F = .C)

variable {D} {d : ℕ} (e : Fin d ≃ ↥D.Puertos)

theorem modeloValido (h : Buena D) {σ : Fin d → Fin d} (hσ : σ ∈ Wick.pareos univ) :
    (modelo D e σ).Valido := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hh := envia e hσ
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hq,hpp,hn⟩ := hh.1 p hp
    have hx : p ∈ D.Puertos := hp
    exact ⟨hq,hpp,hn,by simp only [modelo,if_pos hq,if_pos hx]⟩
  · intro p hp
    exact ⟨hh.2 p hp,if_neg (show p ∉ D.Puertos from hp)⟩
  · intro p hp he
    have hx : p ∈ D.Puertos := hp
    simp only [modelo,if_pos hx] at he
    contradiction

theorem esPareoPareos {σ : Fin d → Fin d} : σ ∈ Wick.pareos univ ↔ esPareo σ := by
  unfold ReinasC2Radios.Wick.pareos esPareo
  simp

/-- La conexión del catálogo, leída en un tipo finito de vértices. -/
theorem conexoJunta {V : Type} [Fintype V] (h0 : 0 < d) (ν : Fin d → V) (hν : Function.Surjective ν)
    (w : V → ReinasCoste.Vertice) (hw : Function.Injective w) (he : ∀ i, (e i).val.vertice = w (ν i))
    (σ : Fin d → Fin d) : (modelo D e σ).Conexo ↔ junta ν σ := by
  have hp (i) : (modelo D e σ).par (e i).val = (e (σ i)).val := ida e σ i
  constructor
  · intro h T hT hc v
    obtain ⟨v0,hv0⟩ := hT
    obtain ⟨i0,rfl⟩ := hν v0
    obtain ⟨i,rfl⟩ := hν v
    obtain ⟨v1,h1,h2⟩ := h.2 {x | ∃ v ∈ T, w v = x} (fun p hp' hx => by
      obtain ⟨j,hj⟩ := e.surjective ⟨p,hp'⟩
      have hj' : (e j).val = p := congrArg Subtype.val hj
      obtain ⟨v1,h1,h2⟩ := hx
      rw [← hj',he] at h2
      rw [← hj',hp,he]
      exact ⟨_,hc j (hw h2 ▸ h1),rfl⟩) ⟨_,(e i0).property,ν i0,hv0,(he i0).symm⟩ _ (e i).property
    rw [he] at h2
    exact hw h2 ▸ h1
  · intro h
    refine ⟨⟨_,(e ⟨0,h0⟩).property⟩,?_⟩
    intro T hc ⟨p,hp',hx⟩ q hq
    obtain ⟨j,hj⟩ := e.surjective ⟨p,hp'⟩
    have hj' : (e j).val = p := congrArg Subtype.val hj
    obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
    have hi' : (e i).val = q := congrArg Subtype.val hi
    have := h (univ.filter fun v => w v ∈ T) ⟨ν j,by simp [← he,hj',hx]⟩ (fun i hi => by
      simp only [mem_filter,mem_univ,true_and,← he] at hi ⊢
      have := hc _ (e i).property hi
      rwa [hp] at this) (ν i)
    simpa [← he,hi'] using this

variable (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ)

theorem rotuloModelo (σ : Fin d → Fin d) (b : Fin D.m → Bool) (p : Puerto) :
    rotulo (M:=M) (modelo D e σ) y l m b p = rotulo D y l m b p := by
  cases p <;> rfl

theorem primerosModelo {R : Type} [CommRing R] (σ : Fin d → Fin d) (f : Puerto → Puerto → R) :
    ∏ p ∈ (modelo D e σ).primeros, f p ((modelo D e σ).par p) =
      ∏ i ∈ univ.filter (fun i => (e i).val.orden < (e (σ i)).val.orden), f (e i) (e (σ i)) := by
  unfold Diagrama.primeros
  rw [prod_filter,prod_filter]
  change ∏ p ∈ D.Puertos, _ = _
  rw [← prod_coe_sort D.Puertos,← e.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  have hp : (modelo D e σ).par (e i).val = (e (σ i)).val := ida e σ i
  rw [hp]

theorem orientaOrden : Orienta (fun i j : Fin d => (e i).val.orden < (e j).val.orden) := by
  intro i j hne
  have : (e i).val.orden ≠ (e j).val.orden := fun h =>
    hne (e.injective (Subtype.ext (orden_inj h)))
  omega

/-- Valor de una forma con sus posiciones y sus líneas, con los puertos P y los vértices V. -/
def valorForma {P V : Type} [Fintype P] (u : P ≃ ↥D.Puertos) (ν : P → V) : DosL :=
  num (nudos M.T D) * (sube (polSitios M.etiquetas D y) * ∑ b : Fin D.m → Bool, reparto b *
    sumaPar (QC A) ν (fun p => rotulo D y l m b (u p)) WellOrderingRel)

omit A in
theorem cambiaTres {α β γ δ R : Type} [AddCommMonoid R] (E : Finset α) (Y : Finset β) (N : Finset γ)
    (L : Finset δ) (G : α → β → γ → δ → R) :
    ∑ S ∈ E, ∑ y ∈ Y, ∑ l ∈ N, ∑ m ∈ L, G S y l m = ∑ y ∈ Y, ∑ l ∈ N, ∑ m ∈ L, ∑ S ∈ E, G S y l m := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]

theorem porForma (h : Buena D) (mk : Bool) (hm : signo mk D) {a g L : ℕ} (hl : a+3*g ≤ L)
    {P V : Type} [Fintype P] [Fintype V] [Nonempty P] (u : P ≃ ↥D.Puertos) (ν : P → V)
    (hν : Function.Surjective ν) (w : V → ReinasCoste.Vertice) (hw : Function.Injective w)
    (hu : ∀ p, (u p).val.vertice = w (ν p)) :
    ∑ E ∈ (todos M mk L).filter (fun E => forma E = forma D), Red.abierta A E a g =
      simetriaRed D * ∑ y : Fin D.q → Fin M.T.n × Fin M.T.n, ∑ l ∈ nudosEn M.T D,
        ∑ m ∈ D.lineasMarca M.T, leeL (valorForma A y l m u ν) a (g:ℤ) := by
  let c : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let e : Fin (Fintype.card P) ≃ ↥D.Puertos := c.trans u
  let i : Fin (Fintype.card P) := ⟨0,Fintype.card_pos⟩
  have valor (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ) :
      valorForma A y l m u ν = ∑ σ ∈ conexas D e i, num (nudos M.T D) *
        (sube (polSitios M.etiquetas D y) * ∑ b : Fin D.m → Bool, reparto b *
        ∏ p ∈ (modelo D e σ).primeros, QC A (rotulo D y l m b p)
          (rotulo D y l m b ((modelo D e σ).par p))) := by
    rw [← mul_sum,← mul_sum,sum_comm]
    refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun b _ => ?_))
    rw [← mul_sum]
    refine congrArg (_ * ·) ?_
    rw [← transporta (QC A) (aristaSim A) c (Equiv.refl V) (ν:=fun i => ν (c i))
      (lab:=fun i => rotulo D y l m b (e i)) (fun _ => rfl) (fun _ => rfl) (orientaOrden e) orientaBuena]
    unfold sumaPar
    refine sum_congr ?_ fun σ _ => Eq.trans (prod_congr (by ext; simp) fun _ _ => rfl)
      (primerosModelo e σ (fun p q => QC A (rotulo D y l m b p) (rotulo D y l m b q))).symm
    ext σ
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h1,h2⟩
      exact (criterio D e i (esPareoPareos.mpr h1)).mpr
        ((conexoJunta e i.pos _ (hν.comp c.surjective) w hw (fun i => hu (c i)) σ).mpr h2)
    · intro h1
      have h2 := (mem_filter.mp h1).1
      exact ⟨esPareoPareos.mp h2,(conexoJunta e i.pos _ (hν.comp c.surjective) w hw
        (fun i => hu (c i)) σ).mp ((criterio D e i h2).mp h1)⟩
  simp_rw [valor,leeLSuma]
  by_cases hex : (Wick.pareos (univ : Finset (Fin (Fintype.card P)))).Nonempty
  · obtain ⟨σ0,h0⟩ := hex
    have hv := modeloValido e h h0
    have hg := porGrado (modelo D e σ0) e i hv M mk hm a g L hl
    have hc (E : Diagrama) (hE : E.Valido) : ReinasC2Pesos.Ventanas.peso M E a g =
        Red.abierta A E a g := (Red.conserva A E hE a g).symm
    refine Eq.trans (sum_congr rfl (fun E hE =>
      (hc E ((mem_todos M mk L E).mp (mem_filter.mp hE).1).1).symm)) (hg.trans ?_)
    have h2 : ∀ σ ∈ conexas D e i, ∑ S ∈ elecciones (modelo D e σ),
        ReinasC2Pesos.Ventanas.peso M (elige (modelo D e σ) S) a g = simetriaRed D *
        ∑ y : Fin D.q → Fin M.T.n × Fin M.T.n, ∑ l ∈ nudosEn M.T D, ∑ m ∈ D.lineasMarca M.T,
          ∑ S ∈ elecciones (modelo D e σ), Red.punto A (elige (modelo D e σ) S) y l m a g := by
      intro σ _
      rw [← cambiaTres,mul_sum]
      exact sum_congr rfl fun S hS => hc _ (mem_filter.mp hS).2
    refine (sum_congr rfl h2).trans ?_
    rw [← mul_sum,cambiaTres]
    refine congrArg (_ * ·) (sum_congr rfl fun y _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun m _ => sum_congr rfl fun σ hσ => ?_)
    refine (columna A (modelo D e σ) y l m (modeloValido e h (mem_filter.mp hσ).1) a g).trans ?_
    simp only [rotuloModelo]
    rfl
  · have hn : conexas D e i = ∅ := by
      unfold ReinasC2Pesos.Parejas.conexas
      rw [not_nonempty_iff_eq_empty.mp hex,filter_empty]
    rw [hn]
    simp only [sum_empty,sum_const_zero,mul_zero]
    refine sum_eq_zero fun E hE => (hex ?_).elim
    obtain ⟨hE,hf⟩ := mem_filter.mp hE
    have hv := ((mem_todos M mk L E).mp hE).1
    have hp : E.Puertos = D.Puertos := by
      have h0 := congrArg Diagrama.Puertos hf
      exact h0
    refine ⟨_,recibe e (τ:=E.par) ⟨fun p h => ?_,fun p h => (v_fuera hv (hp ▸ h)).1⟩⟩
    obtain ⟨hq,hpp,hn,_⟩ := v_par hv (hp ▸ h)
    exact ⟨hp ▸ hq,hpp,hn⟩

/-- El vértice de cada puerto, entre los vértices que tienen alguno. -/
def verticeDe (D : Diagrama) (p : ↥D.Puertos) : ↥(D.Puertos.image Puerto.vertice) :=
  ⟨p.val.vertice,mem_image_of_mem _ p.2⟩

/-- El mismo valor, con los puertos y los vértices del propio diagrama. -/
def valorD (D : Diagrama) (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ) : DosL :=
  valorForma A y l m (Equiv.refl _) (verticeDe D)

theorem porDiagrama (h : Buena D) (hp : D.Puertos.Nonempty) (mk : Bool) (hm : signo mk D) {a g L : ℕ}
    (hl : a+3*g ≤ L) :
    ∑ E ∈ (todos M mk L).filter (fun E => forma E = forma D), Red.abierta A E a g =
      simetriaRed D * ∑ y : Fin D.q → Fin M.T.n × Fin M.T.n, ∑ l ∈ nudosEn M.T D,
        ∑ m ∈ D.lineasMarca M.T, leeL (valorD A D y l m) a (g:ℤ) := by
  have : Nonempty ↥D.Puertos := hp.to_subtype
  refine porForma A h mk hm hl (Equiv.refl _) (verticeDe D) ?_ Subtype.val Subtype.val_injective
    (fun _ => rfl)
  rintro ⟨v,hv⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  exact ⟨⟨p,hp⟩,rfl⟩

/-- Cualquier otra numeración de los puertos y de los vértices da la misma suma. -/
theorem cambiaPuertos {P V : Type} [Fintype P] (r : P → Puerto) (hi : Function.Injective r)
    (hr : ∀ p, r p ∈ D.Puertos) (hs : ∀ q ∈ D.Puertos, ∃ p, r p = q) (ν : P → V)
    (hν : Function.Surjective ν) (w : V → ReinasCoste.Vertice) (hw : Function.Injective w)
    (hu : ∀ p, (r p).vertice = w (ν p)) (lab : Puerto → Pto) {lab' : P → Pto}
    (hl : ∀ p, lab (r p) = lab' p) :
    sumaPar (QC A) (verticeDe D) (fun p => lab p.val) WellOrderingRel =
      sumaPar (QC A) ν lab' WellOrderingRel := by
  let e : P ≃ ↥D.Puertos := Equiv.ofBijective (fun p => ⟨r p,hr p⟩)
    ⟨fun p q h => hi (congrArg Subtype.val h),fun ⟨q,hq⟩ => (hs q hq).imp fun p hp => Subtype.ext hp⟩
  have hv (v : V) : w v ∈ D.Puertos.image Puerto.vertice := by
    obtain ⟨p,rfl⟩ := hν v
    exact mem_image.mpr ⟨r p,hr p,hu p⟩
  let f : V ≃ ↥(D.Puertos.image Puerto.vertice) := Equiv.ofBijective (fun v => ⟨w v,hv v⟩)
    ⟨fun p q h => hw (congrArg Subtype.val h),fun ⟨x,hx⟩ => by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨p,rfl⟩ := hs q hq
      exact ⟨ν p,Subtype.ext (hu p).symm⟩⟩
  exact (transporta (QC A) (aristaSim A) e f (fun p => Subtype.ext (hu p)) hl
    orientaBuena orientaBuena).symm

end
end FilasR6.Cat
