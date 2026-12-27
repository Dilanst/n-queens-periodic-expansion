import CatalogoR6G

/-! Catálogo, cierre: la suma del motor sobre `todos` es la suma conexa de palabras de vértices. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasMarca
open ReinasRecorte hiding forma
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Absorcion
open ReinasC2Paso.Ensamble hiding signo
open ReinasC2Pesos.Ventanas (todos signo mem_todos)
open ReinasC2Pesos.Parejas (forma)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

/-- Datos de una forma con q sitios y n nudos. -/
abbrev Molde (p : ℕ × ℕ) := (Fin p.1 → Finset Fam) × (Fin p.2 → Fam × ℕ) × Option Fam

def deMolde {p : ℕ × ℕ} (c : Molde p) : Diagrama := figura c.1 c.2.1 c.2.2

def moldeDe (D : Diagrama) : Σ p : ℕ × ℕ, Molde p :=
  ⟨(D.q,D.m),fun i => D.dirs i,fun i => (D.fam i,D.puertos i),D.marca⟩

theorem moldeFigura {p : ℕ × ℕ} (c : Molde p) : moldeDe (deMolde c) = ⟨p,c⟩ := by
  obtain ⟨d,f,o⟩ := c
  simp [moldeDe,deMolde,figura]

theorem formaMolde {D : Diagrama} (hv : D.Valido) : forma D = deMolde (moldeDe D).2 := by
  apply Diagrama.ext
  · rfl
  · funext i
    by_cases h : i < D.q
    · simp [forma,deMolde,moldeDe,figura,h]
    · simp [forma,deMolde,moldeDe,figura,h,v_dirs hv (not_lt.mp h)]
  · rfl
  · funext i
    by_cases h : i < D.m
    · simp [forma,deMolde,moldeDe,figura,h]
    · simp [forma,deMolde,moldeDe,figura,h,(v_norm hv (not_lt.mp h)).2]
  · funext i
    by_cases h : i < D.m
    · simp [forma,deMolde,moldeDe,figura,h]
    · simp [forma,deMolde,moldeDe,figura,h,(v_norm hv (not_lt.mp h)).1]
  · rfl
  · rfl
  · rfl

/-- Una forma determina sus datos y al revés. -/
theorem mismaForma {D : Diagrama} (hv : D.Valido) {p : ℕ × ℕ} (c : Molde p) :
    moldeDe D = ⟨p,c⟩ ↔ forma D = forma (deMolde c) := by
  constructor
  · intro h
    rw [formaMolde hv]
    have e : ∀ x : (Σ p : ℕ × ℕ, Molde p), x = ⟨p,c⟩ → deMolde x.2 = deMolde c := by
      rintro _ rfl
      rfl
    exact e _ h
  · intro h
    rw [← moldeFigura c]
    have h0 := congrArg moldeDe h
    exact h0

def moldes (mk : Bool) (B : ℕ) (p : ℕ × ℕ) : Finset (Molde p) :=
  Fintype.piFinset (fun _ => univ.filter fun F : Finset Fam => F.card = 3 ∨ F.card = 4) ×ˢ
    Fintype.piFinset (fun _ => (univ : Finset Fam) ×ˢ Icc 3 B) ×ˢ familiasM mk

theorem enMoldes {mk : Bool} {B : ℕ} {p : ℕ × ℕ} (c : Molde p) : c ∈ moldes mk B p ↔
    (∀ i, (c.1 i).card = 3 ∨ (c.1 i).card = 4) ∧ (∀ i, 3 ≤ (c.2.1 i).2 ∧ (c.2.1 i).2 ≤ B) ∧
      c.2.2 ∈ familiasM mk := by
  simp only [moldes,mem_product,Fintype.mem_piFinset,mem_filter,mem_univ,true_and,mem_Icc]

theorem familiaSigno {mk : Bool} {D : Diagrama} : D.marca ∈ familiasM mk ↔
    signo mk D ∧ ∀ F, D.marca = some F → F = .R ∨ F = .C := by
  cases mk with
  | false =>
    simp only [familiasM,signo,Bool.false_eq_true,if_false,mem_singleton]
    exact ⟨fun h => ⟨h,fun F hF => by rw [h] at hF; cases hF⟩,fun h => h.1⟩
  | true =>
    simp only [familiasM,signo,if_true,mem_insert,mem_singleton]
    cases D.marca with
    | none => simp
    | some F => simp

theorem buenaMolde {mk : Bool} {B : ℕ} {p : ℕ × ℕ} {c : Molde p} (h : c ∈ moldes mk B p) :
    Buena (deMolde c) ∧ signo mk (deMolde c) := by
  obtain ⟨h1,h2,h3⟩ := (enMoldes c).mp h
  have hs := (familiaSigno (D:=deMolde c)).mp h3
  refine ⟨⟨?_,?_,?_,?_,hs.2⟩,hs.1⟩
  · intro i hi
    change i < p.1 at hi
    simpa only [deMolde,figura,hi,dif_pos] using h1 ⟨i,hi⟩
  · intro i hi
    change p.1 ≤ i at hi
    simp [deMolde,figura,not_lt.mpr hi]
  · intro i hi
    change i < p.2 at hi
    simpa only [deMolde,figura,hi,dif_pos] using (h2 ⟨i,hi⟩).1
  · intro i hi
    change p.2 ≤ i at hi
    simp [deMolde,figura,not_lt.mpr hi]

theorem conPuertos {mk : Bool} {B : ℕ} {p : ℕ × ℕ} {c : Molde p} (h : c ∈ moldes mk B p)
    (hp : p ∈ pares mk B) : (deMolde c).Puertos.Nonempty := by
  obtain ⟨h1,h2,h3⟩ := (enMoldes c).mp h
  obtain ⟨hB,_,_,_,_⟩ := (buenaMolde h).1
  obtain ⟨n,_,hn⟩ := (mem_filter.mp hp).2
  by_cases hq : 0 < p.1
  · have hc : 0 < ((deMolde c).dirs 0).card := by rcases hB 0 hq with h|h <;> omega
    obtain ⟨F,hF⟩ := card_pos.mp hc
    exact ⟨_,(sitio_mem _ 0 F).mpr ⟨hq,hF⟩⟩
  by_cases hm : 0 < p.2
  · exact ⟨_,(nudo_mem _ 0 0).mpr ⟨hm,lt_of_lt_of_le (by decide) ((buenaMolde h).1.2.2.1 0 hm)⟩⟩
  cases mk with
  | false => simp only [Bool.false_eq_true,if_false] at hn; omega
  | true =>
    refine ⟨_,(marca_mem _).mpr ?_⟩
    have := (buenaMolde h).2
    simp only [signo,if_true] at this
    exact Option.ne_none_iff_isSome.mp this

/-- La suma del motor sólo ve formas de la ventana de palabras. -/
theorem porMoldes (mk : Bool) (a g B : ℕ) (hB : 5*a+2*g+2 ≤ B) :
    ∑ D ∈ todos M mk (a+3*g), Red.abierta A D a g = ∑ p ∈ pares mk B, ∑ c ∈ moldes mk B p,
      ∑ D ∈ (todos M mk (a+3*g)).filter (fun D => forma D = forma (deMolde c)), Red.abierta A D a g := by
  rw [← sum_filter_ne_zero,← sum_fiberwise_of_maps_to (g:=moldeDe)
    (t:=(pares mk B).sigma (moldes mk B)) ?_,sum_sigma]
  · refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => sum_subset ?_ ?_
    · intro D hD
      obtain ⟨hD,he⟩ := mem_filter.mp hD
      have h := (mem_filter.mp hD).1
      exact mem_filter.mpr ⟨h,(mismaForma ((mem_todos M mk _ D).mp h).1 c).mp he⟩
    · intro D hD hn
      obtain ⟨h,he⟩ := mem_filter.mp hD
      by_contra h0
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨h,h0⟩,
        (mismaForma ((mem_todos M mk _ D).mp h).1 c).mpr he⟩)
  · intro D hD
    obtain ⟨hD,h0⟩ := mem_filter.mp hD
    obtain ⟨hv,hc,hs,_⟩ := (mem_todos M mk _ D).mp hD
    rw [Red.conserva A D hv] at h0
    obtain ⟨h1,h2⟩ := ventana M hv a g h0
    refine mem_sigma.mpr ⟨?_,?_⟩
    · simp only [moldeDe,pares,mem_filter,mem_product,mem_range]
      refine ⟨by omega,?_⟩
      cases mk with
      | true => exact ⟨D.q+D.m,by omega,by simp⟩
      | false =>
        have hpos : 0 < D.q + D.m := by
          by_contra hz
          obtain ⟨p,hp⟩ := hc.1
          have hm : D.marca = none := hs
          cases p with
          | sitio i F => have := ((sitio_mem _ _ _).mp hp).1; omega
          | nudo i t => have := ((nudo_mem _ _ _).mp hp).1; omega
          | marca => have := (marca_mem _).mp hp; rw [hm] at this; cases this
        exact ⟨D.q+D.m-1,by omega,by simp; omega⟩
    · refine (enMoldes _).mpr ⟨fun i => v_card hv i.isLt,fun i => ⟨v_puertos hv i.isLt,?_⟩,
        familiaSigno.mpr ⟨hs,hv.2.2.2.2.1⟩⟩
      exact (h2 i i.isLt).trans hB

theorem nudosFigura {p : ℕ × ℕ} (c : Molde p) : nudosEn M.T (deMolde c) =
    Fintype.piFinset (fun i : Fin p.2 => M.T.lineas (c.2.1 i).1) := by
  unfold nudosEn
  congr 1
  funext i
  have hi : i.val < p.2 := i.isLt
  simp only [deMolde,figura,hi,dif_pos]
  rfl

theorem lineasFigura {p : ℕ × ℕ} (c : Molde p) :
    (deMolde c).lineasMarca M.T = lineasO M.T c.2.2 := rfl

/-- Una pareja (sitios, nudos): de las formas a las palabras, con el mismo divisor. -/
theorem porPareja (mk : Bool) (a g B : ℕ) {p : ℕ × ℕ} (hp : p ∈ pares mk B) :
    ∑ c ∈ moldes mk B p, ∑ D ∈ (todos M mk (a+3*g)).filter (fun D => forma D = forma (deMolde c)),
      Red.abierta A D a g = leeL (pieza A mk B p.1 p.2) a (g:ℤ) := by
  let H : (Fin p.1 → Finset Fam) → (Fin p.2 → Fam × ℕ) → Option Fam →
      (Fin p.1 → Fin M.T.n × Fin M.T.n) → (Fin p.2 → ℤ) → ℤ → ℂ := fun d f o y l m =>
    leeL (valorD A (figura d f o) y l m) a (g:ℤ)
  have hs (c : Molde p) : simetriaRed (deMolde c) = (p.1.factorial:ℂ)⁻¹*(p.2.factorial:ℂ)⁻¹ := by
    change ((1 / ((p.1.factorial : ℝ)*p.2.factorial) : ℝ) : ℂ) = _
    push_cast
    rw [one_div,mul_inv]
  have h1 (c) (hc : c ∈ moldes mk B p) :
      ∑ D ∈ (todos M mk (a+3*g)).filter (fun D => forma D = forma (deMolde c)), Red.abierta A D a g =
      (p.1.factorial:ℂ)⁻¹*(p.2.factorial:ℂ)⁻¹ * ∑ y : Fin p.1 → Fin M.T.n × Fin M.T.n,
        ∑ l ∈ Fintype.piFinset (fun i : Fin p.2 => M.T.lineas (c.2.1 i).1),
          ∑ m ∈ lineasO M.T c.2.2, H c.1 c.2.1 c.2.2 y l m := by
    rw [porDiagrama A (buenaMolde hc).1 (conPuertos hc hp) mk (buenaMolde hc).2 le_rfl,hs,
      nudosFigura,lineasFigura]
    rfl
  rw [sum_congr rfl h1,← mul_sum]
  unfold pieza
  rw [fac,fac,← numMul,leeEscala]
  refine congrArg₂ (·*·) rfl ?_
  unfold moldes
  rw [sum_product]
  have h2 (d : Fin p.1 → Finset Fam) : ∑ x ∈ Fintype.piFinset (fun _ : Fin p.2 =>
      (univ : Finset Fam) ×ˢ Icc 3 B) ×ˢ familiasM mk, ∑ y : Fin p.1 → Fin M.T.n × Fin M.T.n,
        ∑ l ∈ Fintype.piFinset (fun i : Fin p.2 => M.T.lineas (x.1 i).1),
          ∑ m ∈ lineasO M.T x.2, H d x.1 x.2 y l m =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin p.1 => (univ : Finset (Fin M.T.n × Fin M.T.n))),
        ∑ k ∈ Fintype.piFinset (fun _ : Fin p.2 => nudosI M B), ∑ o ∈ marcas M mk,
          H d (fun i => ((k i).1.1,(k i).2)) (o.map Prod.fst) y (renglon k) (altura o) := by
    rw [sum_comm,Fintype.piFinset_univ]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_product]
    have h5 (f : Fin p.2 → Fam × ℕ) : ∑ o ∈ familiasM mk,
        ∑ l ∈ Fintype.piFinset (fun i : Fin p.2 => M.T.lineas (f i).1), ∑ m ∈ lineasO M.T o,
          H d f o y l m = ∑ l ∈ Fintype.piFinset (fun i : Fin p.2 => M.T.lineas (f i).1),
        ∑ o ∈ familiasM mk, ∑ m ∈ lineasO M.T o, H d f o y l m := sum_comm
    refine Eq.trans (sum_congr rfl fun f _ => h5 f) ?_
    rw [desdoblaNudos (M:=M) B (fun f l => ∑ o ∈ familiasM mk, ∑ m ∈ lineasO M.T o, H d f o y l m)]
    exact sum_congr rfl fun k _ => desdoblaMarca mk (fun o m => H d _ o y (renglon k) m)
  refine (sum_congr rfl fun d _ => h2 d).trans ?_
  rw [desdobla _ _ (fun d y => ∑ k ∈ Fintype.piFinset (fun _ : Fin p.2 => nudosI M B),
    ∑ o ∈ marcas M mk, H d (fun i => ((k i).1.1,(k i).2)) (o.map Prod.fst) y (renglon k) (altura o)),
    leeLSuma]
  refine sum_congr rfl fun z hz => ?_
  have hz' (i) : (z i).1.card = 3 ∨ (z i).1.card = 4 :=
    (mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp hz i)).1).2
  have h3 (k) (hk : k ∈ Fintype.piFinset (fun _ : Fin p.2 => nudosI M B)) (o) :
      H (fun i => (z i).1) (fun i => ((k i).1.1,(k i).2)) (o.map Prod.fst) (lugar z) (renglon k)
        (altura o) = ∑ b : Fin p.2 → Bool, leeL (rama (QC A) (pinta M o (letras M z k b))) a (g:ℤ) := by
    have hl : Legal z k := ⟨hz',fun i =>
      (mem_Icc.mp (mem_product.mp (Fintype.mem_piFinset.mp hk i)).2).1⟩
    rw [← leeLSuma,← valorPalabra A z k o hl]
    rfl
  refine (sum_congr rfl fun k hk => sum_congr rfl fun o _ => h3 k hk o).trans ?_
  have h4 := desdobla (n:=p.2) (univ : Finset Bool) (nudosI M B) (fun b k => ∑ o ∈ marcas M mk,
    leeL (rama (QC A) (pinta M o (letras M z k b))) a (g:ℤ))
  rw [Fintype.piFinset_univ] at h4
  rw [leeLSuma]
  refine Eq.trans ?_ (h4.trans (sum_congr rfl fun k _ => ?_))
  · refine Eq.trans ?_ sum_comm
    exact sum_congr rfl fun k _ => sum_comm
  · rw [leeLSuma]
    rfl

/-- El catálogo del motor es la suma conexa de palabras de vértices ordenados. -/
theorem leyCatalogo : LeyCatalogo := by
  intro s K M A a g B hB
  rw [(derecha A B).1,(derecha A B).2,leeLSuma,leeLSuma]
  exact ⟨(porMoldes A false a g B hB).trans (sum_congr rfl fun p hp => porPareja A false a g B hp),
    (porMoldes A true a g B hB).trans (sum_congr rfl fun p hp => porPareja A true a g B hp)⟩

end
end FilasR6.Cat

#print axioms FilasR6.Cat.leyCatalogo
