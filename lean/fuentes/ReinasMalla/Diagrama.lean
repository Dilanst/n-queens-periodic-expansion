import ReinasMalla.Suma

/-! # El valor de cada diagrama es manso si lo son las masas y el campo. Sólo usa la ley de la suma. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V]

/-! ## Factores elementales -/

/-- La forma lineal que lee una etiqueta. -/
def lee1 (v : V) : V → ℤ := Pi.single v 1

theorem afinLee (v : V) (a b : ℤ) (n : ℕ) (x : V → ℤ) : afin (lee1 v) a b n x = x v + a*n + b := by
  simp [afin,lee1,Pi.single_apply]

theorem afinMenos (c : V → ℤ) (a b : ℤ) (n : ℕ) (x : V → ℤ) :
    afin (-c) a b n x = -(∑ v, c v * x v) + a*n + b := by
  simp [afin]

/-- Condiciones de «la etiqueta v es una línea física de la familia F». -/
def atomosLinea (F : Fam) (v : V) : List (Atomo V) :=
  match F with
  | .R => [.positivo (lee1 v) 0 0,.positivo (-lee1 v) 1 (-1)]
  | .C => [.positivo (lee1 v) 0 0,.positivo (-lee1 v) 1 (-1)]
  | .D => [.positivo (lee1 v) 1 (-1),.positivo (-lee1 v) 1 (-1)]
  | .A => [.positivo (lee1 v) 0 0,.positivo (-lee1 v) 2 (-2)]

theorem suma1 (v : V) (x : V → ℤ) : ∑ w, lee1 v w * x w = x v := by simp [lee1,Pi.single_apply]

theorem valeLinea (F : Fam) (v : V) (n : ℕ) (x : V → ℤ) :
    (∀ a ∈ atomosLinea F v, a.vale n x) ↔ x v ∈ lineasFis n F := by
  cases F <;> simp only [atomosLinea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Atomo.vale,afinLee,afinMenos,suma1,lineasFis,mem_Ico,mem_Ioo] <;> constructor <;> intro h <;> omega

theorem mansaLinea (F : Fam) (v : V) : Mansa fun n x => if x v ∈ lineasFis n F then 1 else 0 :=
  (mansa_region (atomosLinea F v)).igual fun n _ x => if_congr (valeLinea F v n x).symm rfl rfl

/-- La delta de dos formas lineales. -/
theorem mansaDelta (F F' : Fam) (c c' : V → ℤ) :
    Mansa fun _ x => delta (F,∑ v, c v * x v) (F',∑ v, c' v * x v) := by
  by_cases h : F = F'
  · subst h
    refine (mansa_region [.positivo (c-c') 0 0,.positivo (-(c-c')) 0 0]).igual fun n _ x => ?_
    unfold delta
    refine if_congr ?_ rfl rfl
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Atomo.vale,afinMenos,
      Prod.mk.injEq,true_and]
    simp only [afin,Pi.sub_apply,sub_mul,sum_sub_distrib]
    constructor
    · intro h; constructor <;> omega
    · intro h; omega
  · refine (mansa_cte 0).igual fun n _ x => ?_
    unfold delta
    rw [if_neg fun e => h (Prod.mk.inj e).1]

/-- Un núcleo manso leído en dos formas lineales. -/
theorem mansaNucleo {A : ℕ → Fam × ℤ → Fam × ℤ → ℝ} (h : ∀ F F', Mansa (nucleoZ A F F')) (F F' : Fam)
    (c c' : V → ℤ) : Mansa fun n x => A n (F,∑ v, c v * x v) (F',∑ v, c' v * x v) := by
  let s : Cambio Bool V := ⟨fun b => if b then c' else c,fun _ => 0,fun _ => 0⟩
  refine ((h F F').afina s).igual fun n _ x => ?_
  simp [nucleoZ,Cambio.forma,afin,s]

/-! ## La red de un diagrama -/

variable (D : Diagrama)

/-- Etiquetas: fila y columna de cada sitio, línea de cada nudo y línea de la marca. -/
abbrev Eti := (Fin D.q × Bool) ⊕ (Fin D.m ⊕ Unit)

def Eti.sitio (i : Fin D.q) (b : Bool) : Eti D := .inl (i,b)
def Eti.nudo (κ : Fin D.m) : Eti D := .inr (.inl κ)
def Eti.marca : Eti D := .inr (.inr ())

/-- La forma lineal de la línea de un puerto. -/
def formaP : Puerto → Eti D → ℤ
  | .sitio i F => if h : i < D.q then
      match F with
      | .R => lee1 (Eti.sitio D ⟨i,h⟩ false)
      | .C => lee1 (Eti.sitio D ⟨i,h⟩ true)
      | .D => lee1 (Eti.sitio D ⟨i,h⟩ false) - lee1 (Eti.sitio D ⟨i,h⟩ true)
      | .A => lee1 (Eti.sitio D ⟨i,h⟩ false) + lee1 (Eti.sitio D ⟨i,h⟩ true) else 0
  | .nudo κ _ => if h : κ < D.m then lee1 (Eti.nudo D ⟨κ,h⟩) else 0
  | .marca => lee1 (Eti.marca D)

/-- Las etiquetas de una configuración. -/
def codifica {n : ℕ} (p : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) : Eti D → ℤ
  | .inl (i,b) => if b then ((p.1 i).2:ℤ) else ((p.1 i).1:ℤ)
  | .inr (.inl κ) => p.2.1 κ
  | .inr (.inr _) => p.2.2

def tableroT (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Tablero := tableroFis n (T n)

variable {T : ∀ n, Fin n → Fin n → ℝ}

theorem lineaCodigo {n : ℕ} (p : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) (pp : Puerto) :
    D.lineaP (tableroT T n) p.1 p.2.1 p.2.2 pp = (D.famP pp,∑ v, formaP D pp v * codifica D p v) := by
  cases pp with
  | sitio i F =>
    unfold Diagrama.lineaP formaP Diagrama.famP
    dsimp only
    split_ifs with h
    · refine Prod.ext rfl ?_
      cases F <;> simp only [Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
        suma1] <;> rfl
    · simp
  | nudo κ t =>
    unfold Diagrama.lineaP formaP Diagrama.famP
    dsimp only
    split_ifs with h
    · rw [suma1]; rfl
    · simp
  | marca =>
    unfold Diagrama.lineaP formaP Diagrama.famP
    rw [suma1]; rfl

/-- La entrada de un par como función de las etiquetas. -/
def entradaZ (T : ∀ n, Fin n → Fin n → ℝ) (pp : Puerto) (n : ℕ) (x : Eti D → ℤ) : ℝ :=
  let l := (D.famP pp,∑ v, formaP D pp v * x v)
  let l' := (D.famP (D.par pp),∑ v, formaP D (D.par pp) v * x v)
  match D.tipo pp, pp.esNudo, (D.par pp).esNudo with
  | .identidad, false, false => -delta l l'
  | .identidad, true, true => 0
  | .identidad, _, _ => delta l l'
  | .campo, false, true => -(tableroT T n).d l l'
  | .campo, true, false => -(tableroT T n).d l' l
  | .campo, _, _ => (tableroT T n).d l l'

theorem mansaEntrada (hd : ∀ F F', Mansa (nucleoZ (fun n => campoFis n fun i j => T n i j / n) F F'))
    (pp : Puerto) : Mansa (entradaZ D T pp) := by
  have a := mansaDelta (D.famP pp) (D.famP (D.par pp)) (formaP D pp) (formaP D (D.par pp))
  have b := mansaNucleo hd (D.famP pp) (D.famP (D.par pp)) (formaP D pp) (formaP D (D.par pp))
  have c := mansaNucleo hd (D.famP (D.par pp)) (D.famP pp) (formaP D (D.par pp)) (formaP D pp)
  have m {f : ℕ → (Eti D → ℤ) → ℝ} (h : Mansa f) : Mansa fun n x => -f n x :=
    (h.escala (-1)).igual fun n _ x => by ring
  unfold entradaZ
  cases D.tipo pp <;> cases pp.esNudo <;> cases (D.par pp).esNudo <;> dsimp only
  · exact m a
  · exact a
  · exact a
  · exact mansa_cte 0
  · exact b
  · exact m b
  · exact m c
  · exact b

/-- El sumando completo, nulo fuera de las configuraciones. -/
def sumando (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (x : Eti D → ℤ) : ℝ :=
  (∏ i : Fin D.q, 1/(n:ℝ)^1 * tablaZ T n fun b => x (Eti.sitio D i b)) *
  (∏ κ : Fin D.m, if x (Eti.nudo D κ) ∈ lineasFis n (D.fam κ) then 1 else 0) *
  (match D.marca with
    | some F => if x (Eti.marca D) ∈ lineasFis n F then 1 else 0
    | none => if x (Eti.marca D) = 0 then 1 else 0) *
  ((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * (if D.marca.isSome then 1/(2*(n:ℝ)) else 1)) *
  ∏ pp ∈ D.primeros, entradaZ D T pp n x

theorem mansaSumando (hT : Mansa (tablaZ T))
    (hd : ∀ F F', Mansa (nucleoZ (fun n => campoFis n fun i j => T n i j / n) F F')) :
    Mansa (sumando D T) := by
  unfold sumando
  refine (((?_ : Mansa _).por ?_).por ?_).por ?_ |>.por ?_
  · exact Mansa.producto _ fun i _ => ((mansa_h 1).igual fun n _ x => by rw [one_div_pow]).por
      (hT.renombra fun b => Eti.sitio D i b)
  · exact Mansa.producto _ fun κ _ => mansaLinea (D.fam κ) (Eti.nudo D κ)
  · cases D.marca with
    | some F => exact mansaLinea F (Eti.marca D)
    | none =>
      refine (mansa_region [.positivo (lee1 (Eti.marca D)) 0 0,.positivo (-lee1 (Eti.marca D)) 0 0]).igual
        fun n _ x => if_congr ?_ rfl rfl
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Atomo.vale,afinLee,
        afinMenos,suma1]
      constructor
      · intro h; constructor <;> omega
      · intro h; omega
  · refine (Mansa.escala ?_ _)
    split_ifs
    · refine ((mansa_h 1).escala (1/2)).igual fun n _ x => by rw [pow_one]; ring
    · exact mansa_cte 1
  · exact Mansa.producto _ fun pp _ => mansaEntrada D hd pp

theorem tablaCodigo {n : ℕ} (p : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) (i : Fin D.q) :
    tablaZ T n (fun b => codifica D p (Eti.sitio D i b)) = T n (p.1 i).1 (p.1 i).2 := by
  have h1 := (p.1 i).1.isLt
  have h2 := (p.1 i).2.isLt
  unfold tablaZ
  rw [dif_pos (by simp [codifica,Eti.sitio])]
  simp [codifica,Eti.sitio]

theorem cajaLinea {n : ℕ} (hn : 0 < n) (F : Fam) {v : ℤ} (h : v ∈ lineasFis n F) :
    v ∈ Icc (-(((2:ℕ):ℤ)*n)) (((2:ℕ):ℤ)*n) := by
  cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at h <;> rw [mem_Icc] <;> push_cast <;>
    constructor <;> omega

theorem codificaIny {n : ℕ} : Function.Injective (codifica D (n := n)) := by
  rintro ⟨p,l,m⟩ ⟨q,k,r⟩ h
  have a (i) (b) := congrFun h (Eti.sitio D i b)
  have b (κ) : l κ = k κ := congrFun h (Eti.nudo D κ)
  have c : m = r := congrFun h (Eti.marca D)
  have e : p = q := by
    funext i
    have h1 := a i false
    have h2 := a i true
    simp only [codifica,Eti.sitio,if_true,Bool.false_eq_true,if_false,Nat.cast_inj] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  rw [e,c,funext b]

/-- Si el sumando no es cero, las etiquetas codifican una configuración. -/
theorem descodifica {n : ℕ} {x : Eti D → ℤ} (h : sumando D T n x ≠ 0) :
    ∃ p : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ,
      (∀ κ : Fin D.m, p.2.1 κ ∈ lineasFis n (D.fam κ)) ∧ p.2.2 ∈ D.lineasMarca (tableroT T n) ∧
        codifica D p = x := by
  unfold sumando at h
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)))
  have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  have h4 (i : Fin D.q) : (0 ≤ x (Eti.sitio D i false) ∧ x (Eti.sitio D i false) < n) ∧
      0 ≤ x (Eti.sitio D i true) ∧ x (Eti.sitio D i true) < n := by
    refine Classical.by_contradiction fun hc => ?_
    refine right_ne_zero_of_mul (prod_ne_zero_iff.mp h1 i (mem_univ _)) ?_
    unfold tablaZ
    rw [dif_neg hc]
  refine ⟨(fun i => (⟨(x (Eti.sitio D i false)).toNat,by have := h4 i; omega⟩,
    ⟨(x (Eti.sitio D i true)).toNat,by have := h4 i; omega⟩),fun κ => x (Eti.nudo D κ),x (Eti.marca D)),
    fun κ => ?_,?_,?_⟩
  · refine Classical.by_contradiction fun hc => ?_
    exact prod_ne_zero_iff.mp h2 κ (mem_univ _) (if_neg hc)
  · unfold Diagrama.lineasMarca
    cases hm : D.marca with
    | some F =>
      rw [hm] at h3
      refine Classical.by_contradiction fun hc => ?_
      exact h3 (if_neg hc)
    | none =>
      rw [hm] at h3
      refine Classical.by_contradiction fun hc => ?_
      exact h3 (if_neg fun h => hc (mem_singleton.mpr h))
  · funext v
    rcases v with ⟨i,b⟩ | κ | u
    · have := h4 i
      cases b
      · exact Int.toNat_of_nonneg this.1.1
      · exact Int.toNat_of_nonneg this.2.1
    · rfl
    · rfl

/-- El valor de un diagrama es la suma total de su red. -/
theorem valorRed {n : ℕ} (hn : 0 < n) :
    valor (tableroT T n) D = (1/((D.q.factorial:ℝ) * D.m.factorial)) * total 2 (sumando D T) n := by
  unfold valor total
  congr 1
  let F (p : (Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) : ℝ :=
    (∏ i, (tableroT T n).x (p.1 i).1 (p.1 i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
      D.pesoMarca (tableroT T n) * ∏ pp ∈ D.primeros, D.entrada (tableroT T n) p.1 p.2.1 p.2.2 pp
  let s : Finset ((Fin D.q → Fin n × Fin n) × (Fin D.m → ℤ) × ℤ) :=
    univ ×ˢ (Fintype.piFinset (fun κ : Fin D.m => lineasFis n (D.fam κ)) ×ˢ D.lineasMarca (tableroT T n))
  have hs (p) (hp : p ∈ s) : (∀ κ : Fin D.m, p.2.1 κ ∈ lineasFis n (D.fam κ)) ∧
      p.2.2 ∈ D.lineasMarca (tableroT T n) := by
    rw [mem_product,mem_product,Fintype.mem_piFinset] at hp
    exact hp.2
  trans ∑ p ∈ s, F p
  · unfold s
    rw [sum_product]
    refine sum_congr rfl fun pos _ => ?_
    rw [sum_product]
    rfl
  refine sum_of_injOn (codifica D) (codificaIny D).injOn (fun p hp => ?_) (fun x _ hx => ?_) (fun p hp => ?_)
  · obtain ⟨h1,h2⟩ := hs p hp
    refine enCajaT.mpr fun v => ?_
    rcases v with ⟨i,b⟩ | κ | u
    · have a := (p.1 i).1.isLt
      have c := (p.1 i).2.isLt
      cases b <;> simp only [codifica,if_true,Bool.false_eq_true,if_false,mem_Icc] <;> push_cast <;>
        constructor <;> omega
    · exact cajaLinea hn _ (h1 κ)
    · unfold Diagrama.lineasMarca at h2
      change p.2.2 ∈ _
      cases hm : D.marca with
      | some F => rw [hm] at h2; exact cajaLinea hn _ h2
      | none =>
        rw [hm] at h2
        rw [mem_singleton.mp h2,mem_Icc]
        push_cast
        constructor <;> omega
  · refine Classical.by_contradiction fun hc => ?_
    obtain ⟨p,h1,h2,h3⟩ := descodifica D hc
    exact hx ⟨p,mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨Fintype.mem_piFinset.mpr h1,h2⟩⟩,h3⟩
  · obtain ⟨h1,h2⟩ := hs p hp
    have a : (∏ κ : Fin D.m, if codifica D p (Eti.nudo D κ) ∈ lineasFis n (D.fam κ) then (1:ℝ) else 0) = 1 :=
      prod_eq_one fun κ _ => if_pos (h1 κ)
    have b : (match D.marca with
        | some F => if codifica D p (Eti.marca D) ∈ lineasFis n F then (1:ℝ) else 0
        | none => if codifica D p (Eti.marca D) = 0 then 1 else 0) = 1 := by
      unfold Diagrama.lineasMarca at h2
      cases hm : D.marca with
      | some F => rw [hm] at h2; exact if_pos h2
      | none => rw [hm] at h2; exact if_pos (mem_singleton.mp h2)
    unfold sumando F
    rw [a,b,mul_one,mul_one]
    have c : (∏ i : Fin D.q, 1/(n:ℝ)^1 * tablaZ T n fun b => codifica D p (Eti.sitio D i b)) =
        ∏ i, (tableroT T n).x (p.1 i).1 (p.1 i).2 := prod_congr rfl fun i _ => by
      rw [tablaCodigo,pow_one,one_div,inv_mul_eq_div]; rfl
    have d : (∏ pp ∈ D.primeros, entradaZ D T pp n (codifica D p)) =
        ∏ pp ∈ D.primeros, D.entrada (tableroT T n) p.1 p.2.1 p.2.2 pp := prod_congr rfl fun pp _ => by
      unfold entradaZ Diagrama.entrada
      simp only [lineaCodigo]
      cases D.tipo pp <;> cases pp.esNudo <;> cases (D.par pp).esNudo <;> rfl
    rw [c,d,← mul_assoc]
    rfl

/-- Reducción demostrada: la ley de la suma basta para los diagramas. -/
theorem diagramasDeSuma (hS : LeySuma) : LeyDiagramas := by
  intro T hT hd D
  refine (((mansaSumando D hT hd).total hS 2).escala (1/((D.q.factorial:ℝ) * D.m.factorial))).igual
    fun n hn _ => valorRed D hn

end
end ReinasMalla
#print axioms ReinasMalla.diagramasDeSuma
