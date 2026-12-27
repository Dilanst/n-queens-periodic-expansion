import ReinasMalla.MasasA

/-! # Vectores de líneas y funciones de casillas mansos. Cierres con sumas normalizadas, desde `LeySuma`.

Ningún cierre gasta nivel ni introduce una potencia de n. -/
namespace ReinasMalla
open Finset ReinasCoste ReinasTaylor ReinasGanancia ReinasEnergia
noncomputable section
open scoped Classical

variable {S : ℕ} {u v : ∀ n, LinFis n → ℝ} {T : ∀ n, Fin n → Fin n → ℝ}

/-- Un vector de líneas en la familia F, prolongado por cero. -/
def ma_Vec (u : ∀ n, LinFis n → ℝ) (F : Fam) (n : ℕ) (x : Unit → ℤ) : ℝ :=
  if h : x () ∈ lineasFis n F then u n ⟨(F,x ()),enTodas.mpr h⟩ else 0

/-- Vector de líneas manso de nivel S, familia a familia. -/
def ma_NV (S : ℕ) (u : ∀ n, LinFis n → ℝ) : Prop := ∀ F, MansaS S (ma_Vec u F)

theorem ma_NV.mas (hu : ma_NV S u) (hv : ma_NV S v) : ma_NV S fun n l => u n l + v n l := fun F =>
  ((hu F).mas (hv F)).igual fun n _ x => by unfold ma_Vec; split_ifs <;> simp

theorem ma_NV.por (hu : ma_NV S u) (hv : ma_NV S v) : ma_NV S fun n l => u n l * v n l := fun F =>
  ((hu F).por (hv F)).igual fun n _ x => by unfold ma_Vec; split_ifs <;> simp

theorem ma_NV.escala (hu : ma_NV S u) (c : ℝ) : ma_NV S fun n l => c * u n l := fun F =>
  ((hu F).escala c).igual fun n _ x => by unfold ma_Vec; split_ifs <;> simp

/-- Una función mansa de la etiqueta en cada familia, restringida a las líneas. -/
theorem ma_NV.de {g : Fam → ℕ → (Unit → ℤ) → ℝ} (hg : ∀ F, MansaS S (g F))
    (h : ∀ n, 0 < n → ∀ l : LinFis n, u n l = g l.val.1 n fun _ => l.val.2) : ma_NV S u := fun F =>
  ((mansaRegion (atomosLinea F ())).por (hg F)).igual fun n hn x => by
    rw [if_congr (valeLinea F () n x) rfl rfl]
    unfold ma_Vec
    split_ifs with hx
    · rw [h n hn,one_mul]
    · rw [zero_mul]

theorem ma_NV.cte (c : ℝ) : ma_NV S fun _ _ => c :=
  ma_NV.de (g := fun _ _ _ => c) (fun _ => mansaCte c) fun _ _ _ => rfl

/-- Leer un vector en la línea de familia F de cada casilla. -/
theorem ma_lee (hT : MansaS S (tablaZ T)) (hu : ma_NV S u) (F : Fam) :
    MansaS S (tablaZ fun n i j => T n i j * u n (ma_Lin n F (i,j))) := by
  let c : Bool → ℤ := match F with
    | .R => lee1 false
    | .C => lee1 true
    | .D => lee1 false - lee1 true
    | .A => lee1 false + lee1 true
  have hc (n : ℕ) (x : Bool → ℤ) : (⟨fun _ => c,0,0⟩ : Cambio Unit Bool).forma n x =
      fun _ => idx F (x false) (x true) := by
    funext w
    cases F <;> simp only [Cambio.forma,afin,c,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,
      sum_add_distrib,suma1,Pi.zero_apply,zero_mul,add_zero,idx]
  refine (hT.por ((hu F).afina (⟨fun _ => c,0,0⟩ : Cambio Unit Bool))).igual fun n hn x => ?_
  rw [hc]
  unfold tablaZ
  split_ifs with h
  · have e : (F,idx F (x false) (x true)) =
        (ma_Lin n F (⟨(x false).toNat,by omega⟩,⟨(x true).toNat,by omega⟩)).val := by
      unfold ma_Lin lineaC
      simp only [Int.toNat_of_nonneg h.1.1,Int.toNat_of_nonneg h.2.1]
    have h2 : idx F (x false) (x true) ∈ lineasFis n F := enTodas.mp (e ▸ Subtype.property _)
    unfold ma_Vec
    rw [dif_pos h2]
    refine congrArg (T n _ _ * ·) (congrArg (u n) (Subtype.ext ?_))
    exact e.symm
  · rw [zero_mul]

theorem ma_tablaMas {T' : ∀ n, Fin n → Fin n → ℝ} (h : MansaS S (tablaZ T)) (h' : MansaS S (tablaZ T')) :
    MansaS S (tablaZ fun n i j => T n i j + T' n i j) :=
  (h.mas h').igual fun n _ x => by unfold tablaZ; split_ifs <;> simp

theorem ma_tablaMenos {T' : ∀ n, Fin n → Fin n → ℝ} (h : MansaS S (tablaZ T)) (h' : MansaS S (tablaZ T')) :
    MansaS S (tablaZ fun n i j => T n i j - T' n i j) :=
  (h.menos h').igual fun n _ x => by unfold tablaZ; split_ifs <;> simp

/-- El producto de las cuatro correcciones de cada casilla. -/
theorem ma_producto (hT : MansaS S (tablaZ T)) (hu : ma_NV S u) :
    MansaS S (tablaZ fun n i j => T n i j * ∏ F, (1 + u n (ma_Lin n F (i,j)))) := by
  have h1 : ma_NV S fun n l => 1 + u n l := (ma_NV.cte 1).mas hu
  refine (ma_lee (ma_lee (ma_lee (ma_lee hT h1 .R) h1 .C) h1 .D) h1 .A).igual fun n _ x => ?_
  congr 1; funext m i j
  rw [ma_prodFam]; ring

/-- El término cuadrático. -/
theorem ma_cuadratico (hT : MansaS S (tablaZ T)) (hu : ma_NV S u) :
    MansaS S (tablaZ fun n i j => T n i j * ma_Q n (u n) i j) := by
  have h2 := ma_tablaMas (ma_tablaMas (ma_tablaMas (ma_lee hT hu .R) (ma_lee hT hu .C)) (ma_lee hT hu .D))
    (ma_lee hT hu .A)
  refine (ma_tablaMenos (ma_tablaMenos (ma_producto hT hu) hT) h2).igual fun n _ x => ?_
  congr 1; funext m i j
  unfold ma_Q
  rw [ma_sumaFam]; ring

/-- El margen normalizado de una tabla mansa es un vector manso. -/
theorem ma_margenManso (hS : LeySuma) (hT : MansaS S (tablaZ T)) : ma_NV S fun n l => ma_Mar n (T n) l.val := by
  let c (F : Fam) : Bool → Option Unit → ℤ := match F with
    | .R => fun b => if b then lee1 none else lee1 (some ())
    | .C => fun b => if b then lee1 (some ()) else lee1 none
    | .D => fun b => if b then lee1 none else lee1 (some ()) + lee1 none
    | .A => fun b => if b then lee1 none else lee1 (some ()) - lee1 none
  refine ma_NV.de (g := fun F => sumaCaja 1 fun n y =>
      tablaZ T n ((⟨c F,0,0⟩ : Cambio Bool (Option Unit)).forma n y))
    (fun F => hS (hT.afina _) 1) fun n _ l => ?_
  obtain ⟨⟨F,v⟩,hl⟩ := l
  change ma_Mar n (T n) (F,v) = _
  rw [ma_unaEtiqueta]
  unfold sumaCaja
  congr 1
  refine sum_congr rfl fun t _ => ?_
  congr 1
  funext b
  cases F <;> cases b <;> simp only [Cambio.forma,afin,c,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,
    Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,suma1,Pi.zero_apply,zero_mul,add_zero,
    ma_Casilla] <;> rfl

/-- Un núcleo manso aplicado a un vector manso, con el factor 1/n. -/
theorem ma_nucleoVector {A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} (hS : LeySuma) (hA : NM S A)
    (hu : ma_NV S u) :
    ma_NV S fun n l => (1/(n:ℝ)) * (A n).mulVec (u n) l := by
  let f (F G : Fam) (n : ℕ) (y : Option Unit → ℤ) : ℝ :=
    nucleoZ (fun n => nucleoDe (A n)) F G n (fun b => if b then y none else y (some ())) *
      ma_Vec u G n fun _ => y none
  have hf (F G : Fam) : MansaS S (f F G) := by
    refine MansaS.por ?_ ((hu G).renombra fun _ => none)
    exact ((hA F G).renombra fun b => if b then none else some ()).igual fun n _ y => by
      congr 1; funext b; cases b <;> rfl
  refine ma_NV.de (g := fun F n x => ∑ G, sumaCaja 2 (f F G) n x)
    (fun F => MansaS.suma univ fun G _ => hS (hf F G) 2)
    fun n hn l => ?_
  let g (l' : Fam × ℤ) : ℝ := nucleoDe (A n) l.val l' * if h : l' ∈ todasFis n then u n ⟨l',h⟩ else 0
  have e0 : (A n).mulVec (u n) l = ∑ l' : LinFis n, g l'.val := by
    change ∑ l' : LinFis n, A n l l' * u n l' = _
    refine sum_congr rfl fun l' _ => ?_
    simp only [g]
    unfold nucleoDe
    rw [dif_pos ⟨l.2,l'.2⟩,dif_pos l'.2]
  have e (G : Fam) : sumaCaja 2 (f l.val.1 G) n (fun _ => l.val.2) =
      (1/(n:ℝ)) * ∑ v ∈ lineasFis n G, g (G,v) := by
    unfold sumaCaja
    congr 1
    symm
    have a (v : ℤ) : g (G,v) = f l.val.1 G n (pon v fun _ => l.val.2) := by
      change nucleoDe (A n) l.val (G,v) * _ = nucleoDe (A n) (l.val.1,l.val.2) (G,v) * _
      congr 1
      unfold ma_Vec
      change _ = if h : v ∈ lineasFis n G then _ else _
      by_cases h : v ∈ lineasFis n G
      · rw [dif_pos h,dif_pos (enTodas.mpr h)]; rfl
      · rw [dif_neg h,dif_neg fun a => h (enTodas.mp a)]
    simp only [← a]
    refine sum_subset (fun v hv => cajaLinea hn G hv) fun v _ hv => ?_
    simp only [g]
    rw [dif_neg fun h => hv (enTodas.mp h),mul_zero]
  simp only [e]
  rw [e0,sumaLineas g,mul_sum]

/-! ## Los factores del perfil -/

/-- Factor del perfil en el nodo de una línea. -/
def ma_Fac (P : Perfil) (n : ℕ) : Fam × ℤ → ℝ
  | (.R,v) => P.fila (((v:ℝ)+1/2)/n)
  | (.C,v) => P.columna (((v:ℝ)+1/2)/n)
  | (.D,v) => P.resta ((v:ℝ)/n)
  | (.A,v) => P.suma (((v:ℝ)+1)/n)

theorem ma_factorZ (P : Perfil) (F : Fam) (n : ℕ) (x : Unit → ℤ) :
    factorZ P F n x = if x () ∈ lineasFis n F then ma_Fac P n (F,x ()) else 0 := by
  unfold factorZ; cases F <;> rfl

theorem ma_factorManso (h : ∀ F, MansaN (factorZ P F)) (S : ℕ) : ma_NV S fun n l => ma_Fac P n l.val :=
  ma_NV.de (fun F => h F S) fun n _ l => by
    rw [ma_factorZ,if_pos (enTodas.mp l.2)]

/-- El peso de una casilla es el producto de los factores de sus cuatro líneas. -/
theorem ma_peso (P : Perfil) {n : ℕ} (i j : Fin n) : peso P i j = ∏ F, ma_Fac P n (lineaC n F (i,j)) := by
  have e1 : medio i - medio j = (((i:ℤ) - (j:ℤ) : ℤ):ℝ)/n := by unfold medio; push_cast; ring
  have e2 : medio i + medio j = ((((i:ℤ) + (j:ℤ) : ℤ):ℝ)+1)/n := by unfold medio; push_cast; ring
  rw [ma_prodFam,peso,e1,e2,← mul_assoc]
  rfl

theorem ma_pesoManso (h : ∀ F, MansaN (factorZ P F)) : MansaN (tablaZ fun _ => peso P) := by
  intro S
  have hu := ma_factorManso h S
  have h1 : MansaS S (tablaZ fun _ _ _ => (1:ℝ)) :=
    (mansaRegion [.positivo (lee1 false) 0 0,.positivo (-lee1 false) 1 (-1),.positivo (lee1 true) 0 0,
      .positivo (-lee1 true) 1 (-1)]).igual fun n _ x => by
      unfold tablaZ
      rw [dite_eq_ite]
      refine if_congr ?_ rfl rfl
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,Atomo.vale,afinLee,
        afinMenos,suma1]
      omega
  refine (ma_lee (ma_lee (ma_lee (ma_lee h1 hu .R) hu .C) hu .D) hu .A).igual fun n _ x => ?_
  congr 1; funext m i j
  rw [ma_peso,ma_prodFam,one_mul]; rfl

end
end ReinasMalla
